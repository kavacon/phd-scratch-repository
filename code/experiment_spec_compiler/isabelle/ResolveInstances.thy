theory ResolveInstances
  imports DistIR
begin

section \<open>Fresh SSA Naming and Operation Helpers\<close>

function nat_digits :: "nat \<Rightarrow> string" where
  "nat_digits n =
     (if n < 10 then [char_of (48 + n)]
      else nat_digits (n div 10) @ [char_of (48 + n mod 10)])"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure id") auto

declare nat_digits.simps[simp del]

fun op_all_names :: "ir_op \<Rightarrow> ssa list" where
  "op_all_names (IRAlloca slot _) = [slot]"
| "op_all_names (IRStore v slot) = [v, slot]"
| "op_all_names (IRLoad dst slot _) = [dst, slot]"
| "op_all_names (IRConst dst _) = [dst]"
| "op_all_names (IRDist dst _) = [dst]"
| "op_all_names (IROp dst _ l r _) = [dst, l, r]"
| "op_all_names (IRDot dst l r _) = [dst, l, r]"
| "op_all_names (IRVec dst elems _) = dst # elems"
| "op_all_names (IRExtract dst v _ _) = [dst, v]"
| "op_all_names (IRInstance dst src) = [dst, src]"

definition prog_all_names :: "ir_prog \<Rightarrow> ssa list" where
  "prog_all_names ir =
     (case ir of IRProg ops ret_ssa _ \<Rightarrow> ret_ssa # concat (map op_all_names ops))"

definition fresh_prefix_for :: "ir_prog \<Rightarrow> ssa" where
  "fresh_prefix_for ir =
     replicate (Suc (foldl max 0 (map length (prog_all_names ir)))) (CHR ''r'')"

definition mk_fresh_ssa :: "ssa \<Rightarrow> nat \<Rightarrow> ssa" where
  "mk_fresh_ssa pfx k = pfx @ nat_digits k"

fun op_dst :: "ir_op \<Rightarrow> ssa option" where
  "op_dst (IRAlloca slot _) = Some slot"
| "op_dst (IRStore _ _) = None"
| "op_dst (IRLoad dst _ _) = Some dst"
| "op_dst (IRConst dst _) = Some dst"
| "op_dst (IRDist dst _) = Some dst"
| "op_dst (IROp dst _ _ _ _) = Some dst"
| "op_dst (IRDot dst _ _ _) = Some dst"
| "op_dst (IRVec dst _ _) = Some dst"
| "op_dst (IRExtract dst _ _ _) = Some dst"
| "op_dst (IRInstance dst _) = Some dst"

fun is_pure_vdist_op :: "ir_op \<Rightarrow> bool" where
  "is_pure_vdist_op (IRConst _ _) = True"
| "is_pure_vdist_op (IRDist _ _) = True"
| "is_pure_vdist_op (IROp _ _ _ _ _) = True"
| "is_pure_vdist_op (IRDot _ _ _ _) = True"
| "is_pure_vdist_op (IRVec _ _ _) = True"
| "is_pure_vdist_op (IRExtract _ _ _ _) = True"
| "is_pure_vdist_op _ = False"

fun is_instance_op :: "ir_op \<Rightarrow> bool" where
  "is_instance_op (IRInstance _ _) = True"
| "is_instance_op _ = False"

definition no_instances :: "ir_prog \<Rightarrow> bool" where
  "no_instances ir \<longleftrightarrow>
     (case ir of IRProg ops _ _ \<Rightarrow> \<forall>op \<in> set ops. \<not> is_instance_op op)"

fun subst_op_uses :: "(ssa \<Rightarrow> ssa) \<Rightarrow> ir_op \<Rightarrow> ir_op" where
  "subst_op_uses _ (IRAlloca slot \<tau>) = IRAlloca slot \<tau>"
| "subst_op_uses \<sigma> (IRStore v slot) = IRStore (\<sigma> v) slot"
| "subst_op_uses _ (IRLoad dst slot \<tau>) = IRLoad dst slot \<tau>"
| "subst_op_uses _ (IRConst dst r) = IRConst dst r"
| "subst_op_uses _ (IRDist dst k) = IRDist dst k"
| "subst_op_uses \<sigma> (IROp dst bop l r res_\<tau>) = IROp dst bop (\<sigma> l) (\<sigma> r) res_\<tau>"
| "subst_op_uses \<sigma> (IRDot dst l r res_\<tau>) = IRDot dst (\<sigma> l) (\<sigma> r) res_\<tau>"
| "subst_op_uses \<sigma> (IRVec dst elems res_\<tau>) = IRVec dst (map \<sigma> elems) res_\<tau>"
| "subst_op_uses \<sigma> (IRExtract dst v idx res_\<tau>) = IRExtract dst (\<sigma> v) idx res_\<tau>"
| "subst_op_uses \<sigma> (IRInstance dst src) = IRInstance dst (\<sigma> src)"

fun rename_pure_op :: "(ssa \<Rightarrow> ssa) \<Rightarrow> ssa \<Rightarrow> ir_op \<Rightarrow> ir_op" where
  "rename_pure_op _ d' (IRConst _ r) = IRConst d' r"
| "rename_pure_op _ d' (IRDist _ k) = IRDist d' k"
| "rename_pure_op \<sigma> d' (IROp _ bop l r res_\<tau>) = IROp d' bop (\<sigma> l) (\<sigma> r) res_\<tau>"
| "rename_pure_op \<sigma> d' (IRDot _ l r res_\<tau>) = IRDot d' (\<sigma> l) (\<sigma> r) res_\<tau>"
| "rename_pure_op \<sigma> d' (IRVec _ elems res_\<tau>) = IRVec d' (map \<sigma> elems) res_\<tau>"
| "rename_pure_op \<sigma> d' (IRExtract _ v idx res_\<tau>) = IRExtract d' (\<sigma> v) idx res_\<tau>"
| "rename_pure_op _ _ op = op"

section \<open>Backward-Slice Collection and History-Replay Pass\<close>

fun collect_slice_rev :: "ir_op list \<Rightarrow> ssa set \<Rightarrow> ir_op list \<Rightarrow> ir_op list option" where
  "collect_slice_rev [] need acc = (if need = {} then Some acc else None)"
| "collect_slice_rev (op # rest) need acc =
     (case op_dst op of
        None \<Rightarrow> None
      | Some d \<Rightarrow>
          if d \<in> need then
            (case op of
               IRConst _ _ \<Rightarrow> collect_slice_rev rest (need - {d}) acc
             | IRDist _ _ \<Rightarrow> collect_slice_rev rest (need - {d}) (op # acc)
             | IROp _ _ l r _ \<Rightarrow> collect_slice_rev rest ((need - {d}) \<union> {l, r}) (op # acc)
             | IRDot _ l r _ \<Rightarrow> collect_slice_rev rest ((need - {d}) \<union> {l, r}) (op # acc)
             | IRVec _ elems _ \<Rightarrow> collect_slice_rev rest ((need - {d}) \<union> set elems) (op # acc)
             | IRExtract _ v _ _ \<Rightarrow> collect_slice_rev rest ((need - {d}) \<union> {v}) (op # acc)
             | _ \<Rightarrow> None)
          else collect_slice_rev rest need acc)"

fun clone_slice ::
  "ssa \<Rightarrow> ir_op list \<Rightarrow> (ssa \<Rightarrow> ssa) \<Rightarrow> nat \<Rightarrow> ir_op list \<Rightarrow> ir_op list \<Rightarrow>
   (ssa \<Rightarrow> ssa) \<times> nat \<times> ir_op list \<times> ir_op list" where
  "clone_slice _ [] cmap next_id out_rev defs_rev = (cmap, next_id, out_rev, defs_rev)"
| "clone_slice pfx (op # ops) cmap next_id out_rev defs_rev =
     (let d' = mk_fresh_ssa pfx next_id;
          op' = rename_pure_op cmap d' op;
          cmap' = (case op_dst op of Some d \<Rightarrow> cmap(d := d') | None \<Rightarrow> cmap)
      in clone_slice pfx ops cmap' (Suc next_id) (op' # out_rev) (op' # defs_rev))"

record replay_state =
  rp_next :: nat
  rp_subst :: "ssa \<Rightarrow> ssa"
  rp_defs_rev :: "ir_op list"
  rp_out_rev :: "ir_op list"

definition replay_init :: replay_state where
  "replay_init = \<lparr> rp_next = 0, rp_subst = id, rp_defs_rev = [], rp_out_rev = [] \<rparr>"

definition replay_ir_op :: "ssa \<Rightarrow> ir_op \<Rightarrow> replay_state \<Rightarrow> string + replay_state" where
  "replay_ir_op pfx op st =
     (case op of
        IRInstance dst src \<Rightarrow>
          let src' = rp_subst st src in
          (case collect_slice_rev (rp_defs_rev st) {src'} [] of
             None \<Rightarrow> Inl (''cannot replay non-vdist or undefined operand for '' @ dst)
           | Some slice \<Rightarrow>
               let (cmap, nxt', out_rev', defs_rev') =
                     clone_slice pfx slice id (rp_next st) (rp_out_rev st) (rp_defs_rev st);
                   root' = cmap src'
               in Inr \<lparr> rp_next = nxt',
                        rp_subst = (rp_subst st)(dst := root'),
                        rp_defs_rev = defs_rev',
                        rp_out_rev = out_rev' \<rparr>)
      | _ \<Rightarrow>
          let op' = subst_op_uses (rp_subst st) op;
              defs_rev' = (if is_pure_vdist_op op' then op' # rp_defs_rev st else rp_defs_rev st)
          in Inr (st\<lparr> rp_defs_rev := defs_rev', rp_out_rev := op' # rp_out_rev st \<rparr>))"

fun replay_ir_ops :: "ssa \<Rightarrow> ir_op list \<Rightarrow> replay_state \<Rightarrow> string + replay_state" where
  "replay_ir_ops _ [] st = Inr st"
| "replay_ir_ops pfx (op # ops) st =
     (case replay_ir_op pfx op st of
        Inl err \<Rightarrow> Inl err
      | Inr st' \<Rightarrow> replay_ir_ops pfx ops st')"

definition replay_ir_prog :: "ir_prog \<Rightarrow> string + ir_prog" where
  "replay_ir_prog ir =
     (case ir of IRProg ops ret_ssa ret_\<tau> \<Rightarrow>
        let pfx = fresh_prefix_for ir in
        (case replay_ir_ops pfx ops replay_init of
           Inl err \<Rightarrow> Inl err
         | Inr st' \<Rightarrow> Inr (IRProg (rev (rp_out_rev st')) (rp_subst st' ret_ssa) ret_\<tau>)))"

section \<open>Dead-Operation Pruning and Top-Level Pass\<close>

fun keep_op :: "ssa set \<times> ssa set \<Rightarrow> ir_op \<Rightarrow> bool" where
  "keep_op (_, live_slots) (IRAlloca slot _) = (slot \<in> live_slots)"
| "keep_op (_, live_slots) (IRStore _ slot) = (slot \<in> live_slots)"
| "keep_op (live_ssa, _) (IRLoad dst _ _) = (dst \<in> live_ssa)"
| "keep_op (live_ssa, _) (IRConst dst _) = (dst \<in> live_ssa)"
| "keep_op (live_ssa, _) (IRDist dst _) = (dst \<in> live_ssa)"
| "keep_op (live_ssa, _) (IROp dst _ _ _ _) = (dst \<in> live_ssa)"
| "keep_op (live_ssa, _) (IRDot dst _ _ _) = (dst \<in> live_ssa)"
| "keep_op (live_ssa, _) (IRVec dst _ _) = (dst \<in> live_ssa)"
| "keep_op (live_ssa, _) (IRExtract dst _ _ _) = (dst \<in> live_ssa)"
| "keep_op (live_ssa, _) (IRInstance dst _) = (dst \<in> live_ssa)"

fun live_step :: "ssa set \<times> ssa set \<Rightarrow> ir_op \<Rightarrow> ssa set \<times> ssa set" where
  "live_step (live_ssa, live_slots) (IRAlloca slot _) = (live_ssa, live_slots - {slot})"
| "live_step (live_ssa, live_slots) (IRStore v slot) =
     (if slot \<in> live_slots then (insert v live_ssa, live_slots) else (live_ssa, live_slots))"
| "live_step (live_ssa, live_slots) (IRLoad dst slot _) =
     (if dst \<in> live_ssa then (live_ssa - {dst}, insert slot live_slots) else (live_ssa, live_slots))"
| "live_step (live_ssa, live_slots) (IRConst dst _) = (live_ssa - {dst}, live_slots)"
| "live_step (live_ssa, live_slots) (IRDist dst _) = (live_ssa - {dst}, live_slots)"
| "live_step (live_ssa, live_slots) (IROp dst _ l r _) =
     (if dst \<in> live_ssa then ((live_ssa - {dst}) \<union> {l, r}, live_slots) else (live_ssa, live_slots))"
| "live_step (live_ssa, live_slots) (IRDot dst l r _) =
     (if dst \<in> live_ssa then ((live_ssa - {dst}) \<union> {l, r}, live_slots) else (live_ssa, live_slots))"
| "live_step (live_ssa, live_slots) (IRVec dst elems _) =
     (if dst \<in> live_ssa then ((live_ssa - {dst}) \<union> set elems, live_slots) else (live_ssa, live_slots))"
| "live_step (live_ssa, live_slots) (IRExtract dst v _ _) =
     (if dst \<in> live_ssa then ((live_ssa - {dst}) \<union> {v}, live_slots) else (live_ssa, live_slots))"
| "live_step (live_ssa, live_slots) (IRInstance dst src) =
     (if dst \<in> live_ssa then ((live_ssa - {dst}) \<union> {src}, live_slots) else (live_ssa, live_slots))"

fun dce_ops_rev :: "ssa set \<times> ssa set \<Rightarrow> ir_op list \<Rightarrow> ir_op list" where
  "dce_ops_rev _ [] = []"
| "dce_ops_rev lv (op # ops_rev) =
     (let rest = dce_ops_rev (live_step lv op) ops_rev
      in if keep_op lv op then op # rest else rest)"

definition dce_ir_prog :: "ir_prog \<Rightarrow> ir_prog" where
  "dce_ir_prog ir =
     (case ir of IRProg ops ret_ssa ret_\<tau> \<Rightarrow>
        IRProg (rev (dce_ops_rev ({ret_ssa}, {}) (rev ops))) ret_ssa ret_\<tau>)"

definition resolve_ir_instances :: "ir_prog \<Rightarrow> string + ir_prog" where
  "resolve_ir_instances ir =
     (case replay_ir_prog ir of
        Inl err \<Rightarrow> Inl err
      | Inr ir1 \<Rightarrow> Inr (dce_ir_prog ir1))"

end
