theory ResolveInstancesProofs
  imports ResolveInstances Validator
begin

section \<open>Fresh Naming and Instance-Elimination Structural Proofs\<close>

definition digits_val :: "string \<Rightarrow> nat" where
  "digits_val ds = foldl (\<lambda>acc c. acc * 10 + (of_char c - 48)) 0 ds"

lemma digits_val_foldl_shift:
  "foldl (\<lambda>acc c. acc * 10 + (of_char c - 48)) (a :: nat) ds = a * 10 ^ length ds + digits_val ds"
  unfolding digits_val_def
proof (induction ds arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons c ds)
  have h1: "foldl (\<lambda>acc c. acc * 10 + (of_char c - 48)) a (c # ds) =
            (a * 10 + (of_char c - 48)) * 10 ^ length ds +
            foldl (\<lambda>acc c. acc * 10 + (of_char c - 48)) 0 ds"
    using Cons.IH[of "a * 10 + (of_char c - 48)"] by simp
  have h2: "foldl (\<lambda>acc c. acc * 10 + (of_char c - 48)) 0 (c # ds) =
            (of_char c - 48 :: nat) * 10 ^ length ds +
            foldl (\<lambda>acc c. acc * 10 + (of_char c - 48)) 0 ds"
    using Cons.IH[of "of_char c - 48"] by simp
  show ?case unfolding h1 h2 by (simp add: algebra_simps)
qed

lemma digits_val_snoc[simp]:
  "digits_val (xs @ [c]) = digits_val xs * 10 + (of_char c - 48)"
  by (simp add: digits_val_def)

lemma digits_val_singleton[simp]:
  "digits_val [c] = of_char c - 48"
  by (simp add: digits_val_def)

lemma digits_val_nat_digits[simp]:
  "digits_val (nat_digits n) = n"
proof (induction n rule: nat_digits.induct)
  case (1 n)
  show ?case
  proof (cases "n < 10")
    case True
    then have eq: "nat_digits n = [char_of (48 + n)]"
      by (subst nat_digits.simps) simp
    from True show ?thesis unfolding eq by (simp add: of_char_of)
  next
    case False
    then have eq: "nat_digits n = nat_digits (n div 10) @ [char_of (48 + n mod 10)]"
      by (subst nat_digits.simps) simp
    from False "1.IH" have ih: "digits_val (nat_digits (n div 10)) = n div 10" by simp
    have mod_lt: "48 + n mod 10 < 256" by arith
    show ?thesis unfolding eq using ih mod_lt by (simp add: of_char_of)
  qed
qed

lemma nat_digits_inj:
  "nat_digits m = nat_digits n \<Longrightarrow> m = n"
  by (metis digits_val_nat_digits)

lemma nat_digits_nonempty[simp]:
  "nat_digits n \<noteq> []"
  by (subst nat_digits.simps) simp

lemma mk_fresh_ssa_inj[simp]:
  "mk_fresh_ssa pfx k1 = mk_fresh_ssa pfx k2 \<longleftrightarrow> k1 = k2"
  by (auto simp: mk_fresh_ssa_def intro: nat_digits_inj)

lemma foldl_max_ge:
  "(a :: nat) \<le> foldl max a xs \<and> (\<forall>x \<in> set xs. x \<le> foldl max a xs)"
proof (induction xs arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons y ys)
  from Cons.IH[of "max a y"] show ?case by auto
qed

lemma mk_fresh_ssa_longer:
  assumes "x \<in> set (prog_all_names ir)"
  shows "length x < length (mk_fresh_ssa (fresh_prefix_for ir) k)"
proof -
  from assms have "length x \<in> set (map length (prog_all_names ir))" by simp
  with foldl_max_ge[of 0 "map length (prog_all_names ir)"]
  have "length x \<le> foldl max 0 (map length (prog_all_names ir))" by blast
  then have "length x < length (fresh_prefix_for ir)"
    by (simp add: fresh_prefix_for_def)
  then show ?thesis by (simp add: mk_fresh_ssa_def)
qed

lemma mk_fresh_ssa_notin_prog:
  "x \<in> set (prog_all_names ir) \<Longrightarrow> x \<noteq> mk_fresh_ssa (fresh_prefix_for ir) k"
  using mk_fresh_ssa_longer by fastforce

lemma is_pure_vdist_op_not_instance:
  "is_pure_vdist_op op \<Longrightarrow> \<not> is_instance_op op"
  by (cases op) simp_all

lemma rename_pure_op_pure:
  "is_pure_vdist_op op \<Longrightarrow> is_pure_vdist_op (rename_pure_op \<sigma> d' op)"
  by (cases op) simp_all

lemma collect_slice_rev_pure:
  "collect_slice_rev defs_rev need acc = Some slice \<Longrightarrow>
   \<forall>op \<in> set acc. is_pure_vdist_op op \<Longrightarrow>
   \<forall>op \<in> set slice. is_pure_vdist_op op"
proof (induction defs_rev arbitrary: need acc)
  case Nil
  then show ?case by (auto split: if_splits)
next
  case (Cons op rest)
  from Cons.prems(1) show ?case
  proof (cases "op_dst op")
    case None
    with Cons.prems(1) show ?thesis by simp
  next
    case (Some d)
    show ?thesis
    proof (cases "d \<in> need")
      case False
      with Some Cons.prems have rec: "collect_slice_rev rest need acc = Some slice" by simp
      from Cons.IH[OF rec Cons.prems(2)] show ?thesis .
    next
      case True
      with Some Cons.prems(1) show ?thesis
      proof (cases op)
        case (IRConst dst r)
        with True Some Cons.prems(1) have rec: "collect_slice_rev rest (need - {d}) acc = Some slice" by simp
        from Cons.IH[OF rec Cons.prems(2)] show ?thesis .
      next
        case (IRDist dst k)
        with True Some Cons.prems(1) have rec: "collect_slice_rev rest (need - {d}) (op # acc) = Some slice" by simp
        from Cons.IH[OF rec] IRDist Cons.prems(2) show ?thesis by simp
      next
        case (IROp dst bop l r res_\<tau>)
        with True Some Cons.prems(1) have rec: "collect_slice_rev rest ((need - {d}) \<union> {l, r}) (op # acc) = Some slice" by simp
        from Cons.IH[OF rec] IROp Cons.prems(2) show ?thesis by simp
      next
        case (IRDot dst l r res_\<tau>)
        with True Some Cons.prems(1) have rec: "collect_slice_rev rest ((need - {d}) \<union> {l, r}) (op # acc) = Some slice" by simp
        from Cons.IH[OF rec] IRDot Cons.prems(2) show ?thesis by simp
      next
        case (IRVec dst elems res_\<tau>)
        with True Some Cons.prems(1) have rec: "collect_slice_rev rest ((need - {d}) \<union> set elems) (op # acc) = Some slice" by simp
        from Cons.IH[OF rec] IRVec Cons.prems(2) show ?thesis by simp
      next
        case (IRExtract dst v idx res_\<tau>)
        with True Some Cons.prems(1) have rec: "collect_slice_rev rest ((need - {d}) \<union> {v}) (op # acc) = Some slice" by simp
        from Cons.IH[OF rec] IRExtract Cons.prems(2) show ?thesis by simp
      qed simp_all
    qed
  qed
qed

lemma clone_slice_no_instances:
  "clone_slice pfx slice cmap nid out_rev defs_rev = (cmap', nid', out_rev', defs_rev') \<Longrightarrow>
   \<forall>op \<in> set slice. is_pure_vdist_op op \<Longrightarrow>
   \<forall>op \<in> set out_rev. \<not> is_instance_op op \<Longrightarrow>
   \<forall>op \<in> set out_rev'. \<not> is_instance_op op"
proof (induction slice arbitrary: cmap nid out_rev defs_rev)
  case Nil
  then show ?case by simp
next
  case (Cons op ops)
  from Cons.prems(2) have pop: "is_pure_vdist_op op" and pops: "\<forall>x \<in> set ops. is_pure_vdist_op x"
    by simp_all
  from rename_pure_op_pure[OF pop] is_pure_vdist_op_not_instance
  have ninst: "\<not> is_instance_op (rename_pure_op cmap (mk_fresh_ssa pfx nid) op)" by blast
  let ?d' = "mk_fresh_ssa pfx nid"
  let ?op' = "rename_pure_op cmap ?d' op"
  let ?cmap' = "case op_dst op of None \<Rightarrow> cmap | Some d \<Rightarrow> cmap(d := ?d')"
  from Cons.prems(1) have rec: "clone_slice pfx ops ?cmap' (Suc nid) (?op' # out_rev) (?op' # defs_rev) =
                                 (cmap', nid', out_rev', defs_rev')"
    by (simp add: Let_def)
  from Cons.IH[OF rec pops] ninst Cons.prems(3) show ?thesis by simp
qed

lemma replay_ir_op_no_instances:
  assumes "replay_ir_op pfx op st = Inr st'"
    and "\<forall>q \<in> set (rp_out_rev st). \<not> is_instance_op q"
  shows "\<forall>q \<in> set (rp_out_rev st'). \<not> is_instance_op q"
  using assms
proof (cases op)
  case (IRInstance dst src)
  let ?src' = "rp_subst st src"
  from assms(1) IRInstance obtain slice where
    cs: "collect_slice_rev (rp_defs_rev st) {?src'} [] = Some slice"
    by (auto simp: replay_ir_op_def Let_def split: option.splits prod.splits)
  obtain cmap nxt' out_rev' defs_rev' where
    cl: "clone_slice pfx slice id (rp_next st) (rp_out_rev st) (rp_defs_rev st) =
         (cmap, nxt', out_rev', defs_rev')"
    by (cases "clone_slice pfx slice id (rp_next st) (rp_out_rev st) (rp_defs_rev st)") auto
  from assms(1) IRInstance cs cl have out_eq: "rp_out_rev st' = out_rev'"
    by (auto simp: replay_ir_op_def Let_def)
  from collect_slice_rev_pure[OF cs] have "\<forall>q \<in> set slice. is_pure_vdist_op q" by simp
  from clone_slice_no_instances[OF cl this assms(2)] out_eq
  show ?thesis by simp
qed (use assms in \<open>auto simp: replay_ir_op_def Let_def\<close>)

lemma replay_ir_ops_no_instances:
  "replay_ir_ops pfx ops st = Inr st' \<Longrightarrow>
   \<forall>q \<in> set (rp_out_rev st). \<not> is_instance_op q \<Longrightarrow>
   \<forall>q \<in> set (rp_out_rev st'). \<not> is_instance_op q"
proof (induction ops arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons op ops')
  from Cons.prems(1) obtain st1 where
    r1: "replay_ir_op pfx op st = Inr st1" and
    r2: "replay_ir_ops pfx ops' st1 = Inr st'"
    by (auto split: sum.splits)
  from replay_ir_op_no_instances[OF r1 Cons.prems(2)] Cons.IH[OF r2]
  show ?case by blast
qed

lemma dce_ops_rev_subset:
  "set (dce_ops_rev lv ops_rev) \<subseteq> set ops_rev"
  by (induction lv ops_rev rule: dce_ops_rev.induct) (auto simp: Let_def)

theorem resolve_ir_instances_no_instances:
  assumes "resolve_ir_instances ir = Inr ir'"
  shows "no_instances ir'"
proof -
  obtain ops ret_ssa ret_\<tau> where ir_eq: "ir = IRProg ops ret_ssa ret_\<tau>" by (cases ir) auto
  with assms obtain st' where
    rp: "replay_ir_ops (fresh_prefix_for ir) ops replay_init = Inr st'" and
    ir'_eq: "ir' = IRProg (rev (dce_ops_rev ({rp_subst st' ret_ssa}, {}) (rev (rev (rp_out_rev st')))))
                         (rp_subst st' ret_ssa) ret_\<tau>"
    by (auto simp: resolve_ir_instances_def replay_ir_prog_def dce_ir_prog_def Let_def
             split: sum.splits)
  have init_ok: "\<forall>q \<in> set (rp_out_rev replay_init). \<not> is_instance_op q"
    by (simp add: replay_init_def)
  from replay_ir_ops_no_instances[OF rp init_ok] dce_ops_rev_subset[of _ "rp_out_rev st'"] ir'_eq
  show ?thesis by (auto simp: no_instances_def)
qed

section \<open>Denotation Invariants and Observational Equivalence Helpers\<close>

lemma denote_ir_ops_append[simp]:
  "denote_ir_ops L st (ops1 @ ops2) =
     Option.bind (denote_ir_ops L st ops1) (\<lambda>st'. denote_ir_ops L st' ops2)"
  by (induction ops1 arbitrary: st) (auto split: option.splits)

lemma proj_inst_inj[simp]:
  "proj_inst t1 = proj_inst t2 \<longleftrightarrow> t1 = t2"
proof
  assume eq: "proj_inst t1 = proj_inst t2"
  let ?\<omega> = "\<lambda>t :: nat. if t = t1 then Some (0 :: real) else None"
  from fun_cong[OF eq, of ?\<omega>] show "t1 = t2"
    by (simp add: proj_inst_def split: if_splits)
qed simp

lemma denote_ir_op_store_inv:
  assumes "denote_ir_op L (ssa, slots, \<Sigma>) (IRStore v_ssa slot) = Some (ssa', slots', \<Sigma>')"
  shows "\<exists>v \<tau> opt. ssa v_ssa = Some v \<and> slots slot = Some (\<tau>, opt) \<and>
                   val_has_type \<Sigma> v \<tau> \<and>
                   ssa' = ssa \<and> slots' = slots(slot \<mapsto> (\<tau>, Some v)) \<and> \<Sigma>' = \<Sigma>"
proof -
  from assms have h:
    "(case (ssa v_ssa, slots slot) of
        (Some v, Some (\<tau>, _)) \<Rightarrow>
          if val_has_type \<Sigma> v \<tau> then Some (ssa, slots(slot \<mapsto> (\<tau>, Some v)), \<Sigma>) else None
      | _ \<Rightarrow> None) = Some (ssa', slots', \<Sigma>')"
    by (simp add: denote_ir_op_def)
  then obtain v p where hv: "ssa v_ssa = Some v" and hp: "slots slot = Some p"
    by (cases "ssa v_ssa"; cases "slots slot") auto
  obtain \<tau> opt where p_eq: "p = (\<tau>, opt)" by (cases p)
  from h hv hp p_eq show ?thesis by (auto split: if_splits)
qed

lemma denote_ir_op_load_inv:
  assumes "denote_ir_op L (ssa, slots, \<Sigma>) (IRLoad dst slot \<tau>) = Some (ssa', slots', \<Sigma>')"
  shows "DistIR.fresh_ssa ssa slots dst \<and>
         (\<exists>v. slots slot = Some (\<tau>, Some v) \<and> val_has_type \<Sigma> v \<tau> \<and>
              ssa' = ssa(dst \<mapsto> v) \<and> slots' = slots \<and> \<Sigma>' = \<Sigma>)"
proof -
  from assms have fr: "DistIR.fresh_ssa ssa slots dst"
    and h: "(case slots slot of
               Some (\<tau>', Some v) \<Rightarrow>
                 if \<tau>' = \<tau> \<and> val_has_type \<Sigma> v \<tau> then Some (ssa(dst \<mapsto> v), slots, \<Sigma>) else None
             | _ \<Rightarrow> None) = Some (ssa', slots', \<Sigma>')"
    by (auto simp: denote_ir_op_def split: if_splits)
  from h obtain p where hp: "slots slot = Some p" by (cases "slots slot") auto
  obtain \<tau>' opt where p_eq: "p = (\<tau>', opt)" by (cases p)
  from h hp p_eq obtain v where ho: "opt = Some v" by (cases opt) auto
  from fr h hp p_eq ho show ?thesis by (auto split: if_splits)
qed

lemma denote_ir_op_instance_inv:
  assumes "denote_ir_op L (ssa, slots, \<Sigma>) (IRInstance dst src) = Some (ssa', slots', \<Sigma>')"
  shows "DistIR.fresh_ssa ssa slots dst \<and>
         (\<exists>a a'. ssa src = Some (VScalar a) \<and> scalar_has_type \<Sigma> a TDist \<and>
                 fresh_scalar_inst \<Sigma> a = (a', \<Sigma>') \<and>
                 ssa' = ssa(dst \<mapsto> VScalar a') \<and> slots' = slots)"
proof -
  from assms have fr: "DistIR.fresh_ssa ssa slots dst"
    and h: "(case ssa src of
               Some (VScalar a) \<Rightarrow>
                 if scalar_has_type \<Sigma> a TDist
                 then let (a', \<Sigma>') = fresh_scalar_inst \<Sigma> a in Some (ssa(dst \<mapsto> VScalar a'), slots, \<Sigma>')
                 else None
             | _ \<Rightarrow> None) = Some (ssa', slots', \<Sigma>')"
    by (auto simp: denote_ir_op_def split: if_splits)
  from h obtain w where hw: "ssa src = Some w" by (cases "ssa src") auto
  from h hw obtain a where w_eq: "w = VScalar a" and st: "scalar_has_type \<Sigma> a TDist"
    by (cases w) (auto split: if_splits)
  obtain a' \<Sigma>_new where rep: "fresh_scalar_inst \<Sigma> a = (a', \<Sigma>_new)"
    by (cases "fresh_scalar_inst \<Sigma> a") auto
  from fr h hw w_eq st rep show ?thesis by auto
qed

lemma denote_ir_op_op_inv:
  assumes "denote_ir_op L (ssa, slots, \<Sigma>) (IROp dst bop lhs rhs res_\<tau>) = Some (ssa', slots', \<Sigma>')"
  shows "DistIR.fresh_ssa ssa slots dst \<and>
         (\<exists>v1 v2 w. ssa lhs = Some v1 \<and> ssa rhs = Some v2 \<and>
                    \<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2) \<and>
                    op_val v1 bop v2 = Some w \<and> val_has_type \<Sigma> w res_\<tau> \<and>
                    ssa' = ssa(dst \<mapsto> w) \<and> slots' = slots \<and> \<Sigma>' = \<Sigma>)"
proof -
  from assms have fr: "DistIR.fresh_ssa ssa slots dst"
    and h: "(case (ssa lhs, ssa rhs) of
               (Some v1, Some v2) \<Rightarrow>
                 if \<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2)
                 then (case op_val v1 bop v2 of
                         Some w \<Rightarrow> if val_has_type \<Sigma> w res_\<tau>
                                   then Some (ssa(dst \<mapsto> w), slots, \<Sigma>) else None
                       | None \<Rightarrow> None)
                 else None
             | _ \<Rightarrow> None) = Some (ssa', slots', \<Sigma>')"
    by (auto simp: denote_ir_op_def split: if_splits)
  from h obtain v1 v2 where hl: "ssa lhs = Some v1" and hr: "ssa rhs = Some v2"
    by (cases "ssa lhs"; cases "ssa rhs") auto
  from h hl hr obtain w where
    nb: "\<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2)" and
    opv: "op_val v1 bop v2 = Some w"
    by (cases "op_val v1 bop v2") (auto split: if_splits)
  from fr h hl hr nb opv show ?thesis by (auto split: if_splits)
qed

lemma denote_ir_op_dot_inv:
  assumes "denote_ir_op L (ssa, slots, \<Sigma>) (IRDot dst lhs rhs res_\<tau>) = Some (ssa', slots', \<Sigma>')"
  shows "DistIR.fresh_ssa ssa slots dst \<and>
         (\<exists>xs ys w. ssa lhs = Some (VVec xs) \<and> ssa rhs = Some (VVec ys) \<and>
                    op_val (VVec xs) Mul (VVec ys) = Some w \<and> val_has_type \<Sigma> w res_\<tau> \<and>
                    ssa' = ssa(dst \<mapsto> w) \<and> slots' = slots \<and> \<Sigma>' = \<Sigma>)"
proof -
  from assms have fr: "DistIR.fresh_ssa ssa slots dst"
    and h: "(case (ssa lhs, ssa rhs) of
               (Some (VVec xs), Some (VVec ys)) \<Rightarrow>
                 (case op_val (VVec xs) Mul (VVec ys) of
                    Some w \<Rightarrow> if val_has_type \<Sigma> w res_\<tau>
                              then Some (ssa(dst \<mapsto> w), slots, \<Sigma>) else None
                  | None \<Rightarrow> None)
             | _ \<Rightarrow> None) = Some (ssa', slots', \<Sigma>')"
    by (auto simp: denote_ir_op_def split: if_splits)
  from h obtain w1 where hw1: "ssa lhs = Some w1" by (cases "ssa lhs") auto
  from h hw1 obtain xs where w1_eq: "w1 = VVec xs" by (cases w1) auto
  from h hw1 w1_eq obtain w2 where hw2: "ssa rhs = Some w2" by (cases "ssa rhs") auto
  from h hw1 w1_eq hw2 obtain ys where w2_eq: "w2 = VVec ys" by (cases w2) auto
  from h hw1 hw2 w1_eq w2_eq obtain w where opv: "op_val (VVec xs) Mul (VVec ys) = Some w"
    by (cases "op_val (VVec xs) Mul (VVec ys)") (auto split: if_splits)
  from fr h hw1 hw2 w1_eq w2_eq opv show ?thesis by (auto split: if_splits)
qed

lemma denote_ir_op_vec_inv:
  assumes "denote_ir_op L (ssa, slots, \<Sigma>) (IRVec dst elems res_\<tau>) = Some (ssa', slots', \<Sigma>')"
  shows "DistIR.fresh_ssa ssa slots dst \<and> elems \<noteq> [] \<and>
         (\<exists>as. lookup_scalars ssa elems = Some as \<and> val_has_type \<Sigma> (VVec as) res_\<tau> \<and>
               ssa' = ssa(dst \<mapsto> VVec as) \<and> slots' = slots \<and> \<Sigma>' = \<Sigma>)"
proof -
  from assms have fr: "DistIR.fresh_ssa ssa slots dst" and ne: "elems \<noteq> []"
    and h: "(case lookup_scalars ssa elems of
               Some as \<Rightarrow> if val_has_type \<Sigma> (VVec as) res_\<tau>
                          then Some (ssa(dst \<mapsto> VVec as), slots, \<Sigma>) else None
             | None \<Rightarrow> None) = Some (ssa', slots', \<Sigma>')"
    by (auto simp: denote_ir_op_def split: if_splits)
  from h obtain as where lk: "lookup_scalars ssa elems = Some as"
    by (cases "lookup_scalars ssa elems") auto
  from fr ne h lk show ?thesis by (auto split: if_splits)
qed

lemma denote_ir_op_extract_inv:
  assumes "denote_ir_op L (ssa, slots, \<Sigma>) (IRExtract dst v_ssa idx res_\<tau>) = Some (ssa', slots', \<Sigma>')"
  shows "DistIR.fresh_ssa ssa slots dst \<and>
         (\<exists>vs. ssa v_ssa = Some (VVec vs) \<and> idx < length vs \<and>
               val_has_type \<Sigma> (VScalar (vs ! idx)) res_\<tau> \<and>
               ssa' = ssa(dst \<mapsto> VScalar (vs ! idx)) \<and> slots' = slots \<and> \<Sigma>' = \<Sigma>)"
proof -
  from assms have fr: "DistIR.fresh_ssa ssa slots dst"
    and h: "(case ssa v_ssa of
               Some (VVec vs) \<Rightarrow>
                 if idx < length vs \<and> val_has_type \<Sigma> (VScalar (vs ! idx)) res_\<tau>
                 then Some (ssa(dst \<mapsto> VScalar (vs ! idx)), slots, \<Sigma>) else None
             | _ \<Rightarrow> None) = Some (ssa', slots', \<Sigma>')"
    by (auto simp: denote_ir_op_def split: if_splits)
  from h obtain w where hw: "ssa v_ssa = Some w" by (cases "ssa v_ssa") auto
  from h hw obtain vs where w_eq: "w = VVec vs" by (cases w) auto
  from fr h hw w_eq show ?thesis by (auto split: if_splits)
qed

lemma denote_ir_op_preserves_wf:
  assumes wfl: "wf_law_env L"
    and wf: "wf_state (lift_ir_env ssa slots) \<Sigma>"
    and ok: "denote_ir_op L (ssa, slots, \<Sigma>) op = Some (ssa', slots', \<Sigma>')"
  shows "wf_state (lift_ir_env ssa' slots') \<Sigma>' \<and> wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and>
         dom ssa \<subseteq> dom ssa' \<and> dom slots \<subseteq> dom slots' \<and>
         (\<forall>x \<in> dom ssa. ssa' x = ssa x)"
proof -
  from wf have wft: "wf_table \<Sigma>" unfolding wf_state_def by simp
  show ?thesis
  proof (cases op)
    case (IRAlloca slot \<tau>)
    with ok have sn: "slot \<notin> dom slots"
      and out: "ssa' = ssa" "slots' = slots(slot \<mapsto> (\<tau>, None))" "\<Sigma>' = \<Sigma>"
      by (auto simp: denote_ir_op_def DistIR.fresh_ssa_def split: if_splits)
    from sn have sl_n: "slots slot = None" by (cases "slots slot") auto
    from wf wft out sl_n show ?thesis by auto
  next
    case (IRStore v_ssa slot)
    with denote_ir_op_store_inv[OF ok[unfolded IRStore]] obtain v \<tau> opt where
      hv: "ssa v_ssa = Some v" and hs: "slots slot = Some (\<tau>, opt)" and
      vt: "val_has_type \<Sigma> v \<tau>" and
      out: "ssa' = ssa" "slots' = slots(slot \<mapsto> (\<tau>, Some v))" "\<Sigma>' = \<Sigma>" by blast
    from val_has_type_imp_wf[OF vt] wf_state_upd[OF wf] wft out
    show ?thesis by auto
  next
    case (IRLoad dst slot \<tau>)
    with denote_ir_op_load_inv[OF ok[unfolded IRLoad]] obtain v where
      fr: "dst \<notin> dom ssa" and hs: "slots slot = Some (\<tau>, Some v)" and
      vt: "val_has_type \<Sigma> v \<tau>" and
      out: "ssa' = ssa(dst \<mapsto> v)" "slots' = slots" "\<Sigma>' = \<Sigma>"
      by (auto simp: DistIR.fresh_ssa_def)
    from val_has_type_imp_wf[OF vt] wf_state_upd[OF wf] wft fr out
    show ?thesis by auto
  next
    case (IRConst dst r)
    with ok have fr: "dst \<notin> dom ssa"
      and out: "ssa' = ssa(dst \<mapsto> VScalar (SReal (Some (of_rat r))))" "slots' = slots" "\<Sigma>' = \<Sigma>"
      by (auto simp: denote_ir_op_def DistIR.fresh_ssa_def split: if_splits)
    from wf_state_upd[OF wf, of "VScalar (SReal (Some (of_rat r)))" "ssa_vname dst"] wft fr out
    show ?thesis by auto
  next
    case (IRDist dst k)
    with ok have fr: "dst \<notin> dom ssa" and isk: "is_real_law (L k)"
      and out: "ssa' = ssa(dst \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>))))"
               "slots' = slots"
               "\<Sigma>' = \<Sigma>(fresh_inst \<Sigma> \<mapsto> embed_real_law (L k))"
      by (auto simp: denote_ir_op_def DistIR.fresh_ssa_def Let_def split: if_splits)
    let ?s = "fresh_inst \<Sigma>"
    from E1_new_inst[OF wft is_err_law_embed_real_law[OF isk] refl out(3)]
    have wft': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'" and rvs: "is_rv (proj_inst ?s)" by simp_all
    from wf_state_ext[OF wf wft' ext] have wf_ext: "wf_state (lift_ir_env ssa slots) \<Sigma>'" .
    have ros: "reads_only_rv (dom \<Sigma>') (proj_inst ?s)"
      using out(3) by (auto simp: reads_only_rv_def proj_inst_def dest: fun_cong[where x="?s"])
    from wf_state_upd[OF wf_ext, of "VScalar (SRV (proj_inst ?s))" "ssa_vname dst"]
         rvs ros wft' ext fr out
    show ?thesis by auto
  next
    case (IROp dst bop lhs rhs res_\<tau>)
    with denote_ir_op_op_inv[OF ok[unfolded IROp]] obtain v where
      fr: "dst \<notin> dom ssa" and vt: "val_has_type \<Sigma> v res_\<tau>" and
      out: "ssa' = ssa(dst \<mapsto> v)" "slots' = slots" "\<Sigma>' = \<Sigma>"
      by (auto simp: DistIR.fresh_ssa_def)
    from val_has_type_imp_wf[OF vt] wf_state_upd[OF wf] wft fr out
    show ?thesis by auto
  next
    case (IRDot dst lhs rhs res_\<tau>)
    with denote_ir_op_dot_inv[OF ok[unfolded IRDot]] obtain v where
      fr: "dst \<notin> dom ssa" and vt: "val_has_type \<Sigma> v res_\<tau>" and
      out: "ssa' = ssa(dst \<mapsto> v)" "slots' = slots" "\<Sigma>' = \<Sigma>"
      by (auto simp: DistIR.fresh_ssa_def)
    from val_has_type_imp_wf[OF vt] wf_state_upd[OF wf] wft fr out
    show ?thesis by auto
  next
    case (IRVec dst elems res_\<tau>)
    with denote_ir_op_vec_inv[OF ok[unfolded IRVec]] obtain as where
      fr: "dst \<notin> dom ssa" and vt: "val_has_type \<Sigma> (VVec as) res_\<tau>" and
      out: "ssa' = ssa(dst \<mapsto> VVec as)" "slots' = slots" "\<Sigma>' = \<Sigma>"
      by (auto simp: DistIR.fresh_ssa_def)
    from val_has_type_imp_wf[OF vt] wf_state_upd[OF wf] wft fr out
    show ?thesis by auto
  next
    case (IRExtract dst v_ssa idx res_\<tau>)
    with denote_ir_op_extract_inv[OF ok[unfolded IRExtract]] obtain vs where
      fr: "dst \<notin> dom ssa" and vt: "val_has_type \<Sigma> (VScalar (vs ! idx)) res_\<tau>" and
      out: "ssa' = ssa(dst \<mapsto> VScalar (vs ! idx))" "slots' = slots" "\<Sigma>' = \<Sigma>"
      by (auto simp: DistIR.fresh_ssa_def)
    from val_has_type_imp_wf[OF vt] wf_state_upd[OF wf] wft fr out
    show ?thesis by auto
  next
    case (IRInstance dst src)
    with denote_ir_op_instance_inv[OF ok[unfolded IRInstance]] obtain a a' where
      fr: "dst \<notin> dom ssa" and st_a: "scalar_has_type \<Sigma> a TDist" and
      rep: "fresh_scalar_inst \<Sigma> a = (a', \<Sigma>')" and
      out: "ssa' = ssa(dst \<mapsto> VScalar a')" "slots' = slots"
      by (auto simp: DistIR.fresh_ssa_def)
    from st_a obtain X where a_eq: "a = SRV X" and wf_a: "wf_scalar a"
      by (cases a) auto
    from is_err_law_out_law[OF wft wf_a] have err: "is_err_law (out_law \<Sigma> a)" .
    let ?s = "fresh_inst \<Sigma>"
    from a_eq rep have a'_eq: "a' = SRV (proj_inst ?s)"
      and sig'_eq: "\<Sigma>' = \<Sigma>(?s \<mapsto> out_law \<Sigma> (SRV X))" by (auto simp: Let_def)
    from E1_new_inst[OF wft err[unfolded a_eq] refl sig'_eq]
    have wft': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'" and rvs: "is_rv (proj_inst ?s)" by simp_all
    from wf_state_ext[OF wf wft' ext] have wf_ext: "wf_state (lift_ir_env ssa slots) \<Sigma>'" .
    have ros: "reads_only_rv (dom \<Sigma>') (proj_inst ?s)"
      using sig'_eq by (auto simp: reads_only_rv_def proj_inst_def dest: fun_cong[where x="?s"])
    from wf_state_upd[OF wf_ext, of "VScalar (SRV (proj_inst ?s))" "ssa_vname dst"]
         rvs ros wft' ext fr out a'_eq
    show ?thesis by auto
  qed
qed

lemma obs_equiv_table_ext:
  assumes wf: "wf_state \<eta> \<Sigma>"
    and wft': "wf_table \<Sigma>'"
    and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
  shows "(\<eta>, \<Sigma>) \<approx> (\<eta>, \<Sigma>') \<and> wf_state \<eta> \<Sigma>'"
proof -
  from wf have wft: "wf_table \<Sigma>" and fin: "finite (dom \<Sigma>)"
    unfolding wf_state_def wf_table_def by simp_all
  from wf_state_ext[OF wf wft' ext] have wf': "wf_state \<eta> \<Sigma>'" .
  have Ys_ok: "\<forall>q \<in> rv_pos \<eta>. is_rv (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<and>
                              reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>)"
  proof
    fix q assume "q \<in> rv_pos \<eta>"
    from env_rv_pos_mem[OF wf this] obtain X where
      "val_at_pos (the (\<eta> (fst q))) (snd q) = SRV X" "is_rv X" "reads_only_rv (dom \<Sigma>) X" by blast
    then show "is_rv (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<and>
               reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>)"
      by simp
  qed
  from F1_factor_PiM[OF fin Ys_ok] obtain G where
    G_meas: "G \<in> measurable (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M))" and
    G_eq_raw: "\<forall>\<omega>. restrict (\<lambda>q. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) (rv_pos \<eta>) =
                   G (restrict \<omega> (dom \<Sigma>))"
    by blast
  have G_comp: "G \<circ> (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)) = env_rv_tuple \<eta>"
  proof (rule HOL.ext)
    fix \<omega>
    show "(G \<circ> (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>))) \<omega> = env_rv_tuple \<eta> \<omega>"
      using G_eq_raw by (simp add: comp_def env_rv_tuple_def)
  qed
  have "obs_law \<eta> \<Sigma>' = distr (P_table \<Sigma>') (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)) (G \<circ> (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)))"
    by (simp add: obs_law_def G_comp)
  also have "\<dots> = distr (distr (P_table \<Sigma>') (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)))
                        (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)) G"
    by (rule distr_distr[symmetric, OF G_meas measurable_restrict_P_table[OF wft']])
  also have "\<dots> = distr (distr (P_table \<Sigma>) (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)))
                        (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)) G"
    by (simp add: F2_ext_marginal[OF wft wft' ext subset_refl])
  also have "\<dots> = obs_law \<eta> \<Sigma>"
    using distr_distr[OF G_meas measurable_restrict_P_table[OF wft]]
    by (simp add: obs_law_def G_comp)
  finally have "obs_law \<eta> \<Sigma>' = obs_law \<eta> \<Sigma>" .
  with wf' show ?thesis by (simp add: obs_equiv_def obs_def)
qed

lemma obs_equiv_val_has_type_fwd:
  assumes "wf_state \<eta>1 \<Sigma>1" "wf_state \<eta>2 \<Sigma>2"
    and "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and "\<eta>1 z = Some v1" "\<eta>2 z = Some v2"
    and "val_has_type \<Sigma>1 v1 \<tau>"
  shows "val_has_type \<Sigma>2 v2 \<tau>"
  using obs_equiv_val_has_type[OF assms(2,1) _ assms(5,4,6)] assms(3)
  by (simp add: obs_equiv_def)

lemma obs_equiv_forgetting_list:
  "wf_state \<eta>1 \<Sigma>1 \<Longrightarrow> wf_state \<eta>2 \<Sigma>2 \<Longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<Longrightarrow>
   (foldl (\<lambda>\<eta> x. \<eta>(x := None)) \<eta>1 xs, \<Sigma>1) \<approx> (foldl (\<lambda>\<eta> x. \<eta>(x := None)) \<eta>2 xs, \<Sigma>2) \<and>
   wf_state (foldl (\<lambda>\<eta> x. \<eta>(x := None)) \<eta>1 xs) \<Sigma>1 \<and>
   wf_state (foldl (\<lambda>\<eta> x. \<eta>(x := None)) \<eta>2 xs) \<Sigma>2"
  by (induction xs arbitrary: \<eta>1 \<eta>2) (auto dest: obs_equiv_forgetting)

section \<open>Dead-Operation Pruning Correctness\<close>

definition restrict_ir_env :: "ssa set \<Rightarrow> ssa set \<Rightarrow> ssa_env \<Rightarrow> slot_env \<Rightarrow> val_env" where
  "restrict_ir_env lssa lslots ssa slots =
     lift_ir_env (\<lambda>x. if x \<in> lssa then ssa x else None)
                 (\<lambda>s. if s \<in> lslots then slots s else None)"

lemma lift_ir_env_ssa[simp]:
  "lift_ir_env ssa slots (ssa_vname x) = ssa x"
  by (simp add: lift_ir_env_def ssa_vname_def)

lemma lift_ir_env_slot[simp]:
  "lift_ir_env ssa slots (slot_vname s) =
     (case slots s of Some (_, Some v) \<Rightarrow> Some v | _ \<Rightarrow> None)"
  by (simp add: lift_ir_env_def slot_vname_def)

lemma lift_ir_env_empty[simp]:
  "lift_ir_env Map.empty Map.empty = Map.empty"
  by (intro ext; case_tac x rule: list.exhaust; simp add: lift_ir_env_def)

lemma restrict_ir_env_simps[simp]:
  "restrict_ir_env lssa lslots ssa slots (ssa_vname x) = (if x \<in> lssa then ssa x else None)"
  "restrict_ir_env lssa lslots ssa slots (slot_vname s) =
     (if s \<in> lslots then (case slots s of Some (_, Some v) \<Rightarrow> Some v | _ \<Rightarrow> None) else None)"
  by (simp_all add: restrict_ir_env_def)

lemma restrict_ir_env_drop_ssa[simp]:
  "(restrict_ir_env lssa lslots ssa slots)(ssa_vname x := None) =
   restrict_ir_env (lssa - {x}) lslots ssa slots"
  by (intro ext; case_tac xa rule: list.exhaust)
     (auto simp: restrict_ir_env_def lift_ir_env_def ssa_vname_def slot_vname_def split: if_splits)

lemma restrict_ir_env_drop_slot[simp]:
  "(restrict_ir_env lssa lslots ssa slots)(slot_vname s := None) =
   restrict_ir_env lssa (lslots - {s}) ssa slots"
  by (intro ext; case_tac x rule: list.exhaust)
     (auto simp: restrict_ir_env_def lift_ir_env_def ssa_vname_def slot_vname_def split: if_splits)

lemma restrict_ir_env_upd_ssa[simp]:
  "(restrict_ir_env lssa lslots ssa slots)(ssa_vname x \<mapsto> v) =
   restrict_ir_env (insert x lssa) lslots (ssa(x \<mapsto> v)) slots"
  by (intro ext; case_tac xa rule: list.exhaust)
     (auto simp: restrict_ir_env_def lift_ir_env_def ssa_vname_def slot_vname_def split: if_splits)

lemma restrict_ir_env_upd_slot[simp]:
  "(restrict_ir_env lssa lslots ssa slots)(slot_vname s \<mapsto> v) =
   restrict_ir_env lssa (insert s lslots) ssa (slots(s \<mapsto> (\<tau>, Some v)))"
  by (intro ext; case_tac x rule: list.exhaust)
     (auto simp: restrict_ir_env_def lift_ir_env_def ssa_vname_def slot_vname_def split: if_splits)

lemma restrict_ir_env_store_slot[simp]:
  "s \<in> lslots \<Longrightarrow>
   restrict_ir_env lssa lslots ssa (slots(s \<mapsto> (\<tau>, Some v))) =
   (restrict_ir_env lssa lslots ssa slots)(slot_vname s \<mapsto> v)"
  by (intro ext; case_tac x rule: list.exhaust)
     (auto simp: restrict_ir_env_def lift_ir_env_def ssa_vname_def slot_vname_def split: if_splits)

lemma wf_state_restrict_ir_env:
  assumes "wf_state (lift_ir_env ssa slots) \<Sigma>"
    and "finite lssa" "finite lslots"
  shows "wf_state (restrict_ir_env lssa lslots ssa slots) \<Sigma>"
proof -
  from assms(1) have wft: "wf_table \<Sigma>"
    and all_ok: "\<forall>k v. lift_ir_env ssa slots k = Some v \<longrightarrow> wf_val v \<and> reads_only_val (dom \<Sigma>) v"
    unfolding wf_state_def by simp_all
  have dom_sub: "dom (restrict_ir_env lssa lslots ssa slots) \<subseteq> ssa_vname ` lssa \<union> slot_vname ` lslots"
  proof
    fix k assume "k \<in> dom (restrict_ir_env lssa lslots ssa slots)"
    then obtain v where "restrict_ir_env lssa lslots ssa slots k = Some v" by blast
    then show "k \<in> ssa_vname ` lssa \<union> slot_vname ` lslots"
      by (cases k rule: list.exhaust)
         (auto simp: restrict_ir_env_def lift_ir_env_def ssa_vname_def slot_vname_def split: if_splits)
  qed
  from finite_subset[OF dom_sub] assms(2,3)
  have fin: "finite (dom (restrict_ir_env lssa lslots ssa slots))" by simp
  have ok': "\<forall>k v. restrict_ir_env lssa lslots ssa slots k = Some v \<longrightarrow>
                   wf_val v \<and> reads_only_val (dom \<Sigma>) v"
  proof (intro allI impI)
    fix k v assume hk: "restrict_ir_env lssa lslots ssa slots k = Some v"
    then have "lift_ir_env ssa slots k = Some v"
      by (cases k rule: list.exhaust)
         (auto simp: restrict_ir_env_def lift_ir_env_def split: if_splits)
    with all_ok show "wf_val v \<and> reads_only_val (dom \<Sigma>) v" by blast
  qed
  from wft fin ok' show ?thesis unfolding wf_state_def by simp
qed

definition slots_compat_live :: "ssa set \<Rightarrow> slot_env \<Rightarrow> slot_env \<Rightarrow> bool" where
  "slots_compat_live lslots slots1 slots2 \<longleftrightarrow>
     (\<forall>s \<in> lslots. slots1 s = None \<longleftrightarrow> slots2 s = None) \<and>
     (\<forall>s \<tau> opt1. s \<in> lslots \<longrightarrow> slots1 s = Some (\<tau>, opt1) \<longrightarrow>
        (\<exists>opt2. slots2 s = Some (\<tau>, opt2) \<and> (opt1 = None \<longleftrightarrow> opt2 = None)))"

definition live_before :: "ssa set \<times> ssa set \<Rightarrow> ir_op list \<Rightarrow> ssa set \<times> ssa set" where
  "live_before lv ops = foldr (\<lambda>op lv'. live_step lv' op) ops lv"

lemma dce_ops_rev_snoc[simp]:
  "dce_ops_rev lv (xs @ [op]) =
     dce_ops_rev lv xs @ (if keep_op (foldl live_step lv xs) op then [op] else [])"
  by (induction xs arbitrary: lv) (simp_all add: Let_def)

lemma dce_ops_Cons:
  "rev (dce_ops_rev lv (rev (op # ops))) =
     (if keep_op (live_before lv ops) op
      then op # rev (dce_ops_rev lv (rev ops))
      else rev (dce_ops_rev lv (rev ops)))"
  by (simp add: live_before_def foldl_conv_foldr foldr_map comp_def)

lemma live_before_finite:
  "finite (fst lv) \<Longrightarrow> finite (snd lv) \<Longrightarrow>
   finite (fst (live_before lv ops)) \<and> finite (snd (live_before lv ops))"
  unfolding live_before_def
proof (induction ops arbitrary: lv)
  case Nil
  then show ?case by simp
next
  case (Cons op ops')
  then have "finite (fst (foldr (\<lambda>op lv'. live_step lv' op) ops' lv))"
    and "finite (snd (foldr (\<lambda>op lv'. live_step lv' op) ops' lv))" by simp_all
  then show ?case
    by (cases "foldr (\<lambda>op lv'. live_step lv' op) ops' lv"; cases op) simp_all
qed

lemma live_step_not_kept_eq:
  assumes "\<not> keep_op (lssa, lslots) op"
  shows "live_step (lssa, lslots) op = (lssa, lslots)"
  using assms by (cases op) auto

lemma restrict_ir_env_drop_many_ssa:
  "foldl (\<lambda>\<eta> x. \<eta>(x := None)) (restrict_ir_env lssa lslots ssa slots) (map ssa_vname xs) =
   restrict_ir_env (lssa - set xs) lslots ssa slots"
proof (induction xs arbitrary: lssa)
  case Nil
  then show ?case by simp
next
  case (Cons x xs')
  have h1: "foldl (\<lambda>\<eta> x. \<eta>(x := None)) (restrict_ir_env lssa lslots ssa slots) (map ssa_vname (x # xs')) =
            foldl (\<lambda>\<eta> x. \<eta>(x := None)) (restrict_ir_env (lssa - {x}) lslots ssa slots) (map ssa_vname xs')"
    by (simp only: list.simps foldl.simps restrict_ir_env_drop_ssa)
  also have "\<dots> = restrict_ir_env (lssa - {x} - set xs') lslots ssa slots"
    using Cons.IH[of "lssa - {x}"] .
  also have "lssa - {x} - set xs' = lssa - set (x # xs')" by auto
  finally show ?case .
qed

lemma dce_ops_step_keep:
  assumes wfl: "wf_law_env L"
    and wf1: "wf_state (lift_ir_env ssa1 slots1) \<Sigma>1"
    and wf2: "wf_state (lift_ir_env ssa2 slots2) \<Sigma>2"
    and dsub1: "dom ssa2 \<subseteq> dom ssa1" "dom slots2 \<subseteq> dom slots1"
    and lfin: "finite lssa_m" "finite lslots_m"
    and lv_eq: "live_step (lssa_m, lslots_m) op = (lssa_s, lslots_s)"
    and kp: "keep_op (lssa_m, lslots_m) op"
    and sc: "slots_compat_live lslots_s slots1 slots2"
    and eq: "(restrict_ir_env lssa_s lslots_s ssa1 slots1, \<Sigma>1) \<approx>
             (restrict_ir_env lssa_s lslots_s ssa2 slots2, \<Sigma>2)"
    and op_ok: "denote_ir_op L (ssa1, slots1, \<Sigma>1) op = Some (ssa1', slots1', \<Sigma>1')"
  shows "\<exists>ssa2' slots2' \<Sigma>2'.
           denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (ssa2', slots2', \<Sigma>2') \<and>
           wf_state (lift_ir_env ssa2' slots2') \<Sigma>2' \<and>
           dom ssa2' \<subseteq> dom ssa1' \<and> dom slots2' \<subseteq> dom slots1' \<and>
           slots_compat_live lslots_m slots1' slots2' \<and>
           (restrict_ir_env lssa_m lslots_m ssa1' slots1', \<Sigma>1') \<approx>
           (restrict_ir_env lssa_m lslots_m ssa2' slots2', \<Sigma>2')"
proof -
  have lfin_s_conj: "finite lssa_s \<and> finite lslots_s"
    using lv_eq[symmetric] lfin by (cases op; auto split: if_splits)
  then have lfin_s: "finite lssa_s" "finite lslots_s" by blast+
  from wf_state_restrict_ir_env[OF wf1 lfin_s] wf_state_restrict_ir_env[OF wf2 lfin_s]
  have wf_r1: "wf_state (restrict_ir_env lssa_s lslots_s ssa1 slots1) \<Sigma>1"
    and wf_r2: "wf_state (restrict_ir_env lssa_s lslots_s ssa2 slots2) \<Sigma>2" .
  note pr1 = denote_ir_op_preserves_wf[OF wfl wf1 op_ok]
  let ?\<eta>1 = "restrict_ir_env lssa_s lslots_s ssa1 slots1"
  let ?\<eta>2 = "restrict_ir_env lssa_s lslots_s ssa2 slots2"
  from eq have sh_eq: "shape_env ?\<eta>1 = shape_env ?\<eta>2" by (simp add: obs_equiv_def obs_def)
  show ?thesis
  proof (cases op)
    case (IRAlloca slot \<tau>)
    with kp lv_eq have sl_in: "slot \<in> lslots_m"
      and ls_eq: "lssa_s = lssa_m" "lslots_s = lslots_m - {slot}" by auto
    from op_ok IRAlloca have fr1: "DistIR.fresh_ssa ssa1 slots1 slot" and wt: "wf_ty \<tau>"
      and out1: "ssa1' = ssa1" "slots1' = slots1(slot \<mapsto> (\<tau>, None))" "\<Sigma>1' = \<Sigma>1"
      by (auto simp: denote_ir_op_def split: if_splits)
    from fr1 dsub1 have fr2: "DistIR.fresh_ssa ssa2 slots2 slot"
      by (auto simp: DistIR.fresh_ssa_def)
    from fr1 have sn1: "slots1 slot = None"
      unfolding DistIR.fresh_ssa_def by (cases "slots1 slot") auto
    from fr2 have sn2: "slots2 slot = None"
      unfolding DistIR.fresh_ssa_def by (cases "slots2 slot") auto
    let ?slots2' = "slots2(slot \<mapsto> (\<tau>, None))"
    from fr2 wt have ok2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (ssa2, ?slots2', \<Sigma>2)"
      using IRAlloca by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 ok2]
    have wf2': "wf_state (lift_ir_env ssa2 ?slots2') \<Sigma>2" by blast
    have sc': "slots_compat_live lslots_m slots1' ?slots2'"
      using sc ls_eq out1 unfolding slots_compat_live_def by auto
    have r1_eq: "restrict_ir_env lssa_m lslots_m ssa1' slots1' = ?\<eta>1"
      and r2_eq: "restrict_ir_env lssa_m lslots_m ssa2 ?slots2' = ?\<eta>2"
      using ls_eq out1 sn1 sn2
      by (intro ext; case_tac x rule: list.exhaust;
          auto simp: restrict_ir_env_def lift_ir_env_def ssa_vname_def slot_vname_def)+
    from ok2 wf2' dsub1 out1 sc' eq r1_eq r2_eq show ?thesis
      by (intro exI[of _ ssa2] exI[of _ ?slots2'] exI[of _ \<Sigma>2]) auto
  next
    case (IRStore v_ssa slot)
    with kp lv_eq have sl_in: "slot \<in> lslots_m"
      and ls_eq: "lssa_s = insert v_ssa lssa_m" "lslots_s = lslots_m" by auto
    from denote_ir_op_store_inv[OF op_ok[unfolded IRStore]] obtain v1 \<tau> opt1 where
      hv1: "ssa1 v_ssa = Some v1" and hs1: "slots1 slot = Some (\<tau>, opt1)" and
      vt1: "val_has_type \<Sigma>1 v1 \<tau>" and
      out1: "ssa1' = ssa1" "slots1' = slots1(slot \<mapsto> (\<tau>, Some v1))" "\<Sigma>1' = \<Sigma>1" by blast
    from sc sl_in ls_eq hs1 obtain opt2 where hs2: "slots2 slot = Some (\<tau>, opt2)"
      unfolding slots_compat_live_def by blast
    have h1v: "?\<eta>1 (ssa_vname v_ssa) = Some v1" using hv1 ls_eq by simp
    from fun_cong[OF sh_eq, of "ssa_vname v_ssa"] h1v ls_eq
    obtain v2 where hv2: "ssa2 v_ssa = Some v2"
      by (cases "ssa2 v_ssa") (auto simp: shape_env_def)
    have h2v: "?\<eta>2 (ssa_vname v_ssa) = Some v2" using hv2 ls_eq by simp
    from wf_r2 h2v have "wf_val v2 \<and> reads_only_val (dom \<Sigma>2) v2"
      unfolding wf_state_def by blast
    with obs_equiv_val_has_type_fwd[OF wf_r1 wf_r2 eq h1v h2v vt1]
    have vt2: "val_has_type \<Sigma>2 v2 \<tau>" by simp
    let ?slots2' = "slots2(slot \<mapsto> (\<tau>, Some v2))"
    from hv2 hs2 vt2 IRStore have ok2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (ssa2, ?slots2', \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 ok2]
    have wf2': "wf_state (lift_ir_env ssa2 ?slots2') \<Sigma>2" by blast
    let ?stmt = "SAssign (slot_vname slot) (EVar (ssa_vname v_ssa))"
    from h1v h2v have ds1: "denote_s ?\<eta>1 \<Sigma>1 ?stmt = Some (?\<eta>1(slot_vname slot \<mapsto> v1), \<Sigma>1)"
      and ds2: "denote_s ?\<eta>2 \<Sigma>2 ?stmt = Some (?\<eta>2(slot_vname slot \<mapsto> v2), \<Sigma>2)" by simp_all
    from A4_stmt_abstraction(2)[OF wf_r1 wf_r2 eq ds1 ds2]
    have eq1: "(?\<eta>1(slot_vname slot \<mapsto> v1), \<Sigma>1) \<approx> (?\<eta>2(slot_vname slot \<mapsto> v2), \<Sigma>2)"
      and wfa1: "wf_state (?\<eta>1(slot_vname slot \<mapsto> v1)) \<Sigma>1"
      and wfa2: "wf_state (?\<eta>2(slot_vname slot \<mapsto> v2)) \<Sigma>2" by blast+
    have eq': "(restrict_ir_env lssa_m lslots_m ssa1' slots1', \<Sigma>1') \<approx>
               (restrict_ir_env lssa_m lslots_m ssa2 ?slots2', \<Sigma>2)"
    proof (cases "v_ssa \<in> lssa_m")
      case True
      with sl_in ls_eq out1 eq1 show ?thesis by (simp add: insert_absorb)
    next
      case False
      have em1: "(restrict_ir_env (insert v_ssa lssa_m) lslots_m ssa1 slots1)
                 (slot_vname slot \<mapsto> v1, ssa_vname v_ssa := None) =
                 restrict_ir_env lssa_m lslots_m ssa1' slots1'"
        using False sl_in out1
        by (intro ext; case_tac x rule: list.exhaust)
           (auto simp: restrict_ir_env_def lift_ir_env_def ssa_vname_def slot_vname_def)
      have em2: "(restrict_ir_env (insert v_ssa lssa_m) lslots_m ssa2 slots2)
                 (slot_vname slot \<mapsto> v2, ssa_vname v_ssa := None) =
                 restrict_ir_env lssa_m lslots_m ssa2 ?slots2'"
        using False sl_in
        by (intro ext; case_tac x rule: list.exhaust)
           (auto simp: restrict_ir_env_def lift_ir_env_def ssa_vname_def slot_vname_def)
      from obs_equiv_forgetting[OF wfa1 wfa2 eq1, of "ssa_vname v_ssa"] ls_eq em1 em2 out1(3)
      show ?thesis by simp
    qed
    have sc': "slots_compat_live lslots_m slots1' ?slots2'"
      using sc ls_eq out1 unfolding slots_compat_live_def by auto
    from ok2 wf2' dsub1 out1 sc' eq' show ?thesis
      by (intro exI[of _ ssa2] exI[of _ ?slots2'] exI[of _ \<Sigma>2]) auto
  next
    case (IRLoad dst slot \<tau>)
    with kp lv_eq have dst_in: "dst \<in> lssa_m"
      and ls_eq: "lssa_s = lssa_m - {dst}" "lslots_s = insert slot lslots_m" by auto
    from denote_ir_op_load_inv[OF op_ok[unfolded IRLoad]] obtain v1 where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and hs1: "slots1 slot = Some (\<tau>, Some v1)" and
      vt1: "val_has_type \<Sigma>1 v1 \<tau>" and
      out1: "ssa1' = ssa1(dst \<mapsto> v1)" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1" by blast
    from fr1 dsub1 have fr2: "DistIR.fresh_ssa ssa2 slots2 dst"
      by (auto simp: DistIR.fresh_ssa_def)
    have sl_s: "slot \<in> lslots_s" using ls_eq by simp
    from sc sl_s hs1 obtain opt2 where hs2_raw: "slots2 slot = Some (\<tau>, opt2)" and ne2: "opt2 \<noteq> None"
      unfolding slots_compat_live_def by fastforce
    then obtain v2 where hs2: "slots2 slot = Some (\<tau>, Some v2)" by auto
    have h1s: "?\<eta>1 (slot_vname slot) = Some v1" and h2s: "?\<eta>2 (slot_vname slot) = Some v2"
      using hs1 hs2 ls_eq by simp_all
    from obs_equiv_val_has_type_fwd[OF wf_r1 wf_r2 eq h1s h2s vt1]
    have vt2: "val_has_type \<Sigma>2 v2 \<tau>" .
    let ?ssa2' = "ssa2(dst \<mapsto> v2)"
    from fr2 hs2 vt2 IRLoad have ok2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 ok2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" by blast
    let ?stmt = "SAssign (ssa_vname dst) (EVar (slot_vname slot))"
    from h1s h2s have ds1: "denote_s ?\<eta>1 \<Sigma>1 ?stmt = Some (?\<eta>1(ssa_vname dst \<mapsto> v1), \<Sigma>1)"
      and ds2: "denote_s ?\<eta>2 \<Sigma>2 ?stmt = Some (?\<eta>2(ssa_vname dst \<mapsto> v2), \<Sigma>2)" by simp_all
    from A4_stmt_abstraction(2)[OF wf_r1 wf_r2 eq ds1 ds2]
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> v1), \<Sigma>1) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> v2), \<Sigma>2)"
      and wfa1: "wf_state (?\<eta>1(ssa_vname dst \<mapsto> v1)) \<Sigma>1"
      and wfa2: "wf_state (?\<eta>2(ssa_vname dst \<mapsto> v2)) \<Sigma>2" by blast+
    have eq': "(restrict_ir_env lssa_m lslots_m ssa1' slots1', \<Sigma>1') \<approx>
               (restrict_ir_env lssa_m lslots_m ?ssa2' slots2, \<Sigma>2)"
    proof (cases "slot \<in> lslots_m")
      case True
      with dst_in ls_eq out1 eq1 show ?thesis by (simp add: insert_absorb)
    next
      case False
      from obs_equiv_forgetting[OF wfa1 wfa2 eq1, of "slot_vname slot"] False dst_in ls_eq out1
      show ?thesis by (simp add: insert_absorb)
    qed
    have sc': "slots_compat_live lslots_m slots1' slots2"
      using sc ls_eq out1 unfolding slots_compat_live_def by auto
    from ok2 wf2' dsub1 out1 sc' eq' show ?thesis
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2]) auto
  next
    case (IRConst dst r)
    with kp lv_eq have dst_in: "dst \<in> lssa_m"
      and ls_eq: "lssa_s = lssa_m - {dst}" "lslots_s = lslots_m" by auto
    from op_ok IRConst have fr1: "DistIR.fresh_ssa ssa1 slots1 dst"
      and out1: "ssa1' = ssa1(dst \<mapsto> VScalar (SReal (Some (of_rat r))))" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1"
      by (auto simp: denote_ir_op_def split: if_splits)
    from fr1 dsub1 have fr2: "DistIR.fresh_ssa ssa2 slots2 dst"
      by (auto simp: DistIR.fresh_ssa_def)
    let ?v = "VScalar (SReal (Some (of_rat r)))"
    let ?ssa2' = "ssa2(dst \<mapsto> ?v)"
    from fr2 IRConst have ok2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 ok2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" by blast
    let ?stmt = "SAssign (ssa_vname dst) (EReal (of_rat r))"
    have ds1: "denote_s ?\<eta>1 \<Sigma>1 ?stmt = Some (?\<eta>1(ssa_vname dst \<mapsto> ?v), \<Sigma>1)"
      and ds2: "denote_s ?\<eta>2 \<Sigma>2 ?stmt = Some (?\<eta>2(ssa_vname dst \<mapsto> ?v), \<Sigma>2)" by simp_all
    from A4_stmt_abstraction(2)[OF wf_r1 wf_r2 eq ds1 ds2]
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> ?v), \<Sigma>1) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> ?v), \<Sigma>2)" by blast
    have sc': "slots_compat_live lslots_m slots1' slots2"
      using sc ls_eq out1 unfolding slots_compat_live_def by auto
    from ok2 wf2' dsub1 out1 sc' eq1 dst_in ls_eq show ?thesis
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2]) (auto simp: insert_absorb)
  next
    case (IRDist dst k)
    with kp lv_eq have dst_in: "dst \<in> lssa_m"
      and ls_eq: "lssa_s = lssa_m - {dst}" "lslots_s = lslots_m" by auto
    from op_ok IRDist have fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and isk: "is_real_law (L k)"
      and out1: "ssa1' = ssa1(dst \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>1))))"
                "slots1' = slots1"
                "\<Sigma>1' = \<Sigma>1(fresh_inst \<Sigma>1 \<mapsto> embed_real_law (L k))"
      by (auto simp: denote_ir_op_def Let_def split: if_splits)
    from fr1 dsub1 have fr2: "DistIR.fresh_ssa ssa2 slots2 dst"
      by (auto simp: DistIR.fresh_ssa_def)
    let ?v2 = "VScalar (SRV (proj_inst (fresh_inst \<Sigma>2)))"
    let ?ssa2' = "ssa2(dst \<mapsto> ?v2)"
    let ?\<Sigma>2' = "\<Sigma>2(fresh_inst \<Sigma>2 \<mapsto> embed_real_law (L k))"
    from fr2 isk IRDist have ok2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (?ssa2', slots2, ?\<Sigma>2')"
      by (simp add: denote_ir_op_def Let_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 ok2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) ?\<Sigma>2'" by blast
    let ?stmt = "SAssign (ssa_vname dst) (EDist (L k))"
    from isk have ds1: "denote_s ?\<eta>1 \<Sigma>1 ?stmt = Some (?\<eta>1(ssa_vname dst \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>1)))), \<Sigma>1')"
      and ds2: "denote_s ?\<eta>2 \<Sigma>2 ?stmt = Some (?\<eta>2(ssa_vname dst \<mapsto> ?v2), ?\<Sigma>2')"
      using out1(3) by (simp_all add: Let_def)
    from A4_stmt_abstraction(2)[OF wf_r1 wf_r2 eq ds1 ds2]
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>1)))), \<Sigma>1') \<approx>
               (?\<eta>2(ssa_vname dst \<mapsto> ?v2), ?\<Sigma>2')" by blast
    have sc': "slots_compat_live lslots_m slots1' slots2"
      using sc ls_eq out1 unfolding slots_compat_live_def by auto
    from ok2 wf2' dsub1 out1 sc' eq1 dst_in ls_eq show ?thesis
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ ?\<Sigma>2']) (auto simp: insert_absorb)
  next
    case (IROp dst bop lhs rhs res_\<tau>)
    with kp lv_eq have dst_in: "dst \<in> lssa_m"
      and ls_eq: "lssa_s = (lssa_m - {dst}) \<union> {lhs, rhs}" "lslots_s = lslots_m" by auto
    from denote_ir_op_op_inv[OF op_ok[unfolded IROp]] obtain v11 v21 w1 where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and
      hl1: "ssa1 lhs = Some v11" and hr1: "ssa1 rhs = Some v21" and
      nvv1: "\<not> (bop = Mul \<and> is_vec_val v11 \<and> is_vec_val v21)" and
      opv1: "op_val v11 bop v21 = Some w1" and
      vt1: "val_has_type \<Sigma>1 w1 res_\<tau>" and
      out1: "ssa1' = ssa1(dst \<mapsto> w1)" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1" by blast
    from fr1 dsub1 have fr2: "DistIR.fresh_ssa ssa2 slots2 dst"
      by (auto simp: DistIR.fresh_ssa_def)
    have h11: "?\<eta>1 (ssa_vname lhs) = Some v11" and h21: "?\<eta>1 (ssa_vname rhs) = Some v21"
      using hl1 hr1 ls_eq by simp_all
    from fun_cong[OF sh_eq, of "ssa_vname lhs"] h11 ls_eq
    obtain v12 where hl2: "ssa2 lhs = Some v12" and h12: "?\<eta>2 (ssa_vname lhs) = Some v12"
      and shv1: "shape_val v11 = shape_val v12"
      by (cases "ssa2 lhs") (auto simp: shape_env_def)
    from fun_cong[OF sh_eq, of "ssa_vname rhs"] h21 ls_eq
    obtain v22 where hr2: "ssa2 rhs = Some v22" and h22: "?\<eta>2 (ssa_vname rhs) = Some v22"
      and shv2: "shape_val v21 = shape_val v22"
      by (cases "ssa2 rhs") (auto simp: shape_env_def)
    from shv1 shv2 nvv1 have nvv2: "\<not> (bop = Mul \<and> is_vec_val v12 \<and> is_vec_val v22)"
      by (cases v11; cases v12; cases v21; cases v22) auto
    from fr1 have nmem: "ssa_vname dst \<notin> dom ?\<eta>1"
      by (auto simp: DistIR.fresh_ssa_def domIff)
    from A3_op_val_computing(1)[OF wf_r1 wf_r2 eq h11 h12 h21 h22 nmem, of bop] opv1
    obtain w2 where opv2: "op_val v12 bop v22 = Some w2" by auto
    from A3_op_val_computing(2)[OF wf_r1 wf_r2 eq h11 h12 h21 h22 nmem opv1 opv2]
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> w1), \<Sigma>1) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> w2), \<Sigma>2)"
      and wfa1: "wf_state (?\<eta>1(ssa_vname dst \<mapsto> w1)) \<Sigma>1"
      and wfa2: "wf_state (?\<eta>2(ssa_vname dst \<mapsto> w2)) \<Sigma>2" by blast+
    from obs_equiv_val_has_type_fwd[OF wfa1 wfa2 eq1, of "ssa_vname dst" w1 w2 res_\<tau>] vt1
    have vt2: "val_has_type \<Sigma>2 w2 res_\<tau>" by simp
    let ?ssa2' = "ssa2(dst \<mapsto> w2)"
    from fr2 hl2 hr2 nvv2 opv2 vt2 IROp
    have ok2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 ok2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" by blast
    let ?drop = "[x \<leftarrow> [lhs, rhs]. x \<notin> lssa_m]"
    from obs_equiv_forgetting_list[OF wfa1 wfa2 eq1, of "map ssa_vname ?drop"]
    have eq_dropped: "(foldl (\<lambda>\<eta> x. \<eta>(x := None)) (?\<eta>1(ssa_vname dst \<mapsto> w1)) (map ssa_vname ?drop), \<Sigma>1) \<approx>
                      (foldl (\<lambda>\<eta> x. \<eta>(x := None)) (?\<eta>2(ssa_vname dst \<mapsto> w2)) (map ssa_vname ?drop), \<Sigma>2)"
      by blast
    have set_eq: "insert dst ((lssa_m - {dst}) \<union> {lhs, rhs}) - set ?drop = lssa_m"
      using dst_in fr1 hl1 hr1 by (auto simp: DistIR.fresh_ssa_def)
    have eq': "(restrict_ir_env lssa_m lslots_m ssa1' slots1', \<Sigma>1') \<approx>
               (restrict_ir_env lssa_m lslots_m ?ssa2' slots2, \<Sigma>2)"
      using eq_dropped set_eq ls_eq out1
      by (simp add: restrict_ir_env_drop_many_ssa)
    have sc': "slots_compat_live lslots_m slots1' slots2"
      using sc ls_eq out1 unfolding slots_compat_live_def by auto
    from ok2 wf2' dsub1 out1 sc' eq' show ?thesis
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2]) auto
  next
    case (IRDot dst lhs rhs res_\<tau>)
    with kp lv_eq have dst_in: "dst \<in> lssa_m"
      and ls_eq: "lssa_s = (lssa_m - {dst}) \<union> {lhs, rhs}" "lslots_s = lslots_m" by auto
    from denote_ir_op_dot_inv[OF op_ok[unfolded IRDot]] obtain xs1 ys1 w1 where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and
      hl1: "ssa1 lhs = Some (VVec xs1)" and hr1: "ssa1 rhs = Some (VVec ys1)" and
      opv1: "op_val (VVec xs1) Mul (VVec ys1) = Some w1" and
      vt1: "val_has_type \<Sigma>1 w1 res_\<tau>" and
      out1: "ssa1' = ssa1(dst \<mapsto> w1)" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1" by blast
    from fr1 dsub1 have fr2: "DistIR.fresh_ssa ssa2 slots2 dst"
      by (auto simp: DistIR.fresh_ssa_def)
    have h11: "?\<eta>1 (ssa_vname lhs) = Some (VVec xs1)" and h21: "?\<eta>1 (ssa_vname rhs) = Some (VVec ys1)"
      using hl1 hr1 ls_eq by simp_all
    from fun_cong[OF sh_eq, of "ssa_vname lhs"] h11 ls_eq
    obtain v12 where hl2_raw: "ssa2 lhs = Some v12" and h12: "?\<eta>2 (ssa_vname lhs) = Some v12"
      and shv1: "shape_val (VVec xs1) = shape_val v12"
      by (cases "ssa2 lhs") (auto simp: shape_env_def)
    from shv1 obtain xs2 where v12_eq: "v12 = VVec xs2" by (cases v12) auto
    from fun_cong[OF sh_eq, of "ssa_vname rhs"] h21 ls_eq
    obtain v22 where hr2_raw: "ssa2 rhs = Some v22" and h22: "?\<eta>2 (ssa_vname rhs) = Some v22"
      and shv2: "shape_val (VVec ys1) = shape_val v22"
      by (cases "ssa2 rhs") (auto simp: shape_env_def)
    from shv2 obtain ys2 where v22_eq: "v22 = VVec ys2" by (cases v22) auto
    from fr1 have nmem: "ssa_vname dst \<notin> dom ?\<eta>1"
      by (auto simp: DistIR.fresh_ssa_def domIff)
    from A3_op_val_computing(1)[OF wf_r1 wf_r2 eq h11 h12 h21 h22 nmem, of Mul] opv1
    obtain w2 where opv2: "op_val (VVec xs2) Mul (VVec ys2) = Some w2"
      using v12_eq v22_eq by auto
    from A3_op_val_computing(2)[OF wf_r1 wf_r2 eq h11 h12 h21 h22 nmem opv1 opv2[folded v12_eq v22_eq]]
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> w1), \<Sigma>1) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> w2), \<Sigma>2)"
      and wfa1: "wf_state (?\<eta>1(ssa_vname dst \<mapsto> w1)) \<Sigma>1"
      and wfa2: "wf_state (?\<eta>2(ssa_vname dst \<mapsto> w2)) \<Sigma>2" by blast+
    from obs_equiv_val_has_type_fwd[OF wfa1 wfa2 eq1, of "ssa_vname dst" w1 w2 res_\<tau>] vt1
    have vt2: "val_has_type \<Sigma>2 w2 res_\<tau>" by simp
    let ?ssa2' = "ssa2(dst \<mapsto> w2)"
    from fr2 hl2_raw hr2_raw v12_eq v22_eq opv2 vt2 IRDot
    have ok2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 ok2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" by blast
    let ?drop = "[x \<leftarrow> [lhs, rhs]. x \<notin> lssa_m]"
    from obs_equiv_forgetting_list[OF wfa1 wfa2 eq1, of "map ssa_vname ?drop"]
    have eq_dropped: "(foldl (\<lambda>\<eta> x. \<eta>(x := None)) (?\<eta>1(ssa_vname dst \<mapsto> w1)) (map ssa_vname ?drop), \<Sigma>1) \<approx>
                      (foldl (\<lambda>\<eta> x. \<eta>(x := None)) (?\<eta>2(ssa_vname dst \<mapsto> w2)) (map ssa_vname ?drop), \<Sigma>2)"
      by blast
    have set_eq: "insert dst ((lssa_m - {dst}) \<union> {lhs, rhs}) - set ?drop = lssa_m"
      using dst_in fr1 hl1 hr1 by (auto simp: DistIR.fresh_ssa_def)
    have eq': "(restrict_ir_env lssa_m lslots_m ssa1' slots1', \<Sigma>1') \<approx>
               (restrict_ir_env lssa_m lslots_m ?ssa2' slots2, \<Sigma>2)"
      using eq_dropped set_eq ls_eq out1
      by (simp add: restrict_ir_env_drop_many_ssa)
    have sc': "slots_compat_live lslots_m slots1' slots2"
      using sc ls_eq out1 unfolding slots_compat_live_def by auto
    from ok2 wf2' dsub1 out1 sc' eq' show ?thesis
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2]) auto
  next
    case (IRVec dst elems res_\<tau>)
    with kp lv_eq have dst_in: "dst \<in> lssa_m"
      and ls_eq: "lssa_s = (lssa_m - {dst}) \<union> set elems" "lslots_s = lslots_m" by auto
    from denote_ir_op_vec_inv[OF op_ok[unfolded IRVec]] obtain as1 where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and ne: "elems \<noteq> []" and
      lk1: "lookup_scalars ssa1 elems = Some as1" and
      vt1: "val_has_type \<Sigma>1 (VVec as1) res_\<tau>" and
      out1: "ssa1' = ssa1(dst \<mapsto> VVec as1)" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1" by blast
    from fr1 dsub1 have fr2: "DistIR.fresh_ssa ssa2 slots2 dst"
      by (auto simp: DistIR.fresh_ssa_def)
    from fr1 have nmem: "ssa_vname dst \<notin> dom ?\<eta>1"
      by (auto simp: DistIR.fresh_ssa_def domIff)
    let ?stmt = "SAssign (ssa_vname dst) (EVec (map (\<lambda>e. EVar (ssa_vname e)) elems))"
    have lk1': "lookup_scalars (\<lambda>k. ?\<eta>1 (ssa_vname k)) elems = Some as1"
    proof -
      have "set elems \<subseteq> lssa_s" using ls_eq by auto
      hence "lookup_scalars (\<lambda>k. ?\<eta>1 (ssa_vname k)) elems = lookup_scalars ssa1 elems"
        by (induction elems) (auto split: option.splits val.splits)
      with lk1 show ?thesis by simp
    qed
    from ne lk1' have ds1: "denote_s ?\<eta>1 \<Sigma>1 ?stmt = Some (?\<eta>1(ssa_vname dst \<mapsto> VVec as1), \<Sigma>1)"
      by (simp add: denote_e_list_vars)
    from A4_stmt_abstraction(1)[OF wf_r1 wf_r2 eq, of ?stmt] ds1
    obtain \<eta>2' \<Sigma>2_tmp where ds2: "denote_s ?\<eta>2 \<Sigma>2 ?stmt = Some (\<eta>2', \<Sigma>2_tmp)" by auto
    from ds2 ne obtain as2 where
      lk2': "lookup_scalars (\<lambda>k. ?\<eta>2 (ssa_vname k)) elems = Some as2" and
      e2': "\<eta>2' = ?\<eta>2(ssa_vname dst \<mapsto> VVec as2)" and s2': "\<Sigma>2_tmp = \<Sigma>2"
      by (auto simp: denote_e_list_vars split: if_splits option.splits prod.splits)
    have lk2: "lookup_scalars ssa2 elems = Some as2"
    proof -
      have "set elems \<subseteq> lssa_s" using ls_eq by auto
      hence "lookup_scalars (\<lambda>k. ?\<eta>2 (ssa_vname k)) elems = lookup_scalars ssa2 elems"
        by (induction elems) (auto split: option.splits val.splits)
      with lk2' show ?thesis by simp
    qed
    from A4_stmt_abstraction(2)[OF wf_r1 wf_r2 eq ds1 ds2] e2' s2'
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> VVec as1), \<Sigma>1) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> VVec as2), \<Sigma>2)"
      and wfa1: "wf_state (?\<eta>1(ssa_vname dst \<mapsto> VVec as1)) \<Sigma>1"
      and wfa2: "wf_state (?\<eta>2(ssa_vname dst \<mapsto> VVec as2)) \<Sigma>2" by blast+
    from obs_equiv_val_has_type_fwd[OF wfa1 wfa2 eq1, of "ssa_vname dst" "VVec as1" "VVec as2" res_\<tau>] vt1
    have vt2: "val_has_type \<Sigma>2 (VVec as2) res_\<tau>" by simp
    let ?ssa2' = "ssa2(dst \<mapsto> VVec as2)"
    from fr2 ne lk2 vt2 IRVec
    have ok2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 ok2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" by blast
    let ?drop = "[x \<leftarrow> elems. x \<notin> lssa_m]"
    from obs_equiv_forgetting_list[OF wfa1 wfa2 eq1, of "map ssa_vname ?drop"]
    have eq_dropped: "(foldl (\<lambda>\<eta> x. \<eta>(x := None)) (?\<eta>1(ssa_vname dst \<mapsto> VVec as1)) (map ssa_vname ?drop), \<Sigma>1) \<approx>
                      (foldl (\<lambda>\<eta> x. \<eta>(x := None)) (?\<eta>2(ssa_vname dst \<mapsto> VVec as2)) (map ssa_vname ?drop), \<Sigma>2)"
      by blast
    have dst_ne_elems: "dst \<notin> set elems"
      using fr1 lk1 by (induction elems arbitrary: as1)
                       (auto simp: DistIR.fresh_ssa_def split: option.splits val.splits)
    have set_eq: "insert dst ((lssa_m - {dst}) \<union> set elems) - set ?drop = lssa_m"
      using dst_in dst_ne_elems by auto
    have eq': "(restrict_ir_env lssa_m lslots_m ssa1' slots1', \<Sigma>1') \<approx>
               (restrict_ir_env lssa_m lslots_m ?ssa2' slots2, \<Sigma>2)"
      using eq_dropped set_eq ls_eq out1
      by (simp add: restrict_ir_env_drop_many_ssa)
    have sc': "slots_compat_live lslots_m slots1' slots2"
      using sc ls_eq out1 unfolding slots_compat_live_def by auto
    from ok2 wf2' dsub1 out1 sc' eq' show ?thesis
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2]) auto
  next
    case (IRExtract dst v_ssa idx res_\<tau>)
    with kp lv_eq have dst_in: "dst \<in> lssa_m"
      and ls_eq: "lssa_s = (lssa_m - {dst}) \<union> {v_ssa}" "lslots_s = lslots_m" by auto
    from denote_ir_op_extract_inv[OF op_ok[unfolded IRExtract]] obtain vs1 where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and
      hv1: "ssa1 v_ssa = Some (VVec vs1)" and
      idx1: "idx < length vs1" and
      vt1: "val_has_type \<Sigma>1 (VScalar (vs1 ! idx)) res_\<tau>" and
      out1: "ssa1' = ssa1(dst \<mapsto> VScalar (vs1 ! idx))" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1" by blast
    from fr1 dsub1 have fr2: "DistIR.fresh_ssa ssa2 slots2 dst"
      by (auto simp: DistIR.fresh_ssa_def)
    have h1v: "?\<eta>1 (ssa_vname v_ssa) = Some (VVec vs1)" using hv1 ls_eq by simp
    from fun_cong[OF sh_eq, of "ssa_vname v_ssa"] h1v ls_eq
    obtain vv2 where hv2_raw: "ssa2 v_ssa = Some vv2" and h2v: "?\<eta>2 (ssa_vname v_ssa) = Some vv2"
      and shv: "shape_val (VVec vs1) = shape_val vv2"
      by (cases "ssa2 v_ssa") (auto simp: shape_env_def)
    from shv obtain vs2 where vv2_eq: "vv2 = VVec vs2"
      and len_eq: "length vs1 = length vs2"
      by (cases vv2) (auto dest: map_eq_imp_length_eq)
    from idx1 len_eq have idx2: "idx < length vs2" by simp
    from fr1 have nmem: "ssa_vname dst \<notin> dom ?\<eta>1"
      by (auto simp: DistIR.fresh_ssa_def domIff)
    from obs_equiv_extract_vec[OF wf_r1 wf_r2 eq h1v h2v[unfolded vv2_eq] idx1 nmem] len_eq
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> VScalar (vs1 ! idx)), \<Sigma>1) \<approx>
               (?\<eta>2(ssa_vname dst \<mapsto> VScalar (vs2 ! idx)), \<Sigma>2)"
      and wfa1: "wf_state (?\<eta>1(ssa_vname dst \<mapsto> VScalar (vs1 ! idx))) \<Sigma>1"
      and wfa2: "wf_state (?\<eta>2(ssa_vname dst \<mapsto> VScalar (vs2 ! idx))) \<Sigma>2" by simp_all
    from obs_equiv_val_has_type_fwd[OF wfa1 wfa2 eq1, of "ssa_vname dst" "VScalar (vs1 ! idx)" "VScalar (vs2 ! idx)" res_\<tau>] vt1
    have vt2: "val_has_type \<Sigma>2 (VScalar (vs2 ! idx)) res_\<tau>" by simp
    let ?ssa2' = "ssa2(dst \<mapsto> VScalar (vs2 ! idx))"
    from fr2 hv2_raw vv2_eq idx2 vt2 IRExtract
    have ok2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 ok2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" by blast
    have eq': "(restrict_ir_env lssa_m lslots_m ssa1' slots1', \<Sigma>1') \<approx>
               (restrict_ir_env lssa_m lslots_m ?ssa2' slots2, \<Sigma>2)"
    proof (cases "v_ssa \<in> lssa_m")
      case True
      have set_eq: "insert dst (insert v_ssa (lssa_m - {dst})) = lssa_m"
        using dst_in True by auto
      with ls_eq out1 eq1 show ?thesis by (simp add: set_eq)
    next
      case False
      from fr1 hv1 have ne_vd: "v_ssa \<noteq> dst" by (auto simp: DistIR.fresh_ssa_def)
      have set_eq: "insert dst (insert v_ssa (lssa_m - {dst})) - {v_ssa} = lssa_m"
        using dst_in False ne_vd by auto
      from obs_equiv_forgetting[OF wfa1 wfa2 eq1, of "ssa_vname v_ssa"] ls_eq out1
      show ?thesis by (simp add: set_eq)
    qed
    have sc': "slots_compat_live lslots_m slots1' slots2"
      using sc ls_eq out1 unfolding slots_compat_live_def by auto
    from ok2 wf2' dsub1 out1 sc' eq' show ?thesis
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2]) auto
  next
    case (IRInstance dst src)
    with kp lv_eq have dst_in: "dst \<in> lssa_m"
      and ls_eq: "lssa_s = (lssa_m - {dst}) \<union> {src}" "lslots_s = lslots_m" by auto
    from denote_ir_op_instance_inv[OF op_ok[unfolded IRInstance]] obtain a1 a1' where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and
      hs1: "ssa1 src = Some (VScalar a1)" and
      st1: "scalar_has_type \<Sigma>1 a1 TDist" and
      rep1: "fresh_scalar_inst \<Sigma>1 a1 = (a1', \<Sigma>1')" and
      out1: "ssa1' = ssa1(dst \<mapsto> VScalar a1')" "slots1' = slots1" by blast
    from st1 obtain X1 where a1_eq: "a1 = SRV X1" by (cases a1) auto
    from fr1 dsub1 have fr2: "DistIR.fresh_ssa ssa2 slots2 dst"
      by (auto simp: DistIR.fresh_ssa_def)
    have h1s: "?\<eta>1 (ssa_vname src) = Some (VScalar (SRV X1))" using hs1 a1_eq ls_eq by simp
    from fun_cong[OF sh_eq, of "ssa_vname src"] h1s ls_eq
    obtain v2 where hs2_raw: "ssa2 src = Some v2" and h2s: "?\<eta>2 (ssa_vname src) = Some v2"
      and shv: "shape_val (VScalar (SRV X1)) = shape_val v2"
      by (cases "ssa2 src") (auto simp: shape_env_def)
    from shv obtain a2 where "v2 = VScalar a2" by (cases v2) auto
    with shv obtain X2 where v2_eq: "v2 = VScalar (SRV X2)" by (cases a2) auto
    from obs_equiv_val_has_type_fwd[OF wf_r1 wf_r2 eq h1s h2s[unfolded v2_eq], of "TScalar TDist"] st1 a1_eq
    have st2: "scalar_has_type \<Sigma>2 (SRV X2) TDist" by simp
    let ?s1 = "fresh_inst \<Sigma>1"
    let ?s2 = "fresh_inst \<Sigma>2"
    let ?a2' = "SRV (proj_inst ?s2)"
    let ?\<Sigma>2' = "\<Sigma>2(?s2 \<mapsto> out_law \<Sigma>2 (SRV X2))"
    from fr1 have nmem: "ssa_vname dst \<notin> dom ?\<eta>1"
      by (auto simp: DistIR.fresh_ssa_def domIff)
    from a1_eq rep1 have a1'_eq: "a1' = SRV (proj_inst ?s1)"
      and s1'_eq: "\<Sigma>1' = \<Sigma>1(?s1 \<mapsto> out_law \<Sigma>1 (SRV X1))" by (auto simp: Let_def)
    from A3_dist_indep_step[OF wf_r1 wf_r2 eq h1s h2s[unfolded v2_eq] nmem refl s1'_eq refl refl]
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> VScalar a1'), \<Sigma>1') \<approx>
               (?\<eta>2(ssa_vname dst \<mapsto> VScalar ?a2'), ?\<Sigma>2')"
      and wfa1: "wf_state (?\<eta>1(ssa_vname dst \<mapsto> VScalar a1')) \<Sigma>1'"
      and wfa2: "wf_state (?\<eta>2(ssa_vname dst \<mapsto> VScalar ?a2')) ?\<Sigma>2'"
      using a1'_eq by blast+
    let ?ssa2' = "ssa2(dst \<mapsto> VScalar ?a2')"
    from fr2 hs2_raw v2_eq st2 IRInstance
    have ok2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (?ssa2', slots2, ?\<Sigma>2')"
      by (simp add: denote_ir_op_def Let_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 ok2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) ?\<Sigma>2'" by blast
    have eq': "(restrict_ir_env lssa_m lslots_m ssa1' slots1', \<Sigma>1') \<approx>
               (restrict_ir_env lssa_m lslots_m ?ssa2' slots2, ?\<Sigma>2')"
    proof (cases "src \<in> lssa_m")
      case True
      have set_eq: "insert dst (insert src (lssa_m - {dst})) = lssa_m"
        using dst_in True by auto
      with ls_eq out1 eq1 show ?thesis by (simp add: set_eq)
    next
      case False
      from fr1 hs1 have ne_sd: "src \<noteq> dst" by (auto simp: DistIR.fresh_ssa_def)
      have set_eq: "insert dst (insert src (lssa_m - {dst})) - {src} = lssa_m"
        using dst_in False ne_sd by auto
      from obs_equiv_forgetting[OF wfa1 wfa2 eq1, of "ssa_vname src"] ls_eq out1
      show ?thesis by (simp add: set_eq)
    qed
    have sc': "slots_compat_live lslots_m slots1' slots2"
      using sc ls_eq out1 unfolding slots_compat_live_def by auto
    from ok2 wf2' dsub1 out1 sc' eq' show ?thesis
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ ?\<Sigma>2']) auto
  qed
qed

lemma dce_ops_step_skip:
  assumes wfl: "wf_law_env L"
    and wf1: "wf_state (lift_ir_env ssa1 slots1) \<Sigma>1"
    and wf2: "wf_state (lift_ir_env ssa2 slots2) \<Sigma>2"
    and dsub1: "dom ssa2 \<subseteq> dom ssa1" "dom slots2 \<subseteq> dom slots1"
    and lfin: "finite lssa_m" "finite lslots_m"
    and lv_eq: "live_step (lssa_m, lslots_m) op = (lssa_s, lslots_s)"
    and nkp: "\<not> keep_op (lssa_m, lslots_m) op"
    and sc: "slots_compat_live lslots_s slots1 slots2"
    and eq: "(restrict_ir_env lssa_s lslots_s ssa1 slots1, \<Sigma>1) \<approx>
             (restrict_ir_env lssa_s lslots_s ssa2 slots2, \<Sigma>2)"
    and op_ok: "denote_ir_op L (ssa1, slots1, \<Sigma>1) op = Some (ssa1', slots1', \<Sigma>1')"
  shows "dom ssa2 \<subseteq> dom ssa1' \<and> dom slots2 \<subseteq> dom slots1' \<and>
         slots_compat_live lslots_m slots1' slots2 \<and>
         (restrict_ir_env lssa_m lslots_m ssa1' slots1', \<Sigma>1') \<approx>
         (restrict_ir_env lssa_m lslots_m ssa2 slots2, \<Sigma>2)"
proof -
  from lv_eq live_step_not_kept_eq[OF nkp] have ls_eq: "lssa_s = lssa_m" "lslots_s = lslots_m"
    by simp_all
  note pr1 = denote_ir_op_preserves_wf[OF wfl wf1 op_ok]
  from wf_state_restrict_ir_env[OF wf1 lfin]
  have wf_r1: "wf_state (restrict_ir_env lssa_m lslots_m ssa1 slots1) \<Sigma>1" .
  have op_local:
    "(ssa1' = ssa1 \<and> (\<forall>s \<in> lslots_m. slots1' s = slots1 s)) \<or>
     (slots1' = slots1 \<and> (\<forall>x \<in> lssa_m. ssa1' x = ssa1 x))"
  proof (cases op)
    case (IRStore v slot)
    with nkp denote_ir_op_store_inv[OF op_ok[unfolded IRStore]] show ?thesis
      by (intro disjI1) auto
  next
    case (IRLoad dst slot \<tau>)
    with nkp denote_ir_op_load_inv[OF op_ok[unfolded IRLoad]] show ?thesis
      by (intro disjI2) auto
  next
    case (IROp dst bop lhs rhs res_\<tau>)
    with nkp denote_ir_op_op_inv[OF op_ok[unfolded IROp]] show ?thesis
      by (intro disjI2) auto
  next
    case (IRDot dst lhs rhs res_\<tau>)
    with nkp denote_ir_op_dot_inv[OF op_ok[unfolded IRDot]] show ?thesis
      by (intro disjI2) auto
  next
    case (IRVec dst elems res_\<tau>)
    with nkp denote_ir_op_vec_inv[OF op_ok[unfolded IRVec]] show ?thesis
      by (intro disjI2) auto
  next
    case (IRExtract dst v_ssa idx res_\<tau>)
    with nkp denote_ir_op_extract_inv[OF op_ok[unfolded IRExtract]] show ?thesis
      by (intro disjI2) auto
  next
    case (IRInstance dst src)
    with nkp denote_ir_op_instance_inv[OF op_ok[unfolded IRInstance]] show ?thesis
      by (intro disjI2) auto
  qed (use nkp op_ok in \<open>auto simp: denote_ir_op_def Let_def split: if_splits\<close>)
  have r1_eq: "restrict_ir_env lssa_m lslots_m ssa1' slots1' =
               restrict_ir_env lssa_m lslots_m ssa1 slots1"
    using op_local by (intro ext; case_tac x rule: list.exhaust)
      (auto simp: restrict_ir_env_def lift_ir_env_def)
  have sc_eq: "slots_compat_live lslots_m slots1' slots2"
    using op_local sc ls_eq unfolding slots_compat_live_def by auto
  from obs_equiv_table_ext[OF wf_r1] pr1
  have eq_ext: "(restrict_ir_env lssa_m lslots_m ssa1 slots1, \<Sigma>1) \<approx>
                (restrict_ir_env lssa_m lslots_m ssa1 slots1, \<Sigma>1')"
    by blast
  from eq_ext eq ls_eq r1_eq
  have eq': "(restrict_ir_env lssa_m lslots_m ssa1' slots1', \<Sigma>1') \<approx>
             (restrict_ir_env lssa_m lslots_m ssa2 slots2, \<Sigma>2)"
    by (simp add: obs_equiv_def)
  from dsub1 pr1 sc_eq eq' show ?thesis by blast
qed

lemma dce_ops_sound:
  assumes wfl: "wf_law_env L"
  shows "wf_state (lift_ir_env ssa1 slots1) \<Sigma>1 \<Longrightarrow>
         wf_state (lift_ir_env ssa2 slots2) \<Sigma>2 \<Longrightarrow>
         dom ssa2 \<subseteq> dom ssa1 \<Longrightarrow> dom slots2 \<subseteq> dom slots1 \<Longrightarrow>
         finite lssa_e \<Longrightarrow> finite lslots_e \<Longrightarrow>
         live_before (lssa_e, lslots_e) ops = (lssa_s, lslots_s) \<Longrightarrow>
         slots_compat_live lslots_s slots1 slots2 \<Longrightarrow>
         (restrict_ir_env lssa_s lslots_s ssa1 slots1, \<Sigma>1) \<approx>
         (restrict_ir_env lssa_s lslots_s ssa2 slots2, \<Sigma>2) \<Longrightarrow>
         denote_ir_ops L (ssa1, slots1, \<Sigma>1) ops = Some (ssa1', slots1', \<Sigma>1') \<Longrightarrow>
         \<exists>ssa2' slots2' \<Sigma>2'.
           denote_ir_ops L (ssa2, slots2, \<Sigma>2) (rev (dce_ops_rev (lssa_e, lslots_e) (rev ops))) =
             Some (ssa2', slots2', \<Sigma>2') \<and>
           wf_state (lift_ir_env ssa2' slots2') \<Sigma>2' \<and>
           (restrict_ir_env lssa_e lslots_e ssa1' slots1', \<Sigma>1') \<approx>
           (restrict_ir_env lssa_e lslots_e ssa2' slots2', \<Sigma>2')"
proof (induction ops arbitrary: ssa1 slots1 \<Sigma>1 ssa2 slots2 \<Sigma>2 lssa_s lslots_s)
  case Nil
  then show ?case by (simp add: live_before_def)
next
  case (Cons op ops')
  obtain lssa_m lslots_m where lv_mid: "live_before (lssa_e, lslots_e) ops' = (lssa_m, lslots_m)"
    by (cases "live_before (lssa_e, lslots_e) ops'") auto
  from Cons.prems(7) lv_mid have lv_st: "live_step (lssa_m, lslots_m) op = (lssa_s, lslots_s)"
    by (simp add: live_before_def)
  from live_before_finite[of "(lssa_e, lslots_e)" ops'] Cons.prems(5,6) lv_mid
  have fin_m: "finite lssa_m" "finite lslots_m" by simp_all
  from Cons.prems(10) obtain ssa1_m slots1_m \<Sigma>1_m where
    op1: "denote_ir_op L (ssa1, slots1, \<Sigma>1) op = Some (ssa1_m, slots1_m, \<Sigma>1_m)" and
    rest1: "denote_ir_ops L (ssa1_m, slots1_m, \<Sigma>1_m) ops' = Some (ssa1', slots1', \<Sigma>1')"
    by (auto split: option.splits prod.splits)
  from denote_ir_op_preserves_wf[OF wfl Cons.prems(1) op1]
  have wf1_m: "wf_state (lift_ir_env ssa1_m slots1_m) \<Sigma>1_m" by blast
  show ?case
  proof (cases "keep_op (lssa_m, lslots_m) op")
    case True
    from dce_ops_step_keep[OF wfl Cons.prems(1,2,3,4) fin_m lv_st True Cons.prems(8,9) op1]
    obtain ssa2_m slots2_m \<Sigma>2_m where
      op2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (ssa2_m, slots2_m, \<Sigma>2_m)" and
      wf2_m: "wf_state (lift_ir_env ssa2_m slots2_m) \<Sigma>2_m" and
      dsub_m1: "dom ssa2_m \<subseteq> dom ssa1_m" and dsub_m2: "dom slots2_m \<subseteq> dom slots1_m" and
      sc_m: "slots_compat_live lslots_m slots1_m slots2_m" and
      eq_m: "(restrict_ir_env lssa_m lslots_m ssa1_m slots1_m, \<Sigma>1_m) \<approx>
             (restrict_ir_env lssa_m lslots_m ssa2_m slots2_m, \<Sigma>2_m)"
      by blast
    from Cons.IH[OF wf1_m wf2_m dsub_m1 dsub_m2 Cons.prems(5,6) lv_mid sc_m eq_m rest1]
    obtain ssa2' slots2' \<Sigma>2' where
      rest2: "denote_ir_ops L (ssa2_m, slots2_m, \<Sigma>2_m) (rev (dce_ops_rev (lssa_e, lslots_e) (rev ops'))) =
              Some (ssa2', slots2', \<Sigma>2')" and
      wf2': "wf_state (lift_ir_env ssa2' slots2') \<Sigma>2'" and
      eq': "(restrict_ir_env lssa_e lslots_e ssa1' slots1', \<Sigma>1') \<approx>
            (restrict_ir_env lssa_e lslots_e ssa2' slots2', \<Sigma>2')"
      by blast
    from dce_ops_Cons True lv_mid op2 rest2 wf2' eq'
    show ?thesis by simp
  next
    case False
    from dce_ops_step_skip[OF wfl Cons.prems(1,2,3,4) fin_m lv_st False Cons.prems(8,9) op1]
    have dsub_m1: "dom ssa2 \<subseteq> dom ssa1_m" and dsub_m2: "dom slots2 \<subseteq> dom slots1_m" and
      sc_m: "slots_compat_live lslots_m slots1_m slots2" and
      eq_m: "(restrict_ir_env lssa_m lslots_m ssa1_m slots1_m, \<Sigma>1_m) \<approx>
             (restrict_ir_env lssa_m lslots_m ssa2 slots2, \<Sigma>2)"
      by blast+
    from Cons.IH[OF wf1_m Cons.prems(2) dsub_m1 dsub_m2 Cons.prems(5,6) lv_mid sc_m eq_m rest1]
    obtain ssa2' slots2' \<Sigma>2' where
      rest2: "denote_ir_ops L (ssa2, slots2, \<Sigma>2) (rev (dce_ops_rev (lssa_e, lslots_e) (rev ops'))) =
              Some (ssa2', slots2', \<Sigma>2')" and
      wf2': "wf_state (lift_ir_env ssa2' slots2') \<Sigma>2'" and
      eq': "(restrict_ir_env lssa_e lslots_e ssa1' slots1', \<Sigma>1') \<approx>
            (restrict_ir_env lssa_e lslots_e ssa2' slots2', \<Sigma>2')"
      by blast
    from dce_ops_Cons False lv_mid rest2 wf2' eq'
    show ?thesis by simp
  qed
qed

lemma denote_ir_ops_preserves_wf_from_empty:
  assumes wfl: "wf_law_env L"
    and ok: "denote_ir_ops L (Map.empty, Map.empty, Map.empty) ops = Some (ssa, slots, \<Sigma>)"
  shows "wf_state (lift_ir_env ssa slots) \<Sigma>"
proof -
  have wf0: "wf_state (lift_ir_env Map.empty Map.empty) Map.empty"
    by (simp add: lift_ir_env_def wf_state_def)
  have aux: "\<And>ssa0 slots0 \<Sigma>0. wf_state (lift_ir_env ssa0 slots0) \<Sigma>0 \<Longrightarrow>
               denote_ir_ops L (ssa0, slots0, \<Sigma>0) ops = Some (ssa, slots, \<Sigma>) \<Longrightarrow>
               wf_state (lift_ir_env ssa slots) \<Sigma>"
  proof (induction ops arbitrary: ssa0 slots0 \<Sigma>0 ssa slots \<Sigma>)
    case Nil
    then show ?case by simp
  next
    case (Cons op ops')
    then obtain ssa1 slots1 \<Sigma>1 where
      s1: "denote_ir_op L (ssa0, slots0, \<Sigma>0) op = Some (ssa1, slots1, \<Sigma>1)" and
      s2: "denote_ir_ops L (ssa1, slots1, \<Sigma>1) ops' = Some (ssa, slots, \<Sigma>)"
      by (auto split: option.splits prod.splits)
    from denote_ir_op_preserves_wf[OF wfl Cons.prems(1) s1]
    have wf1: "wf_state (lift_ir_env ssa1 slots1) \<Sigma>1" by blast
    from Cons.IH[OF wf1 s2] show ?case .
  qed
  from aux[OF wf0 ok] show ?thesis .
qed

lemma dce_ir_prog_correct:
  assumes wfl: "wf_law_env L"
    and ok: "denote_ir L ir = Some \<mu>"
  shows "denote_ir L (dce_ir_prog ir) = Some \<mu>"
proof -
  obtain ops ret_ssa ret_\<tau> where ir_eq: "ir = IRProg ops ret_ssa ret_\<tau>" by (cases ir) auto
  with ok obtain ssa1 slots1 \<Sigma>1 a1 where
    dops1: "denote_ir_ops L (Map.empty, Map.empty, Map.empty) ops = Some (ssa1, slots1, \<Sigma>1)" and
    hr1: "ssa1 ret_ssa = Some (VScalar a1)" and
    sc_ret: "is_scalar_ty ret_\<tau>" and
    vt1: "val_has_type \<Sigma>1 (VScalar a1) ret_\<tau>" and
    mu_eq: "\<mu> = out_law \<Sigma>1 a1"
    by (auto simp: denote_ir_def split: option.splits prod.splits val.splits if_splits)
  have wf0: "wf_state (lift_ir_env Map.empty Map.empty) Map.empty"
    by (simp add: lift_ir_env_def wf_state_def)
  from denote_ir_ops_preserves_wf_from_empty[OF wfl dops1]
  have wf1: "wf_state (lift_ir_env ssa1 slots1) \<Sigma>1" .
  obtain lssa_s lslots_s where lv_st: "live_before ({ret_ssa}, {}) ops = (lssa_s, lslots_s)"
    by (cases "live_before ({ret_ssa}, {}) ops") auto
  have sc0: "slots_compat_live lslots_s Map.empty Map.empty"
    by (simp add: slots_compat_live_def)
  have eq0: "(restrict_ir_env lssa_s lslots_s Map.empty Map.empty, Map.empty) \<approx>
             (restrict_ir_env lssa_s lslots_s Map.empty Map.empty, Map.empty)"
    by (simp add: obs_equiv_def)
  from dce_ops_sound[OF wfl wf0 wf0 subset_refl subset_refl _ _ lv_st sc0 eq0 dops1]
  obtain ssa2 slots2 \<Sigma>2 where
    dops2: "denote_ir_ops L (Map.empty, Map.empty, Map.empty) (rev (dce_ops_rev ({ret_ssa}, {}) (rev ops))) =
            Some (ssa2, slots2, \<Sigma>2)" and
    wf2: "wf_state (lift_ir_env ssa2 slots2) \<Sigma>2" and
    eq_end: "(restrict_ir_env {ret_ssa} {} ssa1 slots1, \<Sigma>1) \<approx>
             (restrict_ir_env {ret_ssa} {} ssa2 slots2, \<Sigma>2)"
    by auto
  from wf_state_restrict_ir_env[OF wf1] wf_state_restrict_ir_env[OF wf2]
  have wfr1: "wf_state (restrict_ir_env {ret_ssa} {} ssa1 slots1) \<Sigma>1"
    and wfr2: "wf_state (restrict_ir_env {ret_ssa} {} ssa2 slots2) \<Sigma>2" by simp_all
  have h1r: "restrict_ir_env {ret_ssa} {} ssa1 slots1 (ssa_vname ret_ssa) = Some (VScalar a1)"
    using hr1 by simp
  from eq_end have sh_eq: "shape_env (restrict_ir_env {ret_ssa} {} ssa1 slots1) =
                          shape_env (restrict_ir_env {ret_ssa} {} ssa2 slots2)"
    by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of "ssa_vname ret_ssa"] h1r
  obtain v2 where hr2_raw: "ssa2 ret_ssa = Some v2"
    and h2r: "restrict_ir_env {ret_ssa} {} ssa2 slots2 (ssa_vname ret_ssa) = Some v2"
    and shv: "shape_val (VScalar a1) = shape_val v2"
    by (cases "ssa2 ret_ssa") (auto simp: shape_env_def)
  from shv obtain a2 where v2_eq: "v2 = VScalar a2" and sha: "shape_scalar a1 = shape_scalar a2"
    by (cases v2) auto
  from obs_equiv_val_has_type_fwd[OF wfr1 wfr2 eq_end h1r h2r[unfolded v2_eq] vt1]
  have vt2: "val_has_type \<Sigma>2 (VScalar a2) ret_\<tau>" .
  have out_eq: "out_law \<Sigma>2 a2 = out_law \<Sigma>1 a1"
  proof (cases a1)
    case (SReal r)
    with sha have "a2 = SReal r" by (cases a2) simp_all
    with SReal show ?thesis by simp
  next
    case (SRV X1)
    with sha obtain X2 where a2_eq: "a2 = SRV X2" by (cases a2) simp_all
    from out_law_eq_of_obs_equiv[OF wfr1 wfr2 eq_end h1r[unfolded SRV] h2r[unfolded v2_eq a2_eq]]
         SRV a2_eq show ?thesis by simp
  qed
  from ir_eq dops2 hr2_raw v2_eq sc_ret vt2 out_eq mu_eq
  show ?thesis by (simp add: dce_ir_prog_def denote_ir_def)
qed

section \<open>History-Replay Pass Correctness\<close>

fun replay_val :: "(nat \<Rightarrow> nat) \<Rightarrow> val \<Rightarrow> val" where
  "replay_val \<pi> (VScalar a) = VScalar (replay_scalar \<pi> a)"
| "replay_val \<pi> (VVec vs) = VVec (map (replay_scalar \<pi>) vs)"

lemma replay_scalar_op_scalar[simp]:
  "op_scalar (replay_scalar \<pi> a) bop (replay_scalar \<pi> b) =
   replay_scalar \<pi> (op_scalar a bop b)"
  by (cases a; cases b) (simp_all add: replay_rv_def fun_eq_iff)

lemma replay_val_op_val:
  "op_val (replay_val \<pi> v1) bop (replay_val \<pi> v2) =
   map_option (replay_val \<pi>) (op_val v1 bop v2)"
proof -
  have map2_op:
    "map2 (\<lambda>x y. op_scalar x opb y) (map (replay_scalar \<pi>) xs) (map (replay_scalar \<pi>) ys) =
     map (replay_scalar \<pi>) (map2 (\<lambda>x y. op_scalar x opb y) xs ys)"
    if "length xs = length ys" for xs ys opb
    using that by (intro nth_equalityI) simp_all
  show ?thesis
  proof (cases v1; cases v2; cases bop)
    fix vs ws assume v1: "v1 = VVec vs" and v2: "v2 = VVec ws" and b: "bop = Mul"
    have sr_elem: "is_sreal (replay_scalar \<pi> x) = is_sreal x" for x
      by (cases x) simp_all
    have sr: "(\<forall>v \<in> set (map (replay_scalar \<pi>) vs). is_sreal v) \<longleftrightarrow> (\<forall>v \<in> set vs. is_sreal v)"
      by (auto simp: sr_elem)
    have sw: "(\<forall>w \<in> set (map (replay_scalar \<pi>) ws). is_sreal w) \<longleftrightarrow> (\<forall>w \<in> set ws. is_sreal w)"
      by (auto simp: sr_elem)
    have at_rep: "at_val (replay_scalar \<pi> a) \<omega> = at_val a (\<lambda>t. \<omega> (\<pi> t))" for a \<omega>
      by (cases a) (simp_all add: replay_rv_def)
    show ?thesis
    proof (cases "vs \<noteq> [] \<and> length vs = length ws")
      case False
      with v1 v2 b show ?thesis by auto
    next
      case True
      show ?thesis
      proof (cases "(\<forall>v \<in> set vs. is_sreal v) \<and> (\<forall>w \<in> set ws. is_sreal w)")
        case True_sr: True
        with v1 v2 b True sr sw
        have m1: "map2 (\<lambda>v w. strict_op Mul (at_val v (\<lambda>_. None)) (at_val w (\<lambda>_. None)))
                       (map (replay_scalar \<pi>) vs) (map (replay_scalar \<pi>) ws) =
                  map2 (\<lambda>v w. strict_op Mul (at_val v (\<lambda>_. None)) (at_val w (\<lambda>_. None))) vs ws"
          by (intro nth_equalityI) (simp_all add: at_rep)
        with v1 v2 b True True_sr sr sw show ?thesis by simp
      next
        case False_sr: False
        have m2: "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>))
                       (map (replay_scalar \<pi>) vs) (map (replay_scalar \<pi>) ws) =
                  map2 (\<lambda>v w. strict_op Mul (at_val v (\<lambda>t. \<omega> (\<pi> t))) (at_val w (\<lambda>t. \<omega> (\<pi> t)))) vs ws" for \<omega>
          using True by (intro nth_equalityI) (simp_all add: at_rep)
        with v1 v2 b True False_sr sr sw show ?thesis
          by (simp add: replay_rv_def fun_eq_iff)
      qed
    qed
  qed (auto simp: map2_op)
qed

lemma replay_val_reads_only_cong:
  assumes "reads_only_val T v"
    and "\<forall>t \<in> T. \<pi>1 t = \<pi>2 t"
  shows "replay_val \<pi>1 v = replay_val \<pi>2 v"
proof -
  have sc_cong: "replay_scalar \<pi>1 a = replay_scalar \<pi>2 a" if "reads_only_scalar T a" for a
    using that assms(2)
    by (cases a) (auto simp: replay_rv_def reads_only_rv_def fun_eq_iff restrict_def)
  show ?thesis using assms(1) sc_cong
    by (cases v) (auto intro: list.map_cong)
qed

lemma replay_val_wf_reads_only:
  assumes "val_has_type \<Sigma>2 v \<tau>" "finite T" "reads_only_val T v"
    and "wf_table \<Sigma>2'" "\<pi> ` T \<subseteq> dom \<Sigma>2'"
  shows "val_has_type \<Sigma>2' (replay_val \<pi> v) \<tau> \<and> reads_only_val (\<pi> ` T) (replay_val \<pi> v)"
proof -
  have sc_ok: "scalar_has_type \<Sigma>2' (replay_scalar \<pi> a) \<alpha> \<and>
               reads_only_scalar (\<pi> ` T) (replay_scalar \<pi> a)"
    if "scalar_has_type \<Sigma>2 a \<alpha>" "reads_only_scalar T a" for a \<alpha>
  proof (cases \<alpha>)
    case TReal
    with that show ?thesis by (cases a) simp_all
  next
    case TDist
    with that obtain X where a_eq: "a = SRV X" and rv: "is_rv X" and ro: "reads_only_rv T X"
      by (cases a) auto
    from replay_rv_wf[OF rv assms(2) ro]
    have rv': "is_rv (replay_rv \<pi> X)" and ro': "reads_only_rv (\<pi> ` T) (replay_rv \<pi> X)" .
    from F1_enlarge_rv[OF ro' assms(5)] rv' ro' a_eq TDist
    show ?thesis by simp
  qed
  show ?thesis using assms(1,3)
  proof (cases v; cases \<tau>)
    case (VScalar a)
    case (TScalar \<alpha>)
    with VScalar assms(1,3) sc_ok show ?thesis by simp
  next
    case (VVec vs)
    case (TVec \<alpha>s)
    with VVec assms(1,3) have ne: "vs \<noteq> []"
      and l2: "list_all2 (scalar_has_type \<Sigma>2) vs \<alpha>s"
      and ros: "\<forall>a \<in> set vs. reads_only_scalar T a" by simp_all
    have l2': "list_all2 (scalar_has_type \<Sigma>2') (map (replay_scalar \<pi>) vs) \<alpha>s"
      using l2 ros by (auto simp: list_all2_conv_all_nth sc_ok)
    have ros'': "\<forall>i < length vs. reads_only_scalar (\<pi> ` T) (replay_scalar \<pi> (vs ! i))"
      using l2 ros by (auto simp: list_all2_conv_all_nth sc_ok)
    with VVec TVec ne l2' show ?thesis
      by (auto simp: in_set_conv_nth)
  qed simp_all
qed

lemma op_val_reads_only:
  assumes "reads_only_val T v1" "reads_only_val T v2" "op_val v1 bop v2 = Some v"
  shows "reads_only_val T v"
proof -
  have sc_ro: "reads_only_scalar T (op_scalar a opb b)"
    if ra: "reads_only_scalar T a" and rb: "reads_only_scalar T b" for a b opb
  proof -
    have ro_strict: "reads_only_rv T (\<lambda>\<omega>. strict_op opb (at_val a \<omega>) (at_val b \<omega>))"
      unfolding reads_only_rv_def
    proof (intro allI impI)
      fix \<omega> \<omega>' :: outcome assume eq: "restrict \<omega> T = restrict \<omega>' T"
      from reads_only_scalar_at_val[OF ra eq] reads_only_scalar_at_val[OF rb eq]
      show "strict_op opb (at_val a \<omega>) (at_val b \<omega>) = strict_op opb (at_val a \<omega>') (at_val b \<omega>')"
        by simp
    qed
    then show ?thesis by (cases a; cases b) simp_all
  qed
  have vec_op_ro: "reads_only_val T (VVec (map2 (\<lambda>x y. op_scalar x opb y) xs ys))"
    if rxs: "reads_only_val T (VVec xs)" and rys: "reads_only_val T (VVec ys)"
      and eqlen: "length xs = length ys" for xs ys opb
    using rxs rys eqlen by (auto intro!: sc_ro dest: set_zip_leftD set_zip_rightD)
  show ?thesis using assms
  proof (cases v1; cases v2; cases bop)
    fix vs ws assume v1_eq: "v1 = VVec vs" and v2_eq: "v2 = VVec ws" and b_eq: "bop = Mul"
    from v1_eq v2_eq b_eq assms(1,2,3) show ?thesis
    proof (cases "vs \<noteq> [] \<and> length vs = length ws")
      case False
      with v1_eq v2_eq b_eq assms(3) show ?thesis by simp
    next
      case True
      note len = True
      show ?thesis
      proof (cases "(\<forall>x \<in> set vs. is_sreal x) \<and> (\<forall>y \<in> set ws. is_sreal y)")
        case True
        with v1_eq v2_eq b_eq len assms(3) show ?thesis by auto
      next
        case False
        have ro_dot:
          "reads_only_rv T (\<lambda>\<omega>. foldl (strict_op Add) (Some 0)
             (map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>) (at_val y \<omega>)) vs ws))"
          unfolding reads_only_rv_def
        proof (intro allI impI)
          fix \<omega> \<omega>' :: outcome assume eq: "restrict \<omega> T = restrict \<omega>' T"
          have m_eq: "map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>) (at_val y \<omega>)) vs ws =
                      map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>') (at_val y \<omega>')) vs ws"
          proof (intro nth_equalityI)
            show "length (map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>) (at_val y \<omega>)) vs ws) =
                  length (map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>') (at_val y \<omega>')) vs ws)"
              by simp
          next
            fix i assume hi: "i < length (map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>) (at_val y \<omega>)) vs ws)"
            with len have hi1: "i < length vs" and hi2: "i < length ws" by simp_all
            from v1_eq v2_eq assms(1,2) hi1 hi2
            have r1: "reads_only_scalar T (vs ! i)" and r2: "reads_only_scalar T (ws ! i)"
              by (simp_all add: nth_mem)
            from reads_only_scalar_at_val[OF r1 eq] reads_only_scalar_at_val[OF r2 eq] hi1 hi2
            show "map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>) (at_val y \<omega>)) vs ws ! i =
                  map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>') (at_val y \<omega>')) vs ws ! i"
              by simp
          qed
          show "foldl (strict_op Add) (Some 0)
                  (map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>) (at_val y \<omega>)) vs ws) =
                foldl (strict_op Add) (Some 0)
                  (map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>') (at_val y \<omega>')) vs ws)"
            by (rule arg_cong[OF m_eq])
        qed
        with v1_eq v2_eq b_eq len False assms(3) show ?thesis by (auto simp: strict_sum_def split: if_splits)
      qed
    qed
  qed (auto intro!: sc_ro simp: set_zip nth_mem split: if_splits)
qed

fun defs_ok :: "law_env \<Rightarrow> ssa_env \<Rightarrow> law_table \<Rightarrow> ir_op list \<Rightarrow> bool" where
  "defs_ok _ _ _ [] = True"
| "defs_ok L ssa \<Sigma> (op # rest) =
     (defs_ok L ssa \<Sigma> rest \<and>
      is_pure_vdist_op op \<and>
      the (op_dst op) \<notin> set (map (the \<circ> op_dst) rest) \<and>
      (case op of
         IRConst d r \<Rightarrow>
           ssa d = Some (VScalar (SReal (Some (of_rat r))))
       | IRDist d k \<Rightarrow>
           is_real_law (L k) \<and>
           (\<exists>t \<in> dom \<Sigma>. \<Sigma> t = Some (embed_real_law (L k)) \<and>
                       ssa d = Some (VScalar (SRV (proj_inst t))) \<and>
                       (\<forall>d' k'. IRDist d' k' \<in> set rest \<longrightarrow>
                                ssa d' \<noteq> Some (VScalar (SRV (proj_inst t)))))
       | IROp d bop l r res_\<tau> \<Rightarrow>
           (\<exists>v1 v2 v. ssa l = Some v1 \<and> ssa r = Some v2 \<and>
                      \<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2) \<and>
                      op_val v1 bop v2 = Some v \<and> val_has_type \<Sigma> v res_\<tau> \<and>
                      ssa d = Some v)
       | IRDot d l r res_\<tau> \<Rightarrow>
           (\<exists>xs ys v. ssa l = Some (VVec xs) \<and> ssa r = Some (VVec ys) \<and>
                      op_val (VVec xs) Mul (VVec ys) = Some v \<and> val_has_type \<Sigma> v res_\<tau> \<and>
                      ssa d = Some v)
       | IRVec d elems res_\<tau> \<Rightarrow>
           elems \<noteq> [] \<and>
           (\<exists>as. lookup_scalars ssa elems = Some as \<and> val_has_type \<Sigma> (VVec as) res_\<tau> \<and>
                 ssa d = Some (VVec as))
       | IRExtract d v_ssa idx res_\<tau> \<Rightarrow>
           (\<exists>vs. ssa v_ssa = Some (VVec vs) \<and> idx < length vs \<and>
                 val_has_type \<Sigma> (VScalar (vs ! idx)) res_\<tau> \<and>
                 ssa d = Some (VScalar (vs ! idx)))
       | _ \<Rightarrow> False))"

lemma lookup_scalars_mono:
  "lookup_scalars ssa elems = Some as \<Longrightarrow> (\<forall>x \<in> dom ssa. ssa' x = ssa x) \<Longrightarrow>
   lookup_scalars ssa' elems = Some as"
proof (induction elems arbitrary: as)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  from Cons.prems(1) obtain w where hw: "ssa e = Some w" by (cases "ssa e") auto
  from Cons.prems(1) hw obtain a where he: "ssa e = Some (VScalar a)" by (cases w) auto
  from Cons.prems(1) he obtain as' where
    rest: "lookup_scalars ssa es = Some as'" and aeq: "as = a # as'"
    by (cases "lookup_scalars ssa es") auto
  have edom: "e \<in> dom ssa" using he by blast
  from edom Cons.prems(2) he have he': "ssa' e = Some (VScalar a)" by simp
  from he' Cons.IH[OF rest Cons.prems(2)] aeq show ?case by simp
qed

lemma defs_ok_mono:
  assumes "defs_ok L ssa \<Sigma> defs_rev"
    and "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and "\<forall>x \<in> dom ssa. ssa' x = ssa x"
  shows "defs_ok L ssa' \<Sigma>' defs_rev"
  using assms(1)
proof (induction defs_rev)
  case Nil
  then show ?case by simp
next
  case (Cons op rest)
  from Cons.prems(1) have d_rest: "defs_ok L ssa \<Sigma> rest"
    and pure: "is_pure_vdist_op op"
    and dist_d: "the (op_dst op) \<notin> set (map (the \<circ> op_dst) rest)" by simp_all
  from Cons.IH[OF d_rest] have ih: "defs_ok L ssa' \<Sigma>' rest" .
  have ag: "ssa' x = ssa x" if "ssa x = Some v" for x v
    using assms(4) that by blast
  have op_ok': "case op of
         IRConst d r \<Rightarrow> ssa' d = Some (VScalar (SReal (Some (of_rat r))))
       | IRDist d k \<Rightarrow> is_real_law (L k) \<and>
           (\<exists>t \<in> dom \<Sigma>'. \<Sigma>' t = Some (embed_real_law (L k)) \<and>
                        ssa' d = Some (VScalar (SRV (proj_inst t))) \<and>
                        (\<forall>d' k'. IRDist d' k' \<in> set rest \<longrightarrow>
                                 ssa' d' \<noteq> Some (VScalar (SRV (proj_inst t)))))
       | IROp d bop l r res_\<tau> \<Rightarrow>
           (\<exists>v1 v2 v. ssa' l = Some v1 \<and> ssa' r = Some v2 \<and>
                      \<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2) \<and>
                      op_val v1 bop v2 = Some v \<and> val_has_type \<Sigma>' v res_\<tau> \<and>
                      ssa' d = Some v)
       | IRDot d l r res_\<tau> \<Rightarrow>
           (\<exists>xs ys v. ssa' l = Some (VVec xs) \<and> ssa' r = Some (VVec ys) \<and>
                      op_val (VVec xs) Mul (VVec ys) = Some v \<and> val_has_type \<Sigma>' v res_\<tau> \<and>
                      ssa' d = Some v)
       | IRVec d elems res_\<tau> \<Rightarrow>
           elems \<noteq> [] \<and>
           (\<exists>as. lookup_scalars ssa' elems = Some as \<and> val_has_type \<Sigma>' (VVec as) res_\<tau> \<and>
                 ssa' d = Some (VVec as))
       | IRExtract d v_ssa idx res_\<tau> \<Rightarrow>
           (\<exists>vs. ssa' v_ssa = Some (VVec vs) \<and> idx < length vs \<and>
                 val_has_type \<Sigma>' (VScalar (vs ! idx)) res_\<tau> \<and>
                 ssa' d = Some (VScalar (vs ! idx)))
       | _ \<Rightarrow> False"
  proof (cases op)
    case (IRConst d r)
    with Cons.prems(1) ag show ?thesis by auto
  next
    case (IRDist d k)
    with Cons.prems(1) obtain t where
      isk: "is_real_law (L k)" and tdom: "t \<in> dom \<Sigma>" and
      tsig: "\<Sigma> t = Some (embed_real_law (L k))" and
      hs: "ssa d = Some (VScalar (SRV (proj_inst t)))" and
      uniq: "\<forall>d' k'. IRDist d' k' \<in> set rest \<longrightarrow> ssa d' \<noteq> Some (VScalar (SRV (proj_inst t)))"
      by auto
    from assms(3) tsig tdom have tsig': "\<Sigma>' t = Some (embed_real_law (L k))"
      by (auto simp: table_ext_def map_le_def)
    have ag_d': "ssa' d' = ssa d'" if d'_in: "IRDist d' k' \<in> set rest" for d' k'
    proof -
      from d_rest d'_in have "\<exists>t'. ssa d' = Some (VScalar (SRV (proj_inst t')))"
      proof (induction rest)
        case Nil
        then show ?case by simp
      next
        case (Cons q qs)
        then show ?case by (cases "q = IRDist d' k'") auto
      qed
      with ag show ?thesis by blast
    qed
    have uniq': "\<forall>d' k'. IRDist d' k' \<in> set rest \<longrightarrow> ssa' d' \<noteq> Some (VScalar (SRV (proj_inst t)))"
      using uniq ag_d' by auto
    from tsig' have tdom': "t \<in> dom \<Sigma>'" by blast
    from IRDist isk tdom' tsig' hs ag[OF hs] uniq' show ?thesis by auto
  next
    case (IROp d bop l r res_\<tau>)
    with Cons.prems(1) obtain v1 v2 v where
      hl: "ssa l = Some v1" and hr: "ssa r = Some v2" and
      nb: "\<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2)" and
      opv: "op_val v1 bop v2 = Some v" and vt: "val_has_type \<Sigma> v res_\<tau>" and
      hd: "ssa d = Some v" by auto
    from IROp hl hr hd ag[OF hl] ag[OF hr] nb opv T2_val[OF assms(3) vt] ag[OF hd]
    show ?thesis by auto
  next
    case (IRDot d l r res_\<tau>)
    with Cons.prems(1) obtain xs ys v where
      hl: "ssa l = Some (VVec xs)" and hr: "ssa r = Some (VVec ys)" and
      opv: "op_val (VVec xs) Mul (VVec ys) = Some v" and vt: "val_has_type \<Sigma> v res_\<tau>" and
      hd: "ssa d = Some v" by auto
    from IRDot hl hr hd ag[OF hl] ag[OF hr] opv T2_val[OF assms(3) vt] ag[OF hd]
    show ?thesis by auto
  next
    case (IRVec d elems res_\<tau>)
    with Cons.prems(1) obtain as where
      ne: "elems \<noteq> []" and lk: "lookup_scalars ssa elems = Some as" and
      vt: "val_has_type \<Sigma> (VVec as) res_\<tau>" and hd: "ssa d = Some (VVec as)" by auto
    have lk': "lookup_scalars ssa' elems = Some as"
      by (rule lookup_scalars_mono[OF lk assms(4)])
    from IRVec ne lk' T2_val[OF assms(3) vt] hd ag[OF hd] show ?thesis by simp
  next
    case (IRExtract d v_ssa idx res_\<tau>)
    with Cons.prems(1) obtain vs where
      hv: "ssa v_ssa = Some (VVec vs)" and idx: "idx < length vs" and
      vt: "val_has_type \<Sigma> (VScalar (vs ! idx)) res_\<tau>" and hd: "ssa d = Some (VScalar (vs ! idx))" by auto
    from IRExtract hv hd ag[OF hv] idx T2_val[OF assms(3) vt] ag[OF hd]
    show ?thesis by auto
  qed (use pure in simp_all)
  from ih pure dist_d op_ok' show ?case by simp
qed

lemma defs_ok_step_ir_op:
  assumes wfl: "wf_law_env L"
    and defs: "defs_ok L ssa \<Sigma> defs_rev"
    and op_ok: "denote_ir_op L (ssa, slots, \<Sigma>) op = Some (ssa', slots', \<Sigma>')"
    and pure: "is_pure_vdist_op op"
    and d_fresh: "\<forall>x \<in> set (map (the \<circ> op_dst) defs_rev). x \<in> dom ssa"
    and wf_in: "wf_state (lift_ir_env ssa slots) \<Sigma>"
  shows "defs_ok L ssa' \<Sigma>' (op # defs_rev)"
proof -
  from denote_ir_op_preserves_wf[OF wfl wf_in op_ok]
  have wft': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'" and ag: "\<forall>x \<in> dom ssa. ssa' x = ssa x" by blast+
  from defs_ok_mono[OF defs wft' ext ag] have defs': "defs_ok L ssa' \<Sigma>' defs_rev" .
  have nmem: "the (op_dst op) \<notin> set (map (the \<circ> op_dst) defs_rev)"
    using op_ok pure d_fresh
    by (cases op) (auto simp: denote_ir_op_def DistIR.fresh_ssa_def split: if_splits)
  have op_step: "case op of
         IRConst d r \<Rightarrow> ssa' d = Some (VScalar (SReal (Some (of_rat r))))
       | IRDist d k \<Rightarrow> is_real_law (L k) \<and>
           (\<exists>t \<in> dom \<Sigma>'. \<Sigma>' t = Some (embed_real_law (L k)) \<and>
                        ssa' d = Some (VScalar (SRV (proj_inst t))) \<and>
                        (\<forall>d' k'. IRDist d' k' \<in> set defs_rev \<longrightarrow>
                                 ssa' d' \<noteq> Some (VScalar (SRV (proj_inst t)))))
       | IROp d bop l r res_\<tau> \<Rightarrow>
           (\<exists>v1 v2 v. ssa' l = Some v1 \<and> ssa' r = Some v2 \<and>
                      \<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2) \<and>
                      op_val v1 bop v2 = Some v \<and> val_has_type \<Sigma>' v res_\<tau> \<and>
                      ssa' d = Some v)
       | IRDot d l r res_\<tau> \<Rightarrow>
           (\<exists>xs ys v. ssa' l = Some (VVec xs) \<and> ssa' r = Some (VVec ys) \<and>
                      op_val (VVec xs) Mul (VVec ys) = Some v \<and> val_has_type \<Sigma>' v res_\<tau> \<and>
                      ssa' d = Some v)
       | IRVec d elems res_\<tau> \<Rightarrow>
           elems \<noteq> [] \<and>
           (\<exists>as. lookup_scalars ssa' elems = Some as \<and> val_has_type \<Sigma>' (VVec as) res_\<tau> \<and>
                 ssa' d = Some (VVec as))
       | IRExtract d v_ssa idx res_\<tau> \<Rightarrow>
           (\<exists>vs. ssa' v_ssa = Some (VVec vs) \<and> idx < length vs \<and>
                 val_has_type \<Sigma>' (VScalar (vs ! idx)) res_\<tau> \<and>
                 ssa' d = Some (VScalar (vs ! idx)))
       | _ \<Rightarrow> False"
  proof (cases op)
    case (IRConst d r)
    with op_ok show ?thesis by (auto simp: denote_ir_op_def split: if_splits)
  next
    case (IRDist d k)
    with op_ok have isk: "is_real_law (L k)"
      and out: "ssa' = ssa(d \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>))))"
               "\<Sigma>' = \<Sigma>(fresh_inst \<Sigma> \<mapsto> embed_real_law (L k))"
      by (auto simp: denote_ir_op_def Let_def split: if_splits)
    from wf_in have fin: "finite (dom \<Sigma>)" unfolding wf_state_def wf_table_def by simp
    from fresh_inst_notin_dom[OF fin] have fn: "fresh_inst \<Sigma> \<notin> dom \<Sigma>" .
    have uniq: "\<forall>d' k'. IRDist d' k' \<in> set defs_rev \<longrightarrow>
                       ssa' d' \<noteq> Some (VScalar (SRV (proj_inst (fresh_inst \<Sigma>))))"
    proof (intro allI impI)
      fix d' k' assume d_in: "IRDist d' k' \<in> set defs_rev"
      then have d'_mem: "d' \<in> set (map (the \<circ> op_dst) defs_rev)" by force
      from d_in defs have "\<exists>t \<in> dom \<Sigma>. ssa d' = Some (VScalar (SRV (proj_inst t)))"
      proof (induction defs_rev)
        case Nil
        then show ?case by simp
      next
        case (Cons q qs)
        then show ?case by (cases "q = IRDist d' k'") auto
      qed
      then obtain t where tdom: "t \<in> dom \<Sigma>" and hs: "ssa d' = Some (VScalar (SRV (proj_inst t)))"
        by blast
      from tdom fn have "t \<noteq> fresh_inst \<Sigma>" by auto
      with hs ag d_fresh d'_mem
      show "ssa' d' \<noteq> Some (VScalar (SRV (proj_inst (fresh_inst \<Sigma>))))" by auto
    qed
    from IRDist isk out uniq show ?thesis by auto
  next
    case (IROp d bop l r res_\<tau>)
    from denote_ir_op_op_inv[OF op_ok[unfolded IROp]] obtain v1 v2 v where
      fr: "DistIR.fresh_ssa ssa slots d" and
      hl: "ssa l = Some v1" and hr: "ssa r = Some v2" and
      nb: "\<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2)" and
      opv: "op_val v1 bop v2 = Some v" and vt: "val_has_type \<Sigma> v res_\<tau>" and
      out: "ssa' = ssa(d \<mapsto> v)" "\<Sigma>' = \<Sigma>" by blast
    from fr hl hr have "l \<noteq> d" "r \<noteq> d" by (auto simp: DistIR.fresh_ssa_def)
    with IROp hl hr nb opv vt out show ?thesis by auto
  next
    case (IRDot d l r res_\<tau>)
    from denote_ir_op_dot_inv[OF op_ok[unfolded IRDot]] obtain xs ys v where
      fr: "DistIR.fresh_ssa ssa slots d" and
      hl: "ssa l = Some (VVec xs)" and hr: "ssa r = Some (VVec ys)" and
      opv: "op_val (VVec xs) Mul (VVec ys) = Some v" and vt: "val_has_type \<Sigma> v res_\<tau>" and
      out: "ssa' = ssa(d \<mapsto> v)" "\<Sigma>' = \<Sigma>" by blast
    from fr hl hr have "l \<noteq> d" "r \<noteq> d" by (auto simp: DistIR.fresh_ssa_def)
    with IRDot hl hr opv vt out show ?thesis by auto
  next
    case (IRVec d elems res_\<tau>)
    from denote_ir_op_vec_inv[OF op_ok[unfolded IRVec]] obtain as where
      ne: "elems \<noteq> []" and lk: "lookup_scalars ssa elems = Some as" and
      vt: "val_has_type \<Sigma> (VVec as) res_\<tau>" and out: "ssa' = ssa(d \<mapsto> VVec as)" "\<Sigma>' = \<Sigma>" by blast
    have lk': "lookup_scalars ssa' elems = Some as"
      by (rule lookup_scalars_mono[OF lk ag])
    from IRVec ne lk' vt out show ?thesis by simp
  next
    case (IRExtract d v_ssa idx res_\<tau>)
    from denote_ir_op_extract_inv[OF op_ok[unfolded IRExtract]] obtain vs where
      fr: "DistIR.fresh_ssa ssa slots d" and hv: "ssa v_ssa = Some (VVec vs)" and
      idx: "idx < length vs" and vt: "val_has_type \<Sigma> (VScalar (vs ! idx)) res_\<tau>" and
      out: "ssa' = ssa(d \<mapsto> VScalar (vs ! idx))" "\<Sigma>' = \<Sigma>" by blast
    from fr hv have "v_ssa \<noteq> d" by (auto simp: DistIR.fresh_ssa_def)
    with IRExtract hv idx vt out show ?thesis by auto
  qed (use pure in simp_all)
  from defs' pure nmem op_step show ?thesis by simp
qed

definition op_uses_set :: "ir_op \<Rightarrow> ssa set" where
  "op_uses_set op =
     (case op of
        IRConst _ _ \<Rightarrow> {}
      | IRDist _ _ \<Rightarrow> {}
      | IROp _ _ l r _ \<Rightarrow> {l, r}
      | IRDot _ l r _ \<Rightarrow> {l, r}
      | IRVec _ elems _ \<Rightarrow> set elems
      | IRExtract _ v _ _ \<Rightarrow> {v}
      | _ \<Rightarrow> {})"

definition is_nonconst_pure :: "ir_op \<Rightarrow> bool" where
  "is_nonconst_pure op \<longleftrightarrow> is_pure_vdist_op op \<and> (\<forall>d r. op \<noteq> IRConst d r)"

lemma collect_slice_rev_props:
  assumes "defs_ok L ssa \<Sigma> defs_rev"
    and "collect_slice_rev defs_rev need acc = Some slice"
    and "\<forall>op \<in> set acc. is_nonconst_pure op \<and> the (op_dst op) \<notin> set (map (the \<circ> op_dst) defs_rev)"
    and "distinct (map (the \<circ> op_dst) acc)"
    and "\<forall>u \<in> cset. u \<notin> set (map (the \<circ> op_dst) defs_rev) \<and> u \<notin> set (map (the \<circ> op_dst) acc) \<and>
                       (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
    and "\<forall>ops_a op ops_b u. acc = ops_a @ op # ops_b \<longrightarrow> u \<in> op_uses_set op \<longrightarrow>
           u \<in> need \<or> u \<in> cset \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
  shows "\<exists>cset'.
           cset \<subseteq> cset' \<and>
           (\<forall>op \<in> set slice. is_nonconst_pure op) \<and>
           set acc \<subseteq> set slice \<and>
           set slice \<subseteq> set defs_rev \<union> set acc \<and>
           distinct (map (the \<circ> op_dst) slice) \<and>
           (\<forall>x \<in> need. x \<in> cset' \<or> x \<in> set (map (the \<circ> op_dst) slice)) \<and>
           (\<forall>u \<in> cset'. u \<notin> set (map (the \<circ> op_dst) slice) \<and>
                          (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))) \<and>
           (\<forall>ops_a op ops_b u. slice = ops_a @ op # ops_b \<longrightarrow> u \<in> op_uses_set op \<longrightarrow>
              u \<in> cset' \<or> u \<in> set (map (the \<circ> op_dst) ops_a))"
  using assms
proof (induction defs_rev arbitrary: need acc cset)
  case Nil
  from Nil.prems(2) have ne: "need = {}" and eq: "slice = acc" by (auto split: if_splits)
  with Nil.prems(3,4,5,6) show ?case by (intro exI[of _ cset]) auto
next
  case (Cons op rest)
  from Cons.prems(1) have d_rest: "defs_ok L ssa \<Sigma> rest"
    and p_op: "is_pure_vdist_op op"
    and nd_op: "the (op_dst op) \<notin> set (map (the \<circ> op_dst) rest)" by simp_all
  from p_op obtain d where dst_op: "op_dst op = Some d" by (cases op) auto
  have acc_rest: "\<forall>x \<in> set acc. is_nonconst_pure x \<and> the (op_dst x) \<notin> set (map (the \<circ> op_dst) rest)"
    using Cons.prems(3) by auto
  have d_nmem_acc: "d \<notin> set (map (the \<circ> op_dst) acc)"
    using Cons.prems(3) dst_op by force
  have d_nmem_consts: "d \<notin> cset"
    using Cons.prems(5) dst_op by force
  have consts_rest: "\<forall>u \<in> cset. u \<notin> set (map (the \<circ> op_dst) rest) \<and> u \<notin> set (map (the \<circ> op_dst) acc) \<and>
                                  (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
    using Cons.prems(5) by auto
  show ?case
  proof (cases "d \<in> need")
    case False
    with Cons.prems(2) dst_op have rec: "collect_slice_rev rest need acc = Some slice" by simp
    from Cons.IH[OF d_rest rec acc_rest Cons.prems(4) consts_rest Cons.prems(6)]
    obtain cset' where ih:
      "cset \<subseteq> cset'"
      "\<forall>op \<in> set slice. is_nonconst_pure op"
      "set acc \<subseteq> set slice"
      "set slice \<subseteq> set rest \<union> set acc"
      "distinct (map (the \<circ> op_dst) slice)"
      "\<forall>x \<in> need. x \<in> cset' \<or> x \<in> set (map (the \<circ> op_dst) slice)"
      "\<forall>u \<in> cset'. u \<notin> set (map (the \<circ> op_dst) slice) \<and>
                    (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
      "\<forall>ops_a op' ops_b u. slice = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
         u \<in> cset' \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
      by (elim exE conjE) assumption
    from ih show ?thesis by (intro exI[of _ cset']) (auto simp: o_def)
  next
    case True
    from Cons.prems(2) dst_op True show ?thesis
    proof (cases op)
      case (IRConst dc r)
      with True dst_op have d_eq: "dc = d" by simp
      from Cons.prems(2) dst_op True IRConst
      have rec: "collect_slice_rev rest (need - {d}) acc = Some slice" by simp
      let ?cset' = "insert d cset"
      from Cons.prems(1) IRConst d_eq have hd_s: "ssa d = Some (VScalar (SReal (Some (of_rat r))))"
        by simp
      have c_ok: "\<forall>u \<in> ?cset'. u \<notin> set (map (the \<circ> op_dst) rest) \<and> u \<notin> set (map (the \<circ> op_dst) acc) \<and>
                                  (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        using consts_rest nd_op dst_op d_nmem_acc hd_s by auto
      from Cons.prems(6) have acc_uses:
        "\<forall>ops_a op' ops_b u. acc = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
           u \<in> need - {d} \<or> u \<in> ?cset' \<or> u \<in> set (map (the \<circ> op_dst) ops_a)" by blast
      from Cons.IH[OF d_rest rec acc_rest Cons.prems(4) c_ok acc_uses] obtain cset'' where ih:
        "?cset' \<subseteq> cset''"
        "\<forall>op \<in> set slice. is_nonconst_pure op"
        "set acc \<subseteq> set slice"
        "set slice \<subseteq> set rest \<union> set acc"
        "distinct (map (the \<circ> op_dst) slice)"
        "\<forall>x \<in> need - {d}. x \<in> cset'' \<or> x \<in> set (map (the \<circ> op_dst) slice)"
        "\<forall>u \<in> cset''. u \<notin> set (map (the \<circ> op_dst) slice) \<and>
                         (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        "\<forall>ops_a op' ops_b u. slice = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
           u \<in> cset'' \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
        by (elim exE conjE) assumption
      from ih show ?thesis by (intro exI[of _ cset'']) (auto simp: o_def)
    next
      case (IRDist dk k)
      with True dst_op have d_eq: "dk = d" by simp
      from Cons.prems(2) dst_op True IRDist
      have rec: "collect_slice_rev rest (need - {d}) (op # acc) = Some slice" by simp
      have acc_ok: "\<forall>x \<in> set (op # acc). is_nonconst_pure x \<and>
                                          the (op_dst x) \<notin> set (map (the \<circ> op_dst) rest)"
        using acc_rest IRDist dst_op nd_op by (auto simp: is_nonconst_pure_def)
      have dist_ok: "distinct (map (the \<circ> op_dst) (op # acc))"
        using Cons.prems(4) dst_op d_nmem_acc by (simp add: o_def)
      have c_ok: "\<forall>u \<in> cset. u \<notin> set (map (the \<circ> op_dst) rest) \<and>
                                 u \<notin> set (map (the \<circ> op_dst) (op # acc)) \<and>
                                 (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        using consts_rest d_nmem_consts dst_op by auto
      have acc_uses: "\<forall>ops_a op' ops_b u. op # acc = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
                        u \<in> need - {d} \<or> u \<in> cset \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
      proof (intro allI impI)
        fix ops_a op' ops_b u assume h: "op # acc = ops_a @ op' # ops_b" "u \<in> op_uses_set op'"
        show "u \<in> need - {d} \<or> u \<in> cset \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
        proof (cases ops_a)
          case Nil
          with h IRDist show ?thesis by (auto simp: op_uses_set_def)
        next
          case (Cons y ops_a')
          with h have acc_eq: "acc = ops_a' @ op' # ops_b" and y_eq: "y = op" by simp_all
          from Cons.prems(6)[rule_format, OF acc_eq h(2)] Cons y_eq dst_op
          show ?thesis by (cases "u = d") auto
        qed
      qed
      from Cons.IH[OF d_rest rec acc_ok dist_ok c_ok acc_uses] obtain cset'' where ih:
        "cset \<subseteq> cset''"
        "\<forall>op \<in> set slice. is_nonconst_pure op"
        "set (op # acc) \<subseteq> set slice"
        "set slice \<subseteq> set rest \<union> set (op # acc)"
        "distinct (map (the \<circ> op_dst) slice)"
        "\<forall>x \<in> need - {d}. x \<in> cset'' \<or> x \<in> set (map (the \<circ> op_dst) slice)"
        "\<forall>u \<in> cset''. u \<notin> set (map (the \<circ> op_dst) slice) \<and>
                         (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        "\<forall>ops_a op' ops_b u. slice = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
           u \<in> cset'' \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
        by (elim exE conjE) assumption
      from ih(3) dst_op have "d \<in> set (map (the \<circ> op_dst) slice)" by force
      with ih show ?thesis by (intro exI[of _ cset'']) (auto simp: o_def)
    next
      case (IROp dop bop l r res_\<tau>)
      with True dst_op have d_eq: "dop = d" by simp
      from Cons.prems(2) dst_op True IROp
      have rec: "collect_slice_rev rest ((need - {d}) \<union> {l, r}) (op # acc) = Some slice" by simp
      have acc_ok: "\<forall>x \<in> set (op # acc). is_nonconst_pure x \<and>
                                          the (op_dst x) \<notin> set (map (the \<circ> op_dst) rest)"
        using acc_rest IROp dst_op nd_op by (auto simp: is_nonconst_pure_def)
      have dist_ok: "distinct (map (the \<circ> op_dst) (op # acc))"
        using Cons.prems(4) dst_op d_nmem_acc by (simp add: o_def)
      have c_ok: "\<forall>u \<in> cset. u \<notin> set (map (the \<circ> op_dst) rest) \<and>
                                 u \<notin> set (map (the \<circ> op_dst) (op # acc)) \<and>
                                 (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        using consts_rest d_nmem_consts dst_op by auto
      have acc_uses: "\<forall>ops_a op' ops_b u. op # acc = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
                        u \<in> (need - {d}) \<union> {l, r} \<or> u \<in> cset \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
      proof (intro allI impI)
        fix ops_a op' ops_b u assume h: "op # acc = ops_a @ op' # ops_b" "u \<in> op_uses_set op'"
        show "u \<in> (need - {d}) \<union> {l, r} \<or> u \<in> cset \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
        proof (cases ops_a)
          case Nil
          with h IROp show ?thesis by (auto simp: op_uses_set_def)
        next
          case (Cons y ops_a')
          with h have acc_eq: "acc = ops_a' @ op' # ops_b" and y_eq: "y = op" by simp_all
          from Cons.prems(6)[rule_format, OF acc_eq h(2)] Cons y_eq dst_op
          show ?thesis by (cases "u = d") auto
        qed
      qed
      from Cons.IH[OF d_rest rec acc_ok dist_ok c_ok acc_uses] obtain cset'' where ih:
        "cset \<subseteq> cset''"
        "\<forall>op \<in> set slice. is_nonconst_pure op"
        "set (op # acc) \<subseteq> set slice"
        "set slice \<subseteq> set rest \<union> set (op # acc)"
        "distinct (map (the \<circ> op_dst) slice)"
        "\<forall>x \<in> (need - {d}) \<union> {l, r}. x \<in> cset'' \<or> x \<in> set (map (the \<circ> op_dst) slice)"
        "\<forall>u \<in> cset''. u \<notin> set (map (the \<circ> op_dst) slice) \<and>
                         (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        "\<forall>ops_a op' ops_b u. slice = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
           u \<in> cset'' \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
        by (elim exE conjE) assumption
      from ih(3) dst_op have "d \<in> set (map (the \<circ> op_dst) slice)" by force
      with ih show ?thesis by (intro exI[of _ cset'']) (auto simp: o_def)
    next
      case (IRDot ddot l r res_\<tau>)
      with True dst_op have d_eq: "ddot = d" by simp
      from Cons.prems(2) dst_op True IRDot
      have rec: "collect_slice_rev rest ((need - {d}) \<union> {l, r}) (op # acc) = Some slice" by simp
      have acc_ok: "\<forall>x \<in> set (op # acc). is_nonconst_pure x \<and>
                                          the (op_dst x) \<notin> set (map (the \<circ> op_dst) rest)"
        using acc_rest IRDot dst_op nd_op by (auto simp: is_nonconst_pure_def)
      have dist_ok: "distinct (map (the \<circ> op_dst) (op # acc))"
        using Cons.prems(4) dst_op d_nmem_acc by (simp add: o_def)
      have c_ok: "\<forall>u \<in> cset. u \<notin> set (map (the \<circ> op_dst) rest) \<and>
                                 u \<notin> set (map (the \<circ> op_dst) (op # acc)) \<and>
                                 (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        using consts_rest d_nmem_consts dst_op by auto
      have acc_uses: "\<forall>ops_a op' ops_b u. op # acc = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
                        u \<in> (need - {d}) \<union> {l, r} \<or> u \<in> cset \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
      proof (intro allI impI)
        fix ops_a op' ops_b u assume h: "op # acc = ops_a @ op' # ops_b" "u \<in> op_uses_set op'"
        show "u \<in> (need - {d}) \<union> {l, r} \<or> u \<in> cset \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
        proof (cases ops_a)
          case Nil
          with h IRDot show ?thesis by (auto simp: op_uses_set_def)
        next
          case (Cons y ops_a')
          with h have acc_eq: "acc = ops_a' @ op' # ops_b" and y_eq: "y = op" by simp_all
          from Cons.prems(6)[rule_format, OF acc_eq h(2)] Cons y_eq dst_op
          show ?thesis by (cases "u = d") auto
        qed
      qed
      from Cons.IH[OF d_rest rec acc_ok dist_ok c_ok acc_uses] obtain cset'' where ih:
        "cset \<subseteq> cset''"
        "\<forall>op \<in> set slice. is_nonconst_pure op"
        "set (op # acc) \<subseteq> set slice"
        "set slice \<subseteq> set rest \<union> set (op # acc)"
        "distinct (map (the \<circ> op_dst) slice)"
        "\<forall>x \<in> (need - {d}) \<union> {l, r}. x \<in> cset'' \<or> x \<in> set (map (the \<circ> op_dst) slice)"
        "\<forall>u \<in> cset''. u \<notin> set (map (the \<circ> op_dst) slice) \<and>
                         (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        "\<forall>ops_a op' ops_b u. slice = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
           u \<in> cset'' \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
        by (elim exE conjE) assumption
      from ih(3) dst_op have "d \<in> set (map (the \<circ> op_dst) slice)" by force
      with ih show ?thesis by (intro exI[of _ cset'']) (auto simp: o_def)
    next
      case (IRVec dvec elems res_\<tau>)
      with True dst_op have d_eq: "dvec = d" by simp
      from Cons.prems(2) dst_op True IRVec
      have rec: "collect_slice_rev rest ((need - {d}) \<union> set elems) (op # acc) = Some slice" by simp
      have acc_ok: "\<forall>x \<in> set (op # acc). is_nonconst_pure x \<and>
                                          the (op_dst x) \<notin> set (map (the \<circ> op_dst) rest)"
        using acc_rest IRVec dst_op nd_op by (auto simp: is_nonconst_pure_def)
      have dist_ok: "distinct (map (the \<circ> op_dst) (op # acc))"
        using Cons.prems(4) dst_op d_nmem_acc by (simp add: o_def)
      have c_ok: "\<forall>u \<in> cset. u \<notin> set (map (the \<circ> op_dst) rest) \<and>
                                 u \<notin> set (map (the \<circ> op_dst) (op # acc)) \<and>
                                 (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        using consts_rest d_nmem_consts dst_op by auto
      have acc_uses: "\<forall>ops_a op' ops_b u. op # acc = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
                        u \<in> (need - {d}) \<union> set elems \<or> u \<in> cset \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
      proof (intro allI impI)
        fix ops_a op' ops_b u assume h: "op # acc = ops_a @ op' # ops_b" "u \<in> op_uses_set op'"
        show "u \<in> (need - {d}) \<union> set elems \<or> u \<in> cset \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
        proof (cases ops_a)
          case Nil
          with h IRVec show ?thesis by (auto simp: op_uses_set_def)
        next
          case (Cons y ops_a')
          with h have acc_eq: "acc = ops_a' @ op' # ops_b" and y_eq: "y = op" by simp_all
          from Cons.prems(6)[rule_format, OF acc_eq h(2)] Cons y_eq dst_op
          show ?thesis by (cases "u = d") auto
        qed
      qed
      from Cons.IH[OF d_rest rec acc_ok dist_ok c_ok acc_uses] obtain cset'' where ih:
        "cset \<subseteq> cset''"
        "\<forall>op \<in> set slice. is_nonconst_pure op"
        "set (op # acc) \<subseteq> set slice"
        "set slice \<subseteq> set rest \<union> set (op # acc)"
        "distinct (map (the \<circ> op_dst) slice)"
        "\<forall>x \<in> (need - {d}) \<union> set elems. x \<in> cset'' \<or> x \<in> set (map (the \<circ> op_dst) slice)"
        "\<forall>u \<in> cset''. u \<notin> set (map (the \<circ> op_dst) slice) \<and>
                         (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        "\<forall>ops_a op' ops_b u. slice = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
           u \<in> cset'' \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
        by (elim exE conjE) assumption
      from ih(3) dst_op have "d \<in> set (map (the \<circ> op_dst) slice)" by force
      with ih show ?thesis by (intro exI[of _ cset'']) (auto simp: o_def)
    next
      case (IRExtract dex v_ssa idx res_\<tau>)
      with True dst_op have d_eq: "dex = d" by simp
      from Cons.prems(2) dst_op True IRExtract
      have rec: "collect_slice_rev rest ((need - {d}) \<union> {v_ssa}) (op # acc) = Some slice" by simp
      have acc_ok: "\<forall>x \<in> set (op # acc). is_nonconst_pure x \<and>
                                          the (op_dst x) \<notin> set (map (the \<circ> op_dst) rest)"
        using acc_rest IRExtract dst_op nd_op by (auto simp: is_nonconst_pure_def)
      have dist_ok: "distinct (map (the \<circ> op_dst) (op # acc))"
        using Cons.prems(4) dst_op d_nmem_acc by (simp add: o_def)
      have c_ok: "\<forall>u \<in> cset. u \<notin> set (map (the \<circ> op_dst) rest) \<and>
                                 u \<notin> set (map (the \<circ> op_dst) (op # acc)) \<and>
                                 (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        using consts_rest d_nmem_consts dst_op by auto
      have acc_uses: "\<forall>ops_a op' ops_b u. op # acc = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
                        u \<in> (need - {d}) \<union> {v_ssa} \<or> u \<in> cset \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
      proof (intro allI impI)
        fix ops_a op' ops_b u assume h: "op # acc = ops_a @ op' # ops_b" "u \<in> op_uses_set op'"
        show "u \<in> (need - {d}) \<union> {v_ssa} \<or> u \<in> cset \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
        proof (cases ops_a)
          case Nil
          with h IRExtract show ?thesis by (auto simp: op_uses_set_def)
        next
          case (Cons y ops_a')
          with h have acc_eq: "acc = ops_a' @ op' # ops_b" and y_eq: "y = op" by simp_all
          from Cons.prems(6)[rule_format, OF acc_eq h(2)] Cons y_eq dst_op
          show ?thesis by (cases "u = d") auto
        qed
      qed
      from Cons.IH[OF d_rest rec acc_ok dist_ok c_ok acc_uses] obtain cset'' where ih:
        "cset \<subseteq> cset''"
        "\<forall>op \<in> set slice. is_nonconst_pure op"
        "set (op # acc) \<subseteq> set slice"
        "set slice \<subseteq> set rest \<union> set (op # acc)"
        "distinct (map (the \<circ> op_dst) slice)"
        "\<forall>x \<in> (need - {d}) \<union> {v_ssa}. x \<in> cset'' \<or> x \<in> set (map (the \<circ> op_dst) slice)"
        "\<forall>u \<in> cset''. u \<notin> set (map (the \<circ> op_dst) slice) \<and>
                         (\<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r)))))"
        "\<forall>ops_a op' ops_b u. slice = ops_a @ op' # ops_b \<longrightarrow> u \<in> op_uses_set op' \<longrightarrow>
           u \<in> cset'' \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
        by (elim exE conjE) assumption
      from ih(3) dst_op have "d \<in> set (map (the \<circ> op_dst) slice)" by force
      with ih show ?thesis by (intro exI[of _ cset'']) (auto simp: o_def)
    qed (use p_op in simp_all)
  qed
qed

definition slice_dist_set :: "ssa_env \<Rightarrow> ir_op list \<Rightarrow> nat set" where
  "slice_dist_set ssa ops =
     {t. \<exists>d k. IRDist d k \<in> set ops \<and> ssa d = Some (VScalar (SRV (proj_inst t)))}"

lemma finite_slice_dist_set[simp]:
  "finite (slice_dist_set ssa ops)"
proof -
  let ?f = "\<lambda>op. case op of IRDist d _ \<Rightarrow>
                   (case ssa d of Some (VScalar (SRV X)) \<Rightarrow> {t. proj_inst t = X} | _ \<Rightarrow> {})
                 | _ \<Rightarrow> {}"
  have fin_f: "finite (?f op)" for op
  proof (cases op)
    case (IRDist d k)
    then show ?thesis
    proof (cases "ssa d")
      case (Some v)
      then show ?thesis using IRDist
      proof (cases v)
        case (VScalar a)
        then show ?thesis using IRDist Some
        proof (cases a)
          case (SRV X)
          have sub: "{t. proj_inst t = X} \<subseteq> (if \<exists>t. proj_inst t = X then {THE t. proj_inst t = X} else {})"
            by auto
          show ?thesis using IRDist Some VScalar SRV by (auto intro: finite_subset[OF sub])
        qed simp_all
      qed simp_all
    qed simp
  qed simp_all
  have sub: "slice_dist_set ssa ops \<subseteq> (\<Union>op \<in> set ops. ?f op)"
    by (auto simp: slice_dist_set_def)
  from finite_subset[OF sub] fin_f show ?thesis by blast
qed

lemma defs_ok_mem_facts:
  assumes "defs_ok L ssa \<Sigma> defs_rev" "op \<in> set defs_rev"
  shows "case op of
           IRConst d r \<Rightarrow> ssa d = Some (VScalar (SReal (Some (of_rat r))))
         | IRDist d k \<Rightarrow>
             is_real_law (L k) \<and>
             (\<exists>t \<in> dom \<Sigma>. \<Sigma> t = Some (embed_real_law (L k)) \<and>
                         ssa d = Some (VScalar (SRV (proj_inst t))))
         | IROp d bop l r res_\<tau> \<Rightarrow>
             (\<exists>v1 v2 v. ssa l = Some v1 \<and> ssa r = Some v2 \<and>
                        \<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2) \<and>
                        op_val v1 bop v2 = Some v \<and> val_has_type \<Sigma> v res_\<tau> \<and>
                        ssa d = Some v)
         | IRDot d l r res_\<tau> \<Rightarrow>
             (\<exists>xs ys v. ssa l = Some (VVec xs) \<and> ssa r = Some (VVec ys) \<and>
                        op_val (VVec xs) Mul (VVec ys) = Some v \<and> val_has_type \<Sigma> v res_\<tau> \<and>
                        ssa d = Some v)
         | IRVec d elems res_\<tau> \<Rightarrow>
             elems \<noteq> [] \<and>
             (\<exists>as. lookup_scalars ssa elems = Some as \<and> val_has_type \<Sigma> (VVec as) res_\<tau> \<and>
                   ssa d = Some (VVec as))
         | IRExtract d v_ssa idx res_\<tau> \<Rightarrow>
             (\<exists>vs. ssa v_ssa = Some (VVec vs) \<and> idx < length vs \<and>
                   val_has_type \<Sigma> (VScalar (vs ! idx)) res_\<tau> \<and>
                   ssa d = Some (VScalar (vs ! idx)))
         | _ \<Rightarrow> False"
  using assms
proof (induction defs_rev)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  show ?case
  proof (cases "op = q")
    case True
    with Cons.prems(1) show ?thesis by (cases q) auto
  next
    case False
    with Cons.prems Cons.IH show ?thesis by simp
  qed
qed

lemma defs_ok_dist_inj:
  assumes "defs_ok L ssa \<Sigma> defs_rev"
    and "IRDist d1 k1 \<in> set defs_rev" "IRDist d2 k2 \<in> set defs_rev"
    and "d1 \<noteq> d2"
    and "ssa d1 = Some (VScalar (SRV (proj_inst t1)))"
    and "ssa d2 = Some (VScalar (SRV (proj_inst t2)))"
  shows "t1 \<noteq> t2"
  using assms
proof (induction defs_rev)
  case Nil
  then show ?case by simp
next
  case (Cons op rest)
  from Cons.prems(1) have d_rest: "defs_ok L ssa \<Sigma> rest" by simp
  show ?case
  proof (cases "op = IRDist d1 k1")
    case True
    with Cons.prems(3,4) have m2: "IRDist d2 k2 \<in> set rest" by auto
    from True Cons.prems(1,5) have "\<forall>d' k'. IRDist d' k' \<in> set rest \<longrightarrow> ssa d' \<noteq> Some (VScalar (SRV (proj_inst t1)))"
      by auto
    with m2 Cons.prems(6) show ?thesis by fastforce
  next
    case False
    note f1 = False
    show ?thesis
    proof (cases "op = IRDist d2 k2")
      case True
      with Cons.prems(2,4) f1 have m1: "IRDist d1 k1 \<in> set rest" by auto
      from True Cons.prems(1,6) have "\<forall>d' k'. IRDist d' k' \<in> set rest \<longrightarrow> ssa d' \<noteq> Some (VScalar (SRV (proj_inst t2)))"
        by auto
      with m1 Cons.prems(5) show ?thesis by fastforce
    next
      case False
      with f1 Cons.prems(2,3) have m1: "IRDist d1 k1 \<in> set rest" and m2: "IRDist d2 k2 \<in> set rest"
        by auto
      from Cons.IH[OF d_rest m1 m2 Cons.prems(4,5,6)] show ?thesis .
    qed
  qed
qed

lemma slice_prefix_reads_only:
  assumes "defs_ok L ssa \<Sigma> defs_rev"
    and "set slice \<subseteq> set defs_rev"
    and "\<forall>u \<in> consts'. \<exists>r. ssa u = Some (VScalar (SReal (Some (of_rat r))))"
    and "\<forall>ops_a op ops_b u. slice = ops_a @ op # ops_b \<longrightarrow> u \<in> op_uses_set op \<longrightarrow>
           u \<in> consts' \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
    and "slice = ops_a @ ops_b"
  shows "\<forall>op \<in> set ops_a. reads_only_val (slice_dist_set ssa ops_a) (the (ssa (the (op_dst op))))"
  using assms(5)
proof (induction ops_a arbitrary: ops_b rule: rev_induct)
  case Nil
  then show ?case by simp
next
  case (snoc op ops_a')
  from snoc.prems have eq_sl: "slice = ops_a' @ op # ops_b" by simp
  from snoc.IH[OF eq_sl]
  have ih: "\<forall>q \<in> set ops_a'. reads_only_val (slice_dist_set ssa ops_a') (the (ssa (the (op_dst q))))" .
  have sub_dist: "slice_dist_set ssa ops_a' \<subseteq> slice_dist_set ssa (ops_a' @ [op])"
    by (auto simp: slice_dist_set_def)
  have ro_prev: "reads_only_val (slice_dist_set ssa (ops_a' @ [op])) (the (ssa (the (op_dst q))))"
    if q_in: "q \<in> set ops_a'" for q
  proof -
    from ih q_in have "reads_only_val (slice_dist_set ssa ops_a') (the (ssa (the (op_dst q))))" by blast
    then show ?thesis using sub_dist F1_enlarge_scalar
      by (cases "the (ssa (the (op_dst q)))") (auto simp: list_all_iff)
  qed
  have ro_u: "reads_only_val (slice_dist_set ssa (ops_a' @ [op])) (the (ssa u))"
    if hu: "u \<in> op_uses_set op" for u
  proof -
    from assms(4)[rule_format, OF eq_sl hu] show ?thesis
    proof
      assume "u \<in> consts'"
      with assms(3) obtain r where "ssa u = Some (VScalar (SReal (Some (of_rat r))))" by blast
      then show ?thesis by simp
    next
      assume "u \<in> set (map (the \<circ> op_dst) ops_a')"
      then obtain q where "q \<in> set ops_a'" "u = the (op_dst q)" by auto
      with ro_prev show ?thesis by blast
    qed
  qed
  from eq_sl assms(2) have op_in: "op \<in> set defs_rev" by auto
  have ro_op: "reads_only_val (slice_dist_set ssa (ops_a' @ [op])) (the (ssa (the (op_dst op))))"
  proof (cases op)
    case (IRConst d r)
    with defs_ok_mem_facts[OF assms(1) op_in, unfolded IRConst, unfolded ir_op.case]
    show ?thesis by simp
  next
    case (IRDist d k)
    with defs_ok_mem_facts[OF assms(1) op_in, unfolded IRDist, unfolded ir_op.case] obtain t where
      hs: "ssa d = Some (VScalar (SRV (proj_inst t)))" by blast
    with IRDist have t_in: "t \<in> slice_dist_set ssa (ops_a' @ [op])"
      by (auto simp: slice_dist_set_def)
    have ro_t: "reads_only_rv {t} (proj_inst t)"
      by (auto simp: reads_only_rv_def proj_inst_def dest: fun_cong[where x=t])
    from F1_enlarge_rv[OF ro_t] t_in IRDist hs show ?thesis by simp
  next
    case (IROp d bop l r res_\<tau>)
    with defs_ok_mem_facts[OF assms(1) op_in, unfolded IROp, unfolded ir_op.case] obtain v1 v2 v where
      hl: "ssa l = Some v1" and hr: "ssa r = Some v2" and
      opv: "op_val v1 bop v2 = Some v" and hd: "ssa d = Some v" by blast
    from ro_u[of l] ro_u[of r] IROp hl hr
    have "reads_only_val (slice_dist_set ssa (ops_a' @ [op])) v1"
      and "reads_only_val (slice_dist_set ssa (ops_a' @ [op])) v2"
      by (simp_all add: op_uses_set_def)
    from op_val_reads_only[OF this opv] IROp hd show ?thesis by simp
  next
    case (IRDot d l r res_\<tau>)
    with defs_ok_mem_facts[OF assms(1) op_in, unfolded IRDot, unfolded ir_op.case] obtain xs ys v where
      hl: "ssa l = Some (VVec xs)" and hr: "ssa r = Some (VVec ys)" and
      opv: "op_val (VVec xs) Mul (VVec ys) = Some v" and hd: "ssa d = Some v" by blast
    from ro_u[of l] ro_u[of r] IRDot hl hr
    have "reads_only_val (slice_dist_set ssa (ops_a' @ [op])) (VVec xs)"
      and "reads_only_val (slice_dist_set ssa (ops_a' @ [op])) (VVec ys)"
      by (simp_all add: op_uses_set_def)
    from op_val_reads_only[OF this opv] IRDot hd show ?thesis by simp
  next
    case (IRVec d elems res_\<tau>)
    with defs_ok_mem_facts[OF assms(1) op_in, unfolded IRVec, unfolded ir_op.case] obtain as where
      lk: "lookup_scalars ssa elems = Some as" and hd: "ssa d = Some (VVec as)" by blast
    have ro_elems: "reads_only_val (slice_dist_set ssa (ops_a' @ [op])) (VVec as)"
      if "\<forall>u \<in> set elems. reads_only_val (slice_dist_set ssa (ops_a' @ [op])) (the (ssa u))"
      using lk that
    proof (induction elems arbitrary: as)
      case Nil
      then show ?case by simp
    next
      case (Cons e es)
      from Cons.prems(1) obtain w where hw: "ssa e = Some w" by (cases "ssa e") auto
      from Cons.prems(1) hw obtain a where he: "ssa e = Some (VScalar a)" by (cases w) auto
      from Cons.prems(1) he obtain as' where
        rest: "lookup_scalars ssa es = Some as'" and aeq: "as = a # as'"
        by (cases "lookup_scalars ssa es") auto
      from Cons.prems(2) he have ro_a: "reads_only_scalar (slice_dist_set ssa (ops_a' @ [op])) a" by auto
      from Cons.IH[OF rest] Cons.prems(2) aeq ro_a show ?case by auto
    qed
    from ro_elems ro_u IRVec hd show ?thesis by (simp add: op_uses_set_def)
  next
    case (IRExtract d v_ssa idx res_\<tau>)
    with defs_ok_mem_facts[OF assms(1) op_in, unfolded IRExtract, unfolded ir_op.case] obtain vs where
      hv: "ssa v_ssa = Some (VVec vs)" and idx: "idx < length vs" and
      hd: "ssa d = Some (VScalar (vs ! idx))" by blast
    from ro_u[of v_ssa] IRExtract hv idx
    have "reads_only_scalar (slice_dist_set ssa (ops_a' @ [op])) (vs ! idx)"
      by (auto simp: op_uses_set_def)
    with IRExtract hd show ?thesis by simp
  qed (insert defs_ok_mem_facts[OF assms(1) op_in], simp_all)
  from ro_prev ro_op show ?case by auto
qed

lemma lookup_scalars_replay_map:
  assumes "lookup_scalars ssa elems = Some as"
    and "\<forall>e \<in> set elems. ssa_cur (cmap e) = Some (replay_val \<pi> (the (ssa e)))"
  shows "lookup_scalars ssa_cur (map cmap elems) = Some (map (replay_scalar \<pi>) as)"
  using assms
proof (induction elems arbitrary: as)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  from Cons.prems(1) obtain a as' where
    he: "ssa e = Some (VScalar a)" and
    rest: "lookup_scalars ssa es = Some as'" and
    aeq: "as = a # as'"
    by (auto split: option.splits val.splits)
  from Cons.prems(2) he have he': "ssa_cur (cmap e) = Some (VScalar (replay_scalar \<pi> a))"
    by force
  have rec: "lookup_scalars ssa_cur (map cmap es) = Some (map (replay_scalar \<pi>) as')"
    using Cons.IH[OF rest] Cons.prems(2) by simp
  from he' rec aeq show ?case by simp
qed

lemma clone_slice_sound:
  assumes wfl: "wf_law_env L"
    and slice_sub: "set slice \<subseteq> set defs_orig"
    and defs_orig: "defs_ok L ssa2 \<Sigma>2 defs_orig"
    and slice_pure: "\<forall>op \<in> set slice. is_nonconst_pure op"
    and slice_dist: "distinct (map (the \<circ> op_dst) slice)"
    and slice_consts: "\<forall>u \<in> consts'. u \<notin> set (map (the \<circ> op_dst) slice) \<and>
                                      (\<exists>r. ssa2 u = Some (VScalar (SReal (Some (of_rat r)))))"
    and slice_uses: "\<forall>ops_a op ops_b u. slice = ops_a @ op # ops_b \<longrightarrow> u \<in> op_uses_set op \<longrightarrow>
                       u \<in> consts' \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
    and split_eq: "slice = ops_a @ ops_b"
    and wf_cur: "wf_state (lift_ir_env ssa_cur slots2) \<Sigma>_cur"
    and ext2: "\<Sigma>2 \<sqsubseteq> \<Sigma>_cur"
    and defs_cur: "defs_ok L ssa_cur \<Sigma>_cur defs_rev"
    and ssa_cur_ext: "\<forall>x \<in> dom ssa2. ssa_cur x = ssa2 x"
    and defs_in_dom: "\<forall>x \<in> set (map (the \<circ> op_dst) defs_rev). x \<in> dom ssa_cur"
    and fresh_cur: "\<forall>k \<ge> nid. mk_fresh_ssa pfx k \<notin> dom ssa_cur \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
    and cmap_done: "\<forall>d \<in> set (map (the \<circ> op_dst) ops_a). ssa_cur (cmap d) = Some (replay_val \<pi> (the (ssa2 d)))"
    and cmap_rest: "\<forall>x. x \<notin> set (map (the \<circ> op_dst) ops_a) \<longrightarrow> cmap x = x"
    and pi_inj: "inj_on \<pi> (slice_dist_set ssa2 ops_a)"
    and pi_rng: "\<pi> ` (slice_dist_set ssa2 ops_a) \<subseteq> dom \<Sigma>_cur - dom \<Sigma>2"
    and pi_law: "\<forall>t \<in> slice_dist_set ssa2 ops_a. \<Sigma>_cur (\<pi> t) = \<Sigma>2 t"
    and cl: "clone_slice pfx ops_b cmap nid out_rev defs_rev = (cmap', nid', out_rev', defs_rev')"
  shows "\<exists>new_ops ssa_end \<Sigma>_end \<pi>'.
           out_rev' = rev new_ops @ out_rev \<and>
           nid \<le> nid' \<and>
           denote_ir_ops L (ssa_cur, slots2, \<Sigma>_cur) new_ops = Some (ssa_end, slots2, \<Sigma>_end) \<and>
           wf_state (lift_ir_env ssa_end slots2) \<Sigma>_end \<and>
           \<Sigma>_cur \<sqsubseteq> \<Sigma>_end \<and>
           defs_ok L ssa_end \<Sigma>_end defs_rev' \<and>
           (\<forall>x \<in> dom ssa_cur. ssa_end x = ssa_cur x) \<and>
           (\<forall>x \<in> dom ssa_end. x \<in> dom ssa_cur \<or> (\<exists>k. nid \<le> k \<and> k < nid' \<and> x = mk_fresh_ssa pfx k)) \<and>
           (\<forall>x \<in> set (map (the \<circ> op_dst) defs_rev'). x \<in> dom ssa_end) \<and>
           (\<forall>k \<ge> nid'. mk_fresh_ssa pfx k \<notin> dom ssa_end \<and> mk_fresh_ssa pfx k \<notin> dom slots2) \<and>
           inj_on \<pi>' (slice_dist_set ssa2 slice) \<and>
           \<pi>' ` (slice_dist_set ssa2 slice) \<subseteq> dom \<Sigma>_end - dom \<Sigma>2 \<and>
           (\<forall>t \<in> slice_dist_set ssa2 slice. \<Sigma>_end (\<pi>' t) = \<Sigma>2 t) \<and>
           (\<forall>d \<in> set (map (the \<circ> op_dst) slice). ssa_end (cmap' d) = Some (replay_val \<pi>' (the (ssa2 d))))"
  using split_eq wf_cur ext2 defs_cur ssa_cur_ext defs_in_dom fresh_cur
        cmap_done cmap_rest pi_inj pi_rng pi_law cl
proof (induction ops_b arbitrary: ops_a cmap nid out_rev defs_rev ssa_cur \<Sigma>_cur \<pi>)
  case Nil
  from Nil.prems(1) have ops_a_eq: "ops_a = slice" by simp
  from Nil.prems(13) have c_eq: "cmap' = cmap" and n_eq: "nid' = nid"
    and o_eq: "out_rev' = out_rev" and d_eq: "defs_rev' = defs_rev" by auto
  have ext_refl: "\<Sigma>_cur \<sqsubseteq> \<Sigma>_cur" by (simp add: table_ext_def)
  from Nil.prems(2,4,6,7,8,10,11,12) ops_a_eq c_eq n_eq o_eq d_eq ext_refl
  show ?case
    by (intro exI[of _ "[]"] exI[of _ ssa_cur] exI[of _ \<Sigma>_cur] exI[of _ \<pi>]) simp
next
  case (Cons op ops_b')
  let ?d' = "mk_fresh_ssa pfx nid"
  let ?op' = "rename_pure_op cmap ?d' op"
  from Cons.prems(1) have eq_sl: "slice = ops_a @ op # ops_b'" by simp
  from eq_sl slice_pure have np_op: "is_nonconst_pure op" by auto
  then have pure_op: "is_pure_vdist_op op" and nconst_op: "\<forall>d r. op \<noteq> IRConst d r"
    by (simp_all add: is_nonconst_pure_def)
  from pure_op obtain d where dst_op: "op_dst op = Some d" by (cases op) auto
  from eq_sl slice_dist dst_op have d_nmem_a: "d \<notin> set (map (the \<circ> op_dst) ops_a)"
    and d_nmem_b: "d \<notin> set (map (the \<circ> op_dst) ops_b')" by auto
  from Cons.prems(13) dst_op
  have cl_rest: "clone_slice pfx ops_b' (cmap(d := ?d')) (Suc nid) (?op' # out_rev) (?op' # defs_rev) =
                 (cmap', nid', out_rev', defs_rev')"
    by (simp add: Let_def)
  from Cons.prems(7)[rule_format, OF le_refl]
  have fr_cur: "DistIR.fresh_ssa ssa_cur slots2 ?d'"
    by (simp add: DistIR.fresh_ssa_def)
  from eq_sl slice_sub have op_orig: "op \<in> set defs_orig" by auto
  from defs_ok_mem_facts[OF defs_orig op_orig] have mem_op: "case op of
           IRConst d r \<Rightarrow> ssa2 d = Some (VScalar (SReal (Some (of_rat r))))
         | IRDist d k \<Rightarrow>
             is_real_law (L k) \<and>
             (\<exists>t \<in> dom \<Sigma>2. \<Sigma>2 t = Some (embed_real_law (L k)) \<and>
                         ssa2 d = Some (VScalar (SRV (proj_inst t))))
         | IROp d bop l r res_\<tau> \<Rightarrow>
             (\<exists>v1 v2 v. ssa2 l = Some v1 \<and> ssa2 r = Some v2 \<and>
                        \<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2) \<and>
                        op_val v1 bop v2 = Some v \<and> val_has_type \<Sigma>2 v res_\<tau> \<and>
                        ssa2 d = Some v)
         | IRDot d l r res_\<tau> \<Rightarrow>
             (\<exists>xs ys v. ssa2 l = Some (VVec xs) \<and> ssa2 r = Some (VVec ys) \<and>
                        op_val (VVec xs) Mul (VVec ys) = Some v \<and> val_has_type \<Sigma>2 v res_\<tau> \<and>
                        ssa2 d = Some v)
         | IRVec d elems res_\<tau> \<Rightarrow>
             elems \<noteq> [] \<and>
             (\<exists>as. lookup_scalars ssa2 elems = Some as \<and> val_has_type \<Sigma>2 (VVec as) res_\<tau> \<and>
                   ssa2 d = Some (VVec as))
         | IRExtract d v_ssa idx res_\<tau> \<Rightarrow>
             (\<exists>vs. ssa2 v_ssa = Some (VVec vs) \<and> idx < length vs \<and>
                   val_has_type \<Sigma>2 (VScalar (vs ! idx)) res_\<tau> \<and>
                   ssa2 d = Some (VScalar (vs ! idx)))
         | _ \<Rightarrow> False" .
  have use_val_ok: "ssa_cur (cmap u) = Some (replay_val \<pi> (the (ssa2 u)))"
    if hu: "u \<in> op_uses_set op" for u
  proof -
    from slice_uses[rule_format, OF eq_sl hu] show ?thesis
    proof
      assume uc: "u \<in> consts'"
      with slice_consts obtain r where su: "ssa2 u = Some (VScalar (SReal (Some (of_rat r))))"
        and un: "u \<notin> set (map (the \<circ> op_dst) slice)" by blast
      from un eq_sl have "u \<notin> set (map (the \<circ> op_dst) ops_a)" by simp
      with Cons.prems(9) have cu: "cmap u = u" by simp
      from su have "u \<in> dom ssa2" by blast
      with Cons.prems(5) su cu show ?thesis by simp
    next
      assume "u \<in> set (map (the \<circ> op_dst) ops_a)"
      with Cons.prems(8) show ?thesis by blast
    qed
  qed
  have use_ro: "reads_only_val (slice_dist_set ssa2 ops_a) (the (ssa2 u))"
    if hu: "u \<in> op_uses_set op"
    and ro_done: "\<forall>q \<in> set ops_a. reads_only_val (slice_dist_set ssa2 ops_a) (the (ssa2 (the (op_dst q))))"
    for u
  proof -
    from slice_uses[rule_format, OF eq_sl hu] show ?thesis
    proof
      assume "u \<in> consts'"
      with slice_consts show ?thesis by fastforce
    next
      assume "u \<in> set (map (the \<circ> op_dst) ops_a)"
      then obtain q where "q \<in> set ops_a" "u = the (op_dst q)" by auto
      with ro_done show ?thesis by blast
    qed
  qed
  from slice_prefix_reads_only[OF defs_orig slice_sub _ slice_uses eq_sl] slice_consts
  have ro_done: "\<forall>q \<in> set ops_a. reads_only_val (slice_dist_set ssa2 ops_a) (the (ssa2 (the (op_dst q))))"
    by blast
  from Cons.prems(2) have wft_cur: "wf_table \<Sigma>_cur" unfolding wf_state_def by simp
  have step_exists:
    "\<exists>ssa1 \<Sigma>1 \<pi>1.
       denote_ir_op L (ssa_cur, slots2, \<Sigma>_cur) ?op' = Some (ssa1, slots2, \<Sigma>1) \<and>
       wf_state (lift_ir_env ssa1 slots2) \<Sigma>1 \<and>
       \<Sigma>_cur \<sqsubseteq> \<Sigma>1 \<and>
       defs_ok L ssa1 \<Sigma>1 (?op' # defs_rev) \<and>
       (\<forall>x \<in> dom ssa_cur. ssa1 x = ssa_cur x) \<and>
       (\<forall>x \<in> dom ssa1. x \<in> dom ssa_cur \<or> x = ?d') \<and>
       (\<forall>x \<in> set (map (the \<circ> op_dst) (?op' # defs_rev)). x \<in> dom ssa1) \<and>
       (\<forall>k \<ge> Suc nid. mk_fresh_ssa pfx k \<notin> dom ssa1 \<and> mk_fresh_ssa pfx k \<notin> dom slots2) \<and>
       inj_on \<pi>1 (slice_dist_set ssa2 (ops_a @ [op])) \<and>
       \<pi>1 ` (slice_dist_set ssa2 (ops_a @ [op])) \<subseteq> dom \<Sigma>1 - dom \<Sigma>2 \<and>
       (\<forall>t \<in> slice_dist_set ssa2 (ops_a @ [op]). \<Sigma>1 (\<pi>1 t) = \<Sigma>2 t) \<and>
       (\<forall>d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op])).
           ssa1 ((cmap(d := ?d')) d0) = Some (replay_val \<pi>1 (the (ssa2 d0))))"
  proof (cases op)
    case (IRDist dd k)
    with dst_op have d_eq: "dd = d" by simp
    from mem_op[unfolded IRDist, unfolded ir_op.case] d_eq obtain t where
      isk: "is_real_law (L k)" and tdom: "t \<in> dom \<Sigma>2" and
      tsig: "\<Sigma>2 t = Some (embed_real_law (L k))" and
      hs: "ssa2 d = Some (VScalar (SRV (proj_inst t)))" by blast
    let ?s_new = "fresh_inst \<Sigma>_cur"
    let ?ssa1 = "ssa_cur(?d' \<mapsto> VScalar (SRV (proj_inst ?s_new)))"
    let ?\<Sigma>1 = "\<Sigma>_cur(?s_new \<mapsto> embed_real_law (L k))"
    let ?\<pi>1 = "\<pi>(t := ?s_new)"
    from fr_cur isk IRDist have ok1: "denote_ir_op L (ssa_cur, slots2, \<Sigma>_cur) ?op' = Some (?ssa1, slots2, ?\<Sigma>1)"
      by (simp add: denote_ir_op_def Let_def)
    from denote_ir_op_preserves_wf[OF wfl Cons.prems(2) ok1]
    have wf1: "wf_state (lift_ir_env ?ssa1 slots2) ?\<Sigma>1" and ext_cur: "\<Sigma>_cur \<sqsubseteq> ?\<Sigma>1"
      and ag1: "\<forall>x \<in> dom ssa_cur. ?ssa1 x = ssa_cur x" by blast+
    from defs_ok_step_ir_op[OF wfl Cons.prems(4) ok1 _ Cons.prems(6) Cons.prems(2)]
    have defs1: "defs_ok L ?ssa1 ?\<Sigma>1 (?op' # defs_rev)" using IRDist by simp
    have dom_sub1: "\<forall>x \<in> dom ?ssa1. x \<in> dom ssa_cur \<or> x = ?d'" by auto
    from Cons.prems(6) ok1 IRDist have defs_dom1: "\<forall>x \<in> set (map (the \<circ> op_dst) (?op' # defs_rev)). x \<in> dom ?ssa1"
      by auto
    from Cons.prems(7) mk_fresh_ssa_inj[of pfx]
    have fr_suc: "\<forall>k \<ge> Suc nid. mk_fresh_ssa pfx k \<notin> dom ?ssa1 \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      by auto
    have t_nmem_a: "t \<notin> slice_dist_set ssa2 ops_a"
    proof
      assume "t \<in> slice_dist_set ssa2 ops_a"
      then obtain d0 k0 where m0: "IRDist d0 k0 \<in> set ops_a" and hs0: "ssa2 d0 = Some (VScalar (SRV (proj_inst t)))"
        by (auto simp: slice_dist_set_def)
      from m0 eq_sl slice_sub have orig0: "IRDist d0 k0 \<in> set defs_orig" by auto
      from m0 d_nmem_a have "d0 \<noteq> d" by force
      from defs_ok_dist_inj[OF defs_orig orig0 op_orig[unfolded IRDist d_eq] this hs0 hs]
      show False by simp
    qed
    have set_dist_eq: "slice_dist_set ssa2 (ops_a @ [op]) = insert t (slice_dist_set ssa2 ops_a)"
      using IRDist d_eq hs by (auto simp: slice_dist_set_def)
    from wft_cur have fin_cur: "finite (dom \<Sigma>_cur)" unfolding wf_table_def by simp
    from fresh_inst_notin_dom[OF fin_cur] have snew_nmem: "?s_new \<notin> dom \<Sigma>_cur" .
    from snew_nmem Cons.prems(11) have snew_ni: "?s_new \<notin> \<pi> ` slice_dist_set ssa2 ops_a" by blast
    from snew_nmem Cons.prems(3) have snew_nd2: "?s_new \<notin> dom \<Sigma>2"
      using table_ext_dom[OF Cons.prems(3)] by blast
    have pi1_inj: "inj_on ?\<pi>1 (slice_dist_set ssa2 (ops_a @ [op]))"
    proof (subst set_dist_eq, intro inj_onI)
      fix x y assume hx: "x \<in> insert t (slice_dist_set ssa2 ops_a)"
        and hy: "y \<in> insert t (slice_dist_set ssa2 ops_a)"
        and eq: "?\<pi>1 x = ?\<pi>1 y"
      show "x = y"
      proof (cases "x = t")
        case xt: True
        show ?thesis
        proof (cases "y = t")
          case True
          with xt show ?thesis by simp
        next
          case False
          with xt hy eq snew_ni show ?thesis by (auto simp: image_iff)
        qed
      next
        case xf: False
        show ?thesis
        proof (cases "y = t")
          case True
          with xf hx eq snew_ni show ?thesis by (auto simp: image_iff)
        next
          case False
          with xf hx hy eq Cons.prems(10) show ?thesis by (auto dest: inj_onD)
        qed
      qed
    qed
    have pi1_rng: "?\<pi>1 ` slice_dist_set ssa2 (ops_a @ [op]) \<subseteq> dom ?\<Sigma>1 - dom \<Sigma>2"
      using Cons.prems(11) t_nmem_a snew_nd2 set_dist_eq by auto
    have pi1_law: "\<forall>t0 \<in> slice_dist_set ssa2 (ops_a @ [op]). ?\<Sigma>1 (?\<pi>1 t0) = \<Sigma>2 t0"
      using Cons.prems(12) tsig t_nmem_a snew_nmem set_dist_eq Cons.prems(11)
      by (auto simp: fun_upd_def)
    have done_ok: "\<forall>d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op])).
                      ?ssa1 ((cmap(d := ?d')) d0) = Some (replay_val ?\<pi>1 (the (ssa2 d0)))"
    proof
      fix d0 assume d0_in: "d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op]))"
      show "?ssa1 ((cmap(d := ?d')) d0) = Some (replay_val ?\<pi>1 (the (ssa2 d0)))"
      proof (cases "d0 = d")
        case True
        with hs d_eq show ?thesis by (simp add: replay_rv_def proj_inst_def fun_eq_iff)
      next
        case False
        with d0_in dst_op obtain q where q_in: "q \<in> set ops_a" and d0_q: "d0 = the (op_dst q)"
          by auto
        from d0_in False dst_op have d0_a: "d0 \<in> set (map (the \<circ> op_dst) ops_a)" by simp
        from Cons.prems(8)[rule_format, OF d0_a]
        have cur_q: "ssa_cur (cmap d0) = Some (replay_val \<pi> (the (ssa2 d0)))" .
        have cmap_ne: "cmap d0 \<noteq> ?d'"
        proof -
          from cur_q have "cmap d0 \<in> dom ssa_cur" by blast
          with Cons.prems(7)[rule_format, OF le_refl] show ?thesis by auto
        qed
        from ro_done q_in d0_q have "reads_only_val (slice_dist_set ssa2 ops_a) (the (ssa2 d0))"
          by simp
        from replay_val_reads_only_cong[OF this, of ?\<pi>1 \<pi>] t_nmem_a
        have rep_eq: "replay_val ?\<pi>1 (the (ssa2 d0)) = replay_val \<pi> (the (ssa2 d0))" by simp
        from False cmap_ne cur_q rep_eq show ?thesis by simp
      qed
    qed
    from ok1 wf1 ext_cur defs1 ag1 dom_sub1 defs_dom1 fr_suc pi1_inj pi1_rng pi1_law done_ok
    show ?thesis by (intro exI[of _ ?ssa1] exI[of _ ?\<Sigma>1] exI[of _ ?\<pi>1]) blast
  next
    case (IROp dop bop l r res_\<tau>)
    with dst_op have d_eq: "dop = d" by simp
    from mem_op[unfolded IROp, unfolded ir_op.case] d_eq obtain v1 v2 v where
      hl: "ssa2 l = Some v1" and hr: "ssa2 r = Some v2" and
      nvv: "\<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2)" and
      opv: "op_val v1 bop v2 = Some v" and vt: "val_has_type \<Sigma>2 v res_\<tau>" and
      hd: "ssa2 d = Some v" by blast
    have l_in: "l \<in> op_uses_set op" and r_in: "r \<in> op_uses_set op"
      using IROp by (simp_all add: op_uses_set_def)
    from use_val_ok[OF l_in] hl have hl': "ssa_cur (cmap l) = Some (replay_val \<pi> v1)" by simp
    from use_val_ok[OF r_in] hr have hr': "ssa_cur (cmap r) = Some (replay_val \<pi> v2)" by simp
    have nvv': "\<not> (bop = Mul \<and> is_vec_val (replay_val \<pi> v1) \<and> is_vec_val (replay_val \<pi> v2))"
      using nvv by (cases v1; cases v2) simp_all
    from replay_val_op_val[of \<pi> v1 bop v2] opv
    have opv': "op_val (replay_val \<pi> v1) bop (replay_val \<pi> v2) = Some (replay_val \<pi> v)" by simp
    from use_ro[OF l_in ro_done] hl use_ro[OF r_in ro_done] hr
    have "reads_only_val (slice_dist_set ssa2 ops_a) v1"
      and "reads_only_val (slice_dist_set ssa2 ops_a) v2" by simp_all
    from op_val_reads_only[OF this opv]
    have ro_v: "reads_only_val (slice_dist_set ssa2 ops_a) v" .
    have rng_cur: "\<pi> ` slice_dist_set ssa2 ops_a \<subseteq> dom \<Sigma>_cur" using Cons.prems(11) by blast
    from replay_val_wf_reads_only[OF vt finite_slice_dist_set ro_v wft_cur rng_cur]
    have vt': "val_has_type \<Sigma>_cur (replay_val \<pi> v) res_\<tau>" by blast
    let ?ssa1 = "ssa_cur(?d' \<mapsto> replay_val \<pi> v)"
    from fr_cur hl' hr' nvv' opv' vt' IROp
    have ok1: "denote_ir_op L (ssa_cur, slots2, \<Sigma>_cur) ?op' = Some (?ssa1, slots2, \<Sigma>_cur)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl Cons.prems(2) ok1]
    have wf1: "wf_state (lift_ir_env ?ssa1 slots2) \<Sigma>_cur" and ext_cur: "\<Sigma>_cur \<sqsubseteq> \<Sigma>_cur"
      and ag1: "\<forall>x \<in> dom ssa_cur. ?ssa1 x = ssa_cur x" by blast+
    from defs_ok_step_ir_op[OF wfl Cons.prems(4) ok1 _ Cons.prems(6) Cons.prems(2)]
    have defs1: "defs_ok L ?ssa1 \<Sigma>_cur (?op' # defs_rev)" using IROp by simp
    have dom_sub1: "\<forall>x \<in> dom ?ssa1. x \<in> dom ssa_cur \<or> x = ?d'" by auto
    from Cons.prems(6) ok1 IROp have defs_dom1: "\<forall>x \<in> set (map (the \<circ> op_dst) (?op' # defs_rev)). x \<in> dom ?ssa1"
      by auto
    from Cons.prems(7) mk_fresh_ssa_inj[of pfx]
    have fr_suc: "\<forall>k \<ge> Suc nid. mk_fresh_ssa pfx k \<notin> dom ?ssa1 \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      by auto
    have set_dist_eq: "slice_dist_set ssa2 (ops_a @ [op]) = slice_dist_set ssa2 ops_a"
      using IROp by (auto simp: slice_dist_set_def)
    have done_ok: "\<forall>d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op])).
                      ?ssa1 ((cmap(d := ?d')) d0) = Some (replay_val \<pi> (the (ssa2 d0)))"
    proof
      fix d0 assume d0_in: "d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op]))"
      show "?ssa1 ((cmap(d := ?d')) d0) = Some (replay_val \<pi> (the (ssa2 d0)))"
      proof (cases "d0 = d")
        case True
        with hd d_eq show ?thesis by simp
      next
        case False
        with d0_in dst_op have d0_a: "d0 \<in> set (map (the \<circ> op_dst) ops_a)" by simp
        from Cons.prems(8)[rule_format, OF d0_a]
        have cur_q: "ssa_cur (cmap d0) = Some (replay_val \<pi> (the (ssa2 d0)))" .
        with Cons.prems(7)[rule_format, OF le_refl] have cmap_ne: "cmap d0 \<noteq> ?d'" by auto
        with False cur_q show ?thesis by simp
      qed
    qed
    from ok1 wf1 ext_cur defs1 ag1 dom_sub1 defs_dom1 fr_suc Cons.prems(10,11,12) set_dist_eq done_ok
    show ?thesis by (intro exI[of _ ?ssa1] exI[of _ \<Sigma>_cur] exI[of _ \<pi>]) simp
  next
    case (IRDot dop l r res_\<tau>)
    with dst_op have d_eq: "dop = d" by simp
    from mem_op[unfolded IRDot, unfolded ir_op.case] d_eq obtain xs ys v where
      hl: "ssa2 l = Some (VVec xs)" and hr: "ssa2 r = Some (VVec ys)" and
      opv: "op_val (VVec xs) Mul (VVec ys) = Some v" and vt: "val_has_type \<Sigma>2 v res_\<tau>" and
      hd: "ssa2 d = Some v" by blast
    have l_in: "l \<in> op_uses_set op" and r_in: "r \<in> op_uses_set op"
      using IRDot by (simp_all add: op_uses_set_def)
    from use_val_ok[OF l_in] hl have hl': "ssa_cur (cmap l) = Some (VVec (map (replay_scalar \<pi>) xs))" by simp
    from use_val_ok[OF r_in] hr have hr': "ssa_cur (cmap r) = Some (VVec (map (replay_scalar \<pi>) ys))" by simp
    from replay_val_op_val[of \<pi> "VVec xs" Mul "VVec ys"] opv
    have opv': "op_val (VVec (map (replay_scalar \<pi>) xs)) Mul (VVec (map (replay_scalar \<pi>) ys)) = Some (replay_val \<pi> v)"
      by simp
    from use_ro[OF l_in ro_done] hl use_ro[OF r_in ro_done] hr
    have "reads_only_val (slice_dist_set ssa2 ops_a) (VVec xs)"
      and "reads_only_val (slice_dist_set ssa2 ops_a) (VVec ys)" by simp_all
    from op_val_reads_only[OF this opv]
    have ro_v: "reads_only_val (slice_dist_set ssa2 ops_a) v" .
    have rng_cur: "\<pi> ` slice_dist_set ssa2 ops_a \<subseteq> dom \<Sigma>_cur" using Cons.prems(11) by blast
    from replay_val_wf_reads_only[OF vt finite_slice_dist_set ro_v wft_cur rng_cur]
    have vt': "val_has_type \<Sigma>_cur (replay_val \<pi> v) res_\<tau>" by blast
    let ?ssa1 = "ssa_cur(?d' \<mapsto> replay_val \<pi> v)"
    from fr_cur hl' hr' opv' vt' IRDot
    have ok1: "denote_ir_op L (ssa_cur, slots2, \<Sigma>_cur) ?op' = Some (?ssa1, slots2, \<Sigma>_cur)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl Cons.prems(2) ok1]
    have wf1: "wf_state (lift_ir_env ?ssa1 slots2) \<Sigma>_cur" and ext_cur: "\<Sigma>_cur \<sqsubseteq> \<Sigma>_cur"
      and ag1: "\<forall>x \<in> dom ssa_cur. ?ssa1 x = ssa_cur x" by blast+
    from defs_ok_step_ir_op[OF wfl Cons.prems(4) ok1 _ Cons.prems(6) Cons.prems(2)]
    have defs1: "defs_ok L ?ssa1 \<Sigma>_cur (?op' # defs_rev)" using IRDot by simp
    have dom_sub1: "\<forall>x \<in> dom ?ssa1. x \<in> dom ssa_cur \<or> x = ?d'" by auto
    from Cons.prems(6) ok1 IRDot have defs_dom1: "\<forall>x \<in> set (map (the \<circ> op_dst) (?op' # defs_rev)). x \<in> dom ?ssa1"
      by auto
    from Cons.prems(7) mk_fresh_ssa_inj[of pfx]
    have fr_suc: "\<forall>k \<ge> Suc nid. mk_fresh_ssa pfx k \<notin> dom ?ssa1 \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      by auto
    have set_dist_eq: "slice_dist_set ssa2 (ops_a @ [op]) = slice_dist_set ssa2 ops_a"
      using IRDot by (auto simp: slice_dist_set_def)
    have done_ok: "\<forall>d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op])).
                      ?ssa1 ((cmap(d := ?d')) d0) = Some (replay_val \<pi> (the (ssa2 d0)))"
    proof
      fix d0 assume d0_in: "d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op]))"
      show "?ssa1 ((cmap(d := ?d')) d0) = Some (replay_val \<pi> (the (ssa2 d0)))"
      proof (cases "d0 = d")
        case True
        with hd d_eq show ?thesis by simp
      next
        case False
        with d0_in dst_op have d0_a: "d0 \<in> set (map (the \<circ> op_dst) ops_a)" by simp
        from Cons.prems(8)[rule_format, OF d0_a]
        have cur_q: "ssa_cur (cmap d0) = Some (replay_val \<pi> (the (ssa2 d0)))" .
        with Cons.prems(7)[rule_format, OF le_refl] have cmap_ne: "cmap d0 \<noteq> ?d'" by auto
        with False cur_q show ?thesis by simp
      qed
    qed
    from ok1 wf1 ext_cur defs1 ag1 dom_sub1 defs_dom1 fr_suc Cons.prems(10,11,12) set_dist_eq done_ok
    show ?thesis by (intro exI[of _ ?ssa1] exI[of _ \<Sigma>_cur] exI[of _ \<pi>]) simp
  next
    case (IRVec dop elems res_\<tau>)
    with dst_op have d_eq: "dop = d" by simp
    from mem_op[unfolded IRVec, unfolded ir_op.case] d_eq obtain as where
      ne: "elems \<noteq> []" and lk: "lookup_scalars ssa2 elems = Some as" and
      vt: "val_has_type \<Sigma>2 (VVec as) res_\<tau>" and hd: "ssa2 d = Some (VVec as)" by blast
    have el_uses: "\<forall>e \<in> set elems. e \<in> op_uses_set op"
      using IRVec by (simp add: op_uses_set_def)
    have el_ok: "\<forall>e \<in> set elems. ssa_cur (cmap e) = Some (replay_val \<pi> (the (ssa2 e)))"
      using el_uses use_val_ok by blast
    from lookup_scalars_replay_map[where ssa_cur=ssa_cur and cmap=cmap and \<pi>=\<pi>, OF lk el_ok]
    have lk': "lookup_scalars ssa_cur (map cmap elems) = Some (map (replay_scalar \<pi>) as)" .
    have ro_v: "reads_only_val (slice_dist_set ssa2 ops_a) (VVec as)"
      using lk el_uses
    proof (induction elems arbitrary: as)
      case Nil
      then show ?case by simp
    next
      case (Cons e es)
      from Cons.prems(1) obtain a as' where
        he: "ssa2 e = Some (VScalar a)" and rest: "lookup_scalars ssa2 es = Some as'" and
        aeq: "as = a # as'" by (auto split: option.splits val.splits)
      from Cons.prems(2) have "e \<in> op_uses_set op" by simp
      from use_ro[OF this ro_done] he have "reads_only_scalar (slice_dist_set ssa2 ops_a) a" by simp
      with Cons.IH[OF rest] Cons.prems(2) aeq show ?case by auto
    qed
    have rng_cur: "\<pi> ` slice_dist_set ssa2 ops_a \<subseteq> dom \<Sigma>_cur" using Cons.prems(11) by blast
    from replay_val_wf_reads_only[OF vt finite_slice_dist_set ro_v wft_cur rng_cur]
    have vt': "val_has_type \<Sigma>_cur (VVec (map (replay_scalar \<pi>) as)) res_\<tau>" by simp
    let ?ssa1 = "ssa_cur(?d' \<mapsto> VVec (map (replay_scalar \<pi>) as))"
    from fr_cur ne lk' vt' IRVec
    have ok1: "denote_ir_op L (ssa_cur, slots2, \<Sigma>_cur) ?op' = Some (?ssa1, slots2, \<Sigma>_cur)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl Cons.prems(2) ok1]
    have wf1: "wf_state (lift_ir_env ?ssa1 slots2) \<Sigma>_cur" and ext_cur: "\<Sigma>_cur \<sqsubseteq> \<Sigma>_cur"
      and ag1: "\<forall>x \<in> dom ssa_cur. ?ssa1 x = ssa_cur x" by blast+
    from defs_ok_step_ir_op[OF wfl Cons.prems(4) ok1 _ Cons.prems(6) Cons.prems(2)]
    have defs1: "defs_ok L ?ssa1 \<Sigma>_cur (?op' # defs_rev)" using IRVec by simp
    have dom_sub1: "\<forall>x \<in> dom ?ssa1. x \<in> dom ssa_cur \<or> x = ?d'" by auto
    from Cons.prems(6) ok1 IRVec have defs_dom1: "\<forall>x \<in> set (map (the \<circ> op_dst) (?op' # defs_rev)). x \<in> dom ?ssa1"
      by auto
    from Cons.prems(7) mk_fresh_ssa_inj[of pfx]
    have fr_suc: "\<forall>k \<ge> Suc nid. mk_fresh_ssa pfx k \<notin> dom ?ssa1 \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      by auto
    have set_dist_eq: "slice_dist_set ssa2 (ops_a @ [op]) = slice_dist_set ssa2 ops_a"
      using IRVec by (auto simp: slice_dist_set_def)
    have done_ok: "\<forall>d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op])).
                      ?ssa1 ((cmap(d := ?d')) d0) = Some (replay_val \<pi> (the (ssa2 d0)))"
    proof
      fix d0 assume d0_in: "d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op]))"
      show "?ssa1 ((cmap(d := ?d')) d0) = Some (replay_val \<pi> (the (ssa2 d0)))"
      proof (cases "d0 = d")
        case True
        with hd d_eq show ?thesis by simp
      next
        case False
        with d0_in dst_op have d0_a: "d0 \<in> set (map (the \<circ> op_dst) ops_a)" by simp
        from Cons.prems(8)[rule_format, OF d0_a]
        have cur_q: "ssa_cur (cmap d0) = Some (replay_val \<pi> (the (ssa2 d0)))" .
        with Cons.prems(7)[rule_format, OF le_refl] have cmap_ne: "cmap d0 \<noteq> ?d'" by auto
        with False cur_q show ?thesis by simp
      qed
    qed
    from ok1 wf1 ext_cur defs1 ag1 dom_sub1 defs_dom1 fr_suc Cons.prems(10,11,12) set_dist_eq done_ok
    show ?thesis by (intro exI[of _ ?ssa1] exI[of _ \<Sigma>_cur] exI[of _ \<pi>]) simp
  next
    case (IRExtract dop v_ssa idx res_\<tau>)
    with dst_op have d_eq: "dop = d" by simp
    from mem_op[unfolded IRExtract, unfolded ir_op.case] d_eq obtain vs where
      hv: "ssa2 v_ssa = Some (VVec vs)" and idx: "idx < length vs" and
      vt: "val_has_type \<Sigma>2 (VScalar (vs ! idx)) res_\<tau>" and hd: "ssa2 d = Some (VScalar (vs ! idx))"
      by blast
    have v_in: "v_ssa \<in> op_uses_set op" using IRExtract by (simp add: op_uses_set_def)
    from use_val_ok[OF v_in] hv
    have hv': "ssa_cur (cmap v_ssa) = Some (VVec (map (replay_scalar \<pi>) vs))" by simp
    from use_ro[OF v_in ro_done] hv idx
    have ro_el: "reads_only_val (slice_dist_set ssa2 ops_a) (VScalar (vs ! idx))" by simp
    have rng_cur: "\<pi> ` slice_dist_set ssa2 ops_a \<subseteq> dom \<Sigma>_cur" using Cons.prems(11) by blast
    from replay_val_wf_reads_only[OF vt finite_slice_dist_set ro_el wft_cur rng_cur] idx
    have vt': "val_has_type \<Sigma>_cur (VScalar (map (replay_scalar \<pi>) vs ! idx)) res_\<tau>" by simp
    let ?ssa1 = "ssa_cur(?d' \<mapsto> VScalar (map (replay_scalar \<pi>) vs ! idx))"
    from fr_cur hv' idx vt' IRExtract
    have ok1: "denote_ir_op L (ssa_cur, slots2, \<Sigma>_cur) ?op' = Some (?ssa1, slots2, \<Sigma>_cur)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl Cons.prems(2) ok1]
    have wf1: "wf_state (lift_ir_env ?ssa1 slots2) \<Sigma>_cur" and ext_cur: "\<Sigma>_cur \<sqsubseteq> \<Sigma>_cur"
      and ag1: "\<forall>x \<in> dom ssa_cur. ?ssa1 x = ssa_cur x" by blast+
    from defs_ok_step_ir_op[OF wfl Cons.prems(4) ok1 _ Cons.prems(6) Cons.prems(2)]
    have defs1: "defs_ok L ?ssa1 \<Sigma>_cur (?op' # defs_rev)" using IRExtract by simp
    have dom_sub1: "\<forall>x \<in> dom ?ssa1. x \<in> dom ssa_cur \<or> x = ?d'" by auto
    from Cons.prems(6) ok1 IRExtract have defs_dom1: "\<forall>x \<in> set (map (the \<circ> op_dst) (?op' # defs_rev)). x \<in> dom ?ssa1"
      by auto
    from Cons.prems(7) mk_fresh_ssa_inj[of pfx]
    have fr_suc: "\<forall>k \<ge> Suc nid. mk_fresh_ssa pfx k \<notin> dom ?ssa1 \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      by auto
    have set_dist_eq: "slice_dist_set ssa2 (ops_a @ [op]) = slice_dist_set ssa2 ops_a"
      using IRExtract by (auto simp: slice_dist_set_def)
    have done_ok: "\<forall>d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op])).
                      ?ssa1 ((cmap(d := ?d')) d0) = Some (replay_val \<pi> (the (ssa2 d0)))"
    proof
      fix d0 assume d0_in: "d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op]))"
      show "?ssa1 ((cmap(d := ?d')) d0) = Some (replay_val \<pi> (the (ssa2 d0)))"
      proof (cases "d0 = d")
        case True
        with hd d_eq idx show ?thesis by simp
      next
        case False
        with d0_in dst_op have d0_a: "d0 \<in> set (map (the \<circ> op_dst) ops_a)" by simp
        from Cons.prems(8)[rule_format, OF d0_a]
        have cur_q: "ssa_cur (cmap d0) = Some (replay_val \<pi> (the (ssa2 d0)))" .
        with Cons.prems(7)[rule_format, OF le_refl] have cmap_ne: "cmap d0 \<noteq> ?d'" by auto
        with False cur_q show ?thesis by simp
      qed
    qed
    from ok1 wf1 ext_cur defs1 ag1 dom_sub1 defs_dom1 fr_suc Cons.prems(10,11,12) set_dist_eq done_ok
    show ?thesis by (intro exI[of _ ?ssa1] exI[of _ \<Sigma>_cur] exI[of _ \<pi>]) simp
  qed (use pure_op nconst_op in simp_all)
  then obtain ssa1 \<Sigma>1 \<pi>1 where step:
    "denote_ir_op L (ssa_cur, slots2, \<Sigma>_cur) ?op' = Some (ssa1, slots2, \<Sigma>1)"
    "wf_state (lift_ir_env ssa1 slots2) \<Sigma>1"
    "\<Sigma>_cur \<sqsubseteq> \<Sigma>1"
    "defs_ok L ssa1 \<Sigma>1 (?op' # defs_rev)"
    "\<forall>x \<in> dom ssa_cur. ssa1 x = ssa_cur x"
    "\<forall>x \<in> dom ssa1. x \<in> dom ssa_cur \<or> x = ?d'"
    "\<forall>x \<in> set (map (the \<circ> op_dst) (?op' # defs_rev)). x \<in> dom ssa1"
    "\<forall>k \<ge> Suc nid. mk_fresh_ssa pfx k \<notin> dom ssa1 \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
    "inj_on \<pi>1 (slice_dist_set ssa2 (ops_a @ [op]))"
    "\<pi>1 ` (slice_dist_set ssa2 (ops_a @ [op])) \<subseteq> dom \<Sigma>1 - dom \<Sigma>2"
    "\<forall>t \<in> slice_dist_set ssa2 (ops_a @ [op]). \<Sigma>1 (\<pi>1 t) = \<Sigma>2 t"
    "\<forall>d0 \<in> set (map (the \<circ> op_dst) (ops_a @ [op])).
        ssa1 ((cmap(d := ?d')) d0) = Some (replay_val \<pi>1 (the (ssa2 d0)))"
    by (elim exE conjE) assumption
  have split_next: "slice = (ops_a @ [op]) @ ops_b'" using eq_sl by simp
  have ext2_next: "\<Sigma>2 \<sqsubseteq> \<Sigma>1" using table_ext_trans[OF Cons.prems(3) step(3)] .
  have ssa1_ext: "\<forall>x \<in> dom ssa2. ssa1 x = ssa2 x" using Cons.prems(5) step(5) by (auto simp: domIff)
  have cmap_rest_next: "\<forall>x. x \<notin> set (map (the \<circ> op_dst) (ops_a @ [op])) \<longrightarrow> (cmap(d := ?d')) x = x"
    using Cons.prems(9) dst_op by simp
  from Cons.IH[OF split_next step(2) ext2_next step(4) ssa1_ext step(7) step(8) step(12)
                  cmap_rest_next step(9,10,11) cl_rest]
  obtain new_ops' ssa_end \<Sigma>_end \<pi>' where ih:
    "out_rev' = rev new_ops' @ ?op' # out_rev"
    "Suc nid \<le> nid'"
    "denote_ir_ops L (ssa1, slots2, \<Sigma>1) new_ops' = Some (ssa_end, slots2, \<Sigma>_end)"
    "wf_state (lift_ir_env ssa_end slots2) \<Sigma>_end"
    "\<Sigma>1 \<sqsubseteq> \<Sigma>_end"
    "defs_ok L ssa_end \<Sigma>_end defs_rev'"
    "\<forall>x \<in> dom ssa1. ssa_end x = ssa1 x"
    "\<forall>x \<in> dom ssa_end. x \<in> dom ssa1 \<or> (\<exists>k. Suc nid \<le> k \<and> k < nid' \<and> x = mk_fresh_ssa pfx k)"
    "\<forall>x \<in> set (map (the \<circ> op_dst) defs_rev'). x \<in> dom ssa_end"
    "\<forall>k \<ge> nid'. mk_fresh_ssa pfx k \<notin> dom ssa_end \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
    "inj_on \<pi>' (slice_dist_set ssa2 slice)"
    "\<pi>' ` (slice_dist_set ssa2 slice) \<subseteq> dom \<Sigma>_end - dom \<Sigma>2"
    "\<forall>t \<in> slice_dist_set ssa2 slice. \<Sigma>_end (\<pi>' t) = \<Sigma>2 t"
    "\<forall>d0 \<in> set (map (the \<circ> op_dst) slice). ssa_end (cmap' d0) = Some (replay_val \<pi>' (the (ssa2 d0)))"
    by (elim exE conjE) assumption
  have out_eq: "out_rev' = rev (?op' # new_ops') @ out_rev" using ih(1) by simp
  have nxt_le: "nid \<le> nid'" using ih(2) by simp
  have dops: "denote_ir_ops L (ssa_cur, slots2, \<Sigma>_cur) (?op' # new_ops') = Some (ssa_end, slots2, \<Sigma>_end)"
    using step(1) ih(3) by simp
  have ext_end: "\<Sigma>_cur \<sqsubseteq> \<Sigma>_end" using table_ext_trans[OF step(3) ih(5)] .
  have ag_end: "\<forall>x \<in> dom ssa_cur. ssa_end x = ssa_cur x" using step(5) ih(7) by (auto simp: domIff)
  have dom_end: "\<forall>x \<in> dom ssa_end. x \<in> dom ssa_cur \<or> (\<exists>k. nid \<le> k \<and> k < nid' \<and> x = mk_fresh_ssa pfx k)"
  proof
    fix x assume "x \<in> dom ssa_end"
    with ih(8) consider (a) "x \<in> dom ssa1" | (b) "\<exists>k. Suc nid \<le> k \<and> k < nid' \<and> x = mk_fresh_ssa pfx k"
      by blast
    then show "x \<in> dom ssa_cur \<or> (\<exists>k. nid \<le> k \<and> k < nid' \<and> x = mk_fresh_ssa pfx k)"
    proof cases
      case a
      with step(6) have "x \<in> dom ssa_cur \<or> x = ?d'" by blast
      then show ?thesis using ih(2) by auto
    next
      case b
      then show ?thesis by (auto intro: less_imp_le)
    qed
  qed
  from out_eq nxt_le dops ih(4) ext_end ih(6) ag_end dom_end ih(9,10,11,12,13,14)
  show ?case
    by (intro exI[of _ "?op' # new_ops'"] exI[of _ ssa_end] exI[of _ \<Sigma>_end] exI[of _ \<pi>']) blast
qed

definition replay_ssa_env :: "ssa_env \<Rightarrow> ssa_env \<Rightarrow> (ssa \<Rightarrow> ssa) \<Rightarrow> ssa_env" where
  "replay_ssa_env ssa1 ssa2 \<sigma> = (\<lambda>x. if x \<in> dom ssa1 then ssa2 (\<sigma> x) else None)"

definition slots_compat :: "slot_env \<Rightarrow> slot_env \<Rightarrow> bool" where
  "slots_compat slots1 slots2 \<longleftrightarrow>
     dom slots2 = dom slots1 \<and>
     (\<forall>slot \<tau> opt1. slots1 slot = Some (\<tau>, opt1) \<longrightarrow>
        (\<exists>opt2. slots2 slot = Some (\<tau>, opt2) \<and> (opt1 = None \<longleftrightarrow> opt2 = None)))"

definition replay_inv ::
  "law_env \<Rightarrow> ssa \<Rightarrow> ssa_env \<Rightarrow> slot_env \<Rightarrow> law_table \<Rightarrow>
   replay_state \<Rightarrow> ssa_env \<Rightarrow> slot_env \<Rightarrow> law_table \<Rightarrow> bool" where
  "replay_inv L pfx ssa1 slots1 \<Sigma>1 st ssa2 slots2 \<Sigma>2 \<longleftrightarrow>
     wf_state (lift_ir_env ssa1 slots1) \<Sigma>1 \<and>
     wf_state (lift_ir_env ssa2 slots2) \<Sigma>2 \<and>
     (lift_ir_env ssa1 slots1, \<Sigma>1) \<approx>
     (lift_ir_env (replay_ssa_env ssa1 ssa2 (rp_subst st)) slots2, \<Sigma>2) \<and>
     denote_ir_ops L (Map.empty, Map.empty, Map.empty) (rev (rp_out_rev st)) = Some (ssa2, slots2, \<Sigma>2) \<and>
     defs_ok L ssa2 \<Sigma>2 (rp_defs_rev st) \<and>
     (\<forall>x \<in> set (map (the \<circ> op_dst) (rp_defs_rev st)). x \<in> dom ssa2) \<and>
     slots_compat slots1 slots2 \<and>
     (\<forall>x \<in> dom ssa1. rp_subst st x \<in> dom ssa2) \<and>
     (\<forall>x. x \<notin> dom ssa1 \<longrightarrow> rp_subst st x = x) \<and>
     (\<forall>k \<ge> rp_next st. mk_fresh_ssa pfx k \<notin> dom ssa2 \<and> mk_fresh_ssa pfx k \<notin> dom slots2) \<and>
     (\<forall>x \<in> dom ssa2. x \<in> dom ssa1 \<or> (\<exists>k < rp_next st. x = mk_fresh_ssa pfx k)) \<and>
     (\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1 \<and> mk_fresh_ssa pfx k \<notin> dom slots1)"

lemma wf_state_replay_ssa_env:
  assumes wf1: "wf_state (lift_ir_env ssa1 slots1) \<Sigma>1"
    and wf2: "wf_state (lift_ir_env ssa2 slots2) \<Sigma>2"
  shows "wf_state (lift_ir_env (replay_ssa_env ssa1 ssa2 \<sigma>) slots2) \<Sigma>2"
proof -
  from wf1 have fin_ssa1: "finite (dom ssa1)"
  proof -
    have inj_ssa: "inj ssa_vname" by (simp add: inj_def ssa_vname_def)
    have sub: "ssa_vname ` dom ssa1 \<subseteq> dom (lift_ir_env ssa1 slots1)"
      by (auto simp: lift_ir_env_def ssa_vname_def domIff)
    from wf1 have "finite (dom (lift_ir_env ssa1 slots1))" unfolding wf_state_def by simp
    from finite_subset[OF sub this] inj_on_subset[OF inj_ssa subset_UNIV]
    show ?thesis by (rule finite_imageD)
  qed
  from wf2 have fin_l2: "finite (dom (lift_ir_env ssa2 slots2))"
    and ok_l2: "\<forall>v \<in> ran (lift_ir_env ssa2 slots2). wf_val v \<and> reads_only_val (dom \<Sigma>2) v"
    and wft2: "wf_table \<Sigma>2" unfolding wf_state_def ran_def by auto
  have sub_slots2: "slot_vname ` {s. \<exists>\<tau> v. slots2 s = Some (\<tau>, Some v)} \<subseteq> dom (lift_ir_env ssa2 slots2)"
    by (auto simp: lift_ir_env_def slot_vname_def domIff)
  from finite_subset[OF sub_slots2 fin_l2]
  have fin_sl2: "finite (slot_vname ` {s. \<exists>\<tau> v. slots2 s = Some (\<tau>, Some v)})" .
  have dom_sub:
    "dom (lift_ir_env (replay_ssa_env ssa1 ssa2 \<sigma>) slots2) \<subseteq>
     ssa_vname ` dom ssa1 \<union> slot_vname ` {s. \<exists>\<tau> v. slots2 s = Some (\<tau>, Some v)}"
  proof
    fix x assume "x \<in> dom (lift_ir_env (replay_ssa_env ssa1 ssa2 \<sigma>) slots2)"
    then obtain v where "lift_ir_env (replay_ssa_env ssa1 ssa2 \<sigma>) slots2 x = Some v" by blast
    then show "x \<in> ssa_vname ` dom ssa1 \<union> slot_vname ` {s. \<exists>\<tau> v. slots2 s = Some (\<tau>, Some v)}"
      by (cases x rule: list.exhaust)
         (auto simp: lift_ir_env_def replay_ssa_env_def ssa_vname_def slot_vname_def
               split: if_splits option.splits)
  qed
  from finite_subset[OF dom_sub] fin_ssa1 fin_sl2
  have fin_res: "finite (dom (lift_ir_env (replay_ssa_env ssa1 ssa2 \<sigma>) slots2))" by blast
  have ok_r: "\<forall>x v. lift_ir_env (replay_ssa_env ssa1 ssa2 \<sigma>) slots2 x = Some v \<longrightarrow>
                    wf_val v \<and> reads_only_val (dom \<Sigma>2) v"
  proof (intro allI impI)
    fix x v assume hxv: "lift_ir_env (replay_ssa_env ssa1 ssa2 \<sigma>) slots2 x = Some v"
    have "v \<in> ran (lift_ir_env ssa2 slots2)"
    proof (cases x rule: list.exhaust)
      case Nil
      with hxv show ?thesis by (simp add: lift_ir_env_def)
    next
      case (Cons c rest)
      show ?thesis
      proof (cases "c = CHR ''V''")
        case True
        with Cons hxv have "ssa2 (\<sigma> rest) = Some v"
          by (auto simp: lift_ir_env_def replay_ssa_env_def split: if_splits option.splits)
        then have "lift_ir_env ssa2 slots2 (ssa_vname (\<sigma> rest)) = Some v"
          by (simp add: lift_ir_env_def ssa_vname_def)
        then show ?thesis by (rule ranI)
      next
        case False
        with Cons hxv have "lift_ir_env ssa2 slots2 x = Some v"
          by (auto simp: lift_ir_env_def replay_ssa_env_def split: if_splits option.splits)
        then show ?thesis by (rule ranI)
      qed
    qed
    with ok_l2 show "wf_val v \<and> reads_only_val (dom \<Sigma>2) v" by blast
  qed
  with fin_res ok_r wft2 show ?thesis unfolding wf_state_def by blast
qed

lemma lift_ir_env_replay_upd:
  assumes dn1: "dst \<notin> dom ssa1"
    and dn2: "dst \<notin> dom ssa2"
    and im2: "\<forall>x \<in> dom ssa1. \<sigma> x \<in> dom ssa2"
    and id_out: "\<sigma> dst = dst"
  shows "lift_ir_env (replay_ssa_env (ssa1(dst \<mapsto> w1)) (ssa2(dst \<mapsto> w2)) \<sigma>) slots2 =
         (lift_ir_env (replay_ssa_env ssa1 ssa2 \<sigma>) slots2)(ssa_vname dst \<mapsto> w2)"
proof (rule ext)
  fix x
  show "lift_ir_env (replay_ssa_env (ssa1(dst \<mapsto> w1)) (ssa2(dst \<mapsto> w2)) \<sigma>) slots2 x =
        ((lift_ir_env (replay_ssa_env ssa1 ssa2 \<sigma>) slots2)(ssa_vname dst \<mapsto> w2)) x"
  proof (cases x rule: list.exhaust)
    case (Cons c cs)
    show ?thesis
    proof (cases "c = CHR ''V''")
      case True
      show ?thesis
      proof (cases "cs = dst")
        case True_cs: True
        with Cons True id_out show ?thesis
          by (simp add: lift_ir_env_def replay_ssa_env_def ssa_vname_def)
      next
        case False
        with Cons True dn1 dn2 im2 show ?thesis
          by (auto simp: lift_ir_env_def replay_ssa_env_def ssa_vname_def)
      qed
    next
      case False
      with Cons show ?thesis by (auto simp: lift_ir_env_def ssa_vname_def)
    qed
  qed (simp add: lift_ir_env_def ssa_vname_def)
qed

lemma lift_ir_env_replay_inst_upd:
  assumes im2: "\<forall>x \<in> dom ssa1. \<sigma> x \<in> dom ssa2"
    and ag2: "\<forall>y \<in> dom ssa2. ssa2' y = ssa2 y"
    and hr: "ssa2' root' = Some w2"
  shows "lift_ir_env (replay_ssa_env (ssa1(dst \<mapsto> w1)) ssa2' (\<sigma>(dst := root'))) slots2 =
         (lift_ir_env (replay_ssa_env ssa1 ssa2 \<sigma>) slots2)(ssa_vname dst \<mapsto> w2)"
proof (rule ext)
  fix x
  show "lift_ir_env (replay_ssa_env (ssa1(dst \<mapsto> w1)) ssa2' (\<sigma>(dst := root'))) slots2 x =
        ((lift_ir_env (replay_ssa_env ssa1 ssa2 \<sigma>) slots2)(ssa_vname dst \<mapsto> w2)) x"
  proof (cases x rule: list.exhaust)
    case (Cons c cs)
    show ?thesis
    proof (cases "c = CHR ''V''")
      case True
      show ?thesis
      proof (cases "cs = dst")
        case True_cs: True
        with Cons True hr show ?thesis
          by (simp add: lift_ir_env_def replay_ssa_env_def ssa_vname_def)
      next
        case False
        with Cons True im2 ag2 show ?thesis
          by (auto simp: lift_ir_env_def replay_ssa_env_def ssa_vname_def)
      qed
    next
      case False
      with Cons show ?thesis by (auto simp: lift_ir_env_def ssa_vname_def)
    qed
  qed (simp add: lift_ir_env_def ssa_vname_def)
qed

lemma lift_ir_env_slot_alloca:
  assumes "slots s = None"
  shows "lift_ir_env ssa (slots(s \<mapsto> (\<tau>, None))) = lift_ir_env ssa slots"
  using assms
  by (intro ext; case_tac x rule: list.exhaust; auto simp: lift_ir_env_def)

lemma lift_ir_env_slot_store:
  "lift_ir_env ssa (slots(s \<mapsto> (\<tau>, Some v))) = (lift_ir_env ssa slots)(slot_vname s \<mapsto> v)"
  by (intro ext; case_tac x rule: list.exhaust; auto simp: lift_ir_env_def slot_vname_def)

lemma lift_ir_env_upd_ssa[simp]:
  "lift_ir_env (ssa(d \<mapsto> v)) slots = (lift_ir_env ssa slots)(ssa_vname d \<mapsto> v)"
  by (intro ext; case_tac x rule: list.exhaust; auto simp: lift_ir_env_def ssa_vname_def)

lemma replay_ir_op_sound:
  assumes wfl: "wf_law_env L"
    and pfx_fresh: "\<forall>k. mk_fresh_ssa pfx k \<notin> set (op_all_names op)"
    and inv: "replay_inv L pfx ssa1 slots1 \<Sigma>1 st ssa2 slots2 \<Sigma>2"
    and op1: "denote_ir_op L (ssa1, slots1, \<Sigma>1) op = Some (ssa1', slots1', \<Sigma>1')"
    and rep: "replay_ir_op pfx op st = Inr st'"
  shows "\<exists>ssa2' slots2' \<Sigma>2'.
           replay_inv L pfx ssa1' slots1' \<Sigma>1' st' ssa2' slots2' \<Sigma>2'"
proof -
  from inv have
    wf1: "wf_state (lift_ir_env ssa1 slots1) \<Sigma>1" and
    wf2: "wf_state (lift_ir_env ssa2 slots2) \<Sigma>2" and
    eq: "(lift_ir_env ssa1 slots1, \<Sigma>1) \<approx>
         (lift_ir_env (replay_ssa_env ssa1 ssa2 (rp_subst st)) slots2, \<Sigma>2)" and
    dops: "denote_ir_ops L (Map.empty, Map.empty, Map.empty) (rev (rp_out_rev st)) = Some (ssa2, slots2, \<Sigma>2)" and
    defs: "defs_ok L ssa2 \<Sigma>2 (rp_defs_rev st)" and
    defs_dom: "\<forall>x \<in> set (map (the \<circ> op_dst) (rp_defs_rev st)). x \<in> dom ssa2" and
    sc: "slots_compat slots1 slots2" and
    im2: "\<forall>x \<in> dom ssa1. rp_subst st x \<in> dom ssa2" and
    id_out: "\<forall>x. x \<notin> dom ssa1 \<longrightarrow> rp_subst st x = x" and
    fr_nxt: "\<forall>k \<ge> rp_next st. mk_fresh_ssa pfx k \<notin> dom ssa2 \<and> mk_fresh_ssa pfx k \<notin> dom slots2" and
    dom2_sub: "\<forall>x \<in> dom ssa2. x \<in> dom ssa1 \<or> (\<exists>k < rp_next st. x = mk_fresh_ssa pfx k)" and
    fr_1: "\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1 \<and> mk_fresh_ssa pfx k \<notin> dom slots1"
    unfolding replay_inv_def by blast+
  let ?\<sigma> = "rp_subst st"
  let ?\<eta>1 = "lift_ir_env ssa1 slots1"
  let ?r2 = "replay_ssa_env ssa1 ssa2 ?\<sigma>"
  let ?\<eta>2 = "lift_ir_env ?r2 slots2"
  from wf_state_replay_ssa_env[OF wf1 wf2] have wf_r2: "wf_state ?\<eta>2 \<Sigma>2" .
  from eq have sh_eq: "shape_env ?\<eta>1 = shape_env ?\<eta>2" by (simp add: obs_equiv_def obs_def)
  from denote_ir_op_preserves_wf[OF wfl wf1 op1] have wf1': "wf_state (lift_ir_env ssa1' slots1') \<Sigma>1'" by blast
  have fr2_of: "DistIR.fresh_ssa ssa2 slots2 z"
    if frz1: "DistIR.fresh_ssa ssa1 slots1 z" and z_in: "z \<in> set (op_all_names op)" for z
  proof -
    from pfx_fresh z_in have nfr: "\<forall>k. z \<noteq> mk_fresh_ssa pfx k" by auto
    from frz1 dom2_sub nfr sc show ?thesis
      by (auto simp: DistIR.fresh_ssa_def slots_compat_def)
  qed
  have r2_ssa_some: "?\<eta>2 (ssa_vname u) = Some (the (ssa2 (?\<sigma> u)))"
    if hu: "ssa1 u = Some v" for u v
  proof -
    from hu have "u \<in> dom ssa1" by blast
    with im2 obtain w where "ssa2 (?\<sigma> u) = Some w" by blast
    with \<open>u \<in> dom ssa1\<close> show ?thesis
      by (simp add: lift_ir_env_def replay_ssa_env_def ssa_vname_def)
  qed
  show ?thesis
  proof (cases op)
    case (IRInstance dst src)
    with denote_ir_op_instance_inv[OF op1[unfolded IRInstance]] obtain a1 a1' where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and
      hs1: "ssa1 src = Some (VScalar a1)" and
      st1: "scalar_has_type \<Sigma>1 a1 TDist" and
      rep1: "fresh_scalar_inst \<Sigma>1 a1 = (a1', \<Sigma>1')" and
      out1: "ssa1' = ssa1(dst \<mapsto> VScalar a1')" "slots1' = slots1" by blast
    from st1 obtain X1 where a1_eq: "a1 = SRV X1" by (cases a1) auto
    from a1_eq rep1 have a1'_eq: "a1' = SRV (proj_inst (fresh_inst \<Sigma>1))"
      and s1'_eq: "\<Sigma>1' = \<Sigma>1(fresh_inst \<Sigma>1 \<mapsto> out_law \<Sigma>1 (SRV X1))" by (auto simp: Let_def)
    have h1s: "?\<eta>1 (ssa_vname src) = Some (VScalar (SRV X1))" using hs1 a1_eq by simp
    from fun_cong[OF sh_eq, of "ssa_vname src"] h1s hs1
    obtain v2 where hs2_r: "?r2 src = Some v2" and h2s: "?\<eta>2 (ssa_vname src) = Some v2"
      and shv: "shape_val (VScalar (SRV X1)) = shape_val v2"
      by (cases "?r2 src") (auto simp: shape_env_def)
    from shv obtain a2 where "v2 = VScalar a2" by (cases v2) auto
    with shv obtain X2 where v2_eq: "v2 = VScalar (SRV X2)" by (cases a2) auto
    let ?src' = "?\<sigma> src"
    from hs1 hs2_r v2_eq have hs2: "ssa2 ?src' = Some (VScalar (SRV X2))"
      by (simp add: replay_ssa_env_def split: if_splits)
    from IRInstance rep obtain slice cmap nxt' out_rev' defs_rev' where
      col: "collect_slice_rev (rp_defs_rev st) {?src'} [] = Some slice" and
      cl: "clone_slice pfx slice id (rp_next st) (rp_out_rev st) (rp_defs_rev st) =
             (cmap, nxt', out_rev', defs_rev')" and
      st'_eq: "st' = \<lparr> rp_next = nxt', rp_subst = ?\<sigma>(dst := cmap ?src'),
                       rp_defs_rev = defs_rev', rp_out_rev = out_rev' \<rparr>"
      by (auto simp: replay_ir_op_def Let_def split: option.splits prod.splits)
    from collect_slice_rev_props[OF defs col, of "{}" ]
    obtain consts' where cprops:
      "\<forall>q \<in> set slice. is_nonconst_pure q"
      "set slice \<subseteq> set (rp_defs_rev st)"
      "distinct (map (the \<circ> op_dst) slice)"
      "?src' \<in> consts' \<or> ?src' \<in> set (map (the \<circ> op_dst) slice)"
      "\<forall>u \<in> consts'. u \<notin> set (map (the \<circ> op_dst) slice) \<and>
                     (\<exists>r. ssa2 u = Some (VScalar (SReal (Some (of_rat r)))))"
      "\<forall>ops_a q ops_b u. slice = ops_a @ q # ops_b \<longrightarrow> u \<in> op_uses_set q \<longrightarrow>
         u \<in> consts' \<or> u \<in> set (map (the \<circ> op_dst) ops_a)"
      by auto
    from cprops(4,5) hs2 have src'_mem: "?src' \<in> set (map (the \<circ> op_dst) slice)" by auto
    from slice_prefix_reads_only[OF defs cprops(2) _ cprops(6), of slice "[]"] cprops(5) src'_mem hs2
    have ro_X2: "reads_only_rv (slice_dist_set ssa2 slice) X2" by force
    have T_sub: "slice_dist_set ssa2 slice \<subseteq> dom \<Sigma>2"
    proof
      fix t assume "t \<in> slice_dist_set ssa2 slice"
      then obtain d0 k0 where "IRDist d0 k0 \<in> set slice" "ssa2 d0 = Some (VScalar (SRV (proj_inst t)))"
        by (auto simp: slice_dist_set_def)
      with cprops(2) have "IRDist d0 k0 \<in> set (rp_defs_rev st)" by blast
      from defs_ok_mem_facts[OF defs this] \<open>ssa2 d0 = _\<close> show "t \<in> dom \<Sigma>2" by auto
    qed
    have ext_self: "\<Sigma>2 \<sqsubseteq> \<Sigma>2" by (simp add: table_ext_def)
    have split_nil: "slice = [] @ slice" by simp
    have ssa_self: "\<forall>x \<in> dom ssa2. ssa2 x = ssa2 x" by simp
    have cmap_done0: "\<forall>d \<in> set (map (the \<circ> op_dst) []). ssa2 (id d) = Some (replay_val id (the (ssa2 d)))" by simp
    have cmap_rest0: "\<forall>x. x \<notin> set (map (the \<circ> op_dst) []) \<longrightarrow> id x = x" by simp
    have pi_inj0: "inj_on id (slice_dist_set ssa2 [])" by (simp add: slice_dist_set_def)
    have pi_rng0: "id ` (slice_dist_set ssa2 []) \<subseteq> dom \<Sigma>2 - dom \<Sigma>2" by (simp add: slice_dist_set_def)
    have pi_law0: "\<forall>t \<in> slice_dist_set ssa2 []. \<Sigma>2 (id t) = \<Sigma>2 t" by (simp add: slice_dist_set_def)
    note cl_raw = clone_slice_sound[OF wfl cprops(2) defs cprops(1,3) cprops(5,6)
           split_nil wf2 ext_self defs ssa_self defs_dom fr_nxt
           cmap_done0 cmap_rest0 pi_inj0 pi_rng0 pi_law0 cl]
    from cl_raw obtain new_ops ssa2' \<Sigma>2' \<pi>' where cl_res:
      "out_rev' = rev new_ops @ rp_out_rev st"
      "rp_next st \<le> nxt'"
      "denote_ir_ops L (ssa2, slots2, \<Sigma>2) new_ops = Some (ssa2', slots2, \<Sigma>2')"
      "wf_state (lift_ir_env ssa2' slots2) \<Sigma>2'"
      "\<Sigma>2 \<sqsubseteq> \<Sigma>2'"
      "defs_ok L ssa2' \<Sigma>2' defs_rev'"
      "\<forall>x \<in> dom ssa2. ssa2' x = ssa2 x"
      "\<forall>x \<in> dom ssa2'. x \<in> dom ssa2 \<or> (\<exists>k. rp_next st \<le> k \<and> k < nxt' \<and> x = mk_fresh_ssa pfx k)"
      "\<forall>x \<in> set (map (the \<circ> op_dst) defs_rev'). x \<in> dom ssa2'"
      "\<forall>k \<ge> nxt'. mk_fresh_ssa pfx k \<notin> dom ssa2' \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      "inj_on \<pi>' (slice_dist_set ssa2 slice)"
      "\<pi>' ` slice_dist_set ssa2 slice \<subseteq> dom \<Sigma>2' - dom \<Sigma>2"
      "\<forall>t \<in> slice_dist_set ssa2 slice. \<Sigma>2' (\<pi>' t) = \<Sigma>2 t"
      "\<forall>d \<in> set (map (the \<circ> op_dst) slice). ssa2' (cmap d) = Some (replay_val \<pi>' (the (ssa2 d)))"
      by (elim exE conjE) simp
    let ?root' = "cmap ?src'"
    from cl_res(14) src'_mem hs2
    have h_root': "ssa2' ?root' = Some (VScalar (SRV (replay_rv \<pi>' X2)))" by force
    from cl_res(4) have wft2': "wf_table \<Sigma>2'" unfolding wf_state_def by simp
    from fr1 have nmem1: "ssa_vname dst \<notin> dom ?\<eta>1"
      by (auto simp: DistIR.fresh_ssa_def lift_ir_env_def ssa_vname_def domIff)
    from replay_dist_indep_step[OF wf1 wf_r2 eq h1s h2s[unfolded v2_eq] wft2' cl_res(5)
                                   finite_slice_dist_set T_sub ro_X2 cl_res(11,12,13) nmem1]
    have eq_rep: "(?\<eta>1(ssa_vname dst \<mapsto> VScalar a1'), \<Sigma>1') \<approx>
                  (?\<eta>2(ssa_vname dst \<mapsto> VScalar (SRV (replay_rv \<pi>' X2))), \<Sigma>2')"
      using a1'_eq s1'_eq by (simp add: Let_def)
    have eta1_eq: "?\<eta>1(ssa_vname dst \<mapsto> VScalar a1') = lift_ir_env ssa1' slots1'"
      using out1 by (intro ext; case_tac x rule: list.exhaust; auto simp: lift_ir_env_def ssa_vname_def)
    from lift_ir_env_replay_inst_upd[OF im2 cl_res(7) h_root', of dst "VScalar a1'" slots2]
         out1 st'_eq
    have eta2_eq: "?\<eta>2(ssa_vname dst \<mapsto> VScalar (SRV (replay_rv \<pi>' X2))) =
                   lift_ir_env (replay_ssa_env ssa1' ssa2' (rp_subst st')) slots2" by simp
    from eq_rep eta1_eq eta2_eq
    have eq': "(lift_ir_env ssa1' slots1', \<Sigma>1') \<approx>
               (lift_ir_env (replay_ssa_env ssa1' ssa2' (rp_subst st')) slots2, \<Sigma>2')" by simp
    from dops cl_res(1,3) st'_eq denote_ir_ops_append
    have dops': "denote_ir_ops L (Map.empty, Map.empty, Map.empty) (rev (rp_out_rev st')) =
                 Some (ssa2', slots2, \<Sigma>2')" by simp
    have im2': "\<forall>x \<in> dom ssa1'. rp_subst st' x \<in> dom ssa2'"
      using out1 st'_eq im2 cl_res(7) h_root' by (auto simp: domIff)
    have id_out': "\<forall>x. x \<notin> dom ssa1' \<longrightarrow> rp_subst st' x = x"
      using out1 st'_eq id_out by auto
    have dom2_sub': "\<forall>x \<in> dom ssa2'. x \<in> dom ssa1' \<or> (\<exists>k < rp_next st'. x = mk_fresh_ssa pfx k)"
    proof
      fix x assume "x \<in> dom ssa2'"
      with cl_res(8) consider (old) "x \<in> dom ssa2" | (new) "\<exists>k. rp_next st \<le> k \<and> k < nxt' \<and> x = mk_fresh_ssa pfx k"
        by blast
      then show "x \<in> dom ssa1' \<or> (\<exists>k < rp_next st'. x = mk_fresh_ssa pfx k)"
      proof cases
        case old
        with dom2_sub out1 cl_res(2) st'_eq show ?thesis by fastforce
      next
        case new
        with st'_eq show ?thesis by auto
      qed
    qed
    have fr_1': "\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1' \<and> mk_fresh_ssa pfx k \<notin> dom slots1'"
      using fr_1 out1 pfx_fresh IRInstance by auto
    from wf1' cl_res(4,6,9,10) eq' dops' sc out1(2) im2' id_out' dom2_sub' fr_1' st'_eq
    show ?thesis
      unfolding replay_inv_def
      by (intro exI[of _ ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2']) simp
  next
    case (IRAlloca slot \<tau>)
    with op1 have fr1: "DistIR.fresh_ssa ssa1 slots1 slot" and wt: "wf_ty \<tau>"
      and out1: "ssa1' = ssa1" "slots1' = slots1(slot \<mapsto> (\<tau>, None))" "\<Sigma>1' = \<Sigma>1"
      by (auto simp: denote_ir_op_def split: if_splits)
    from fr2_of[OF fr1] IRAlloca have fr2: "DistIR.fresh_ssa ssa2 slots2 slot" by simp
    from IRAlloca rep have st'_eq: "st' = st\<lparr> rp_out_rev := IRAlloca slot \<tau> # rp_out_rev st \<rparr>"
      by (simp add: replay_ir_op_def Let_def)
    let ?slots2' = "slots2(slot \<mapsto> (\<tau>, None))"
    from fr2 wt IRAlloca
    have op2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) (IRAlloca slot \<tau>) = Some (ssa2, ?slots2', \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 op2]
    have wf2': "wf_state (lift_ir_env ssa2 ?slots2') \<Sigma>2" by blast
    from fr1 have sn1: "slots1 slot = None" by (cases "slots1 slot") (auto simp: DistIR.fresh_ssa_def)
    from fr2 have sn2: "slots2 slot = None" by (cases "slots2 slot") (auto simp: DistIR.fresh_ssa_def)
    from eq out1 lift_ir_env_slot_alloca[where slots=slots1 and s=slot, OF sn1]
         lift_ir_env_slot_alloca[where slots=slots2 and s=slot, OF sn2] st'_eq
    have eq': "(lift_ir_env ssa1' slots1', \<Sigma>1') \<approx>
               (lift_ir_env (replay_ssa_env ssa1' ssa2 (rp_subst st')) ?slots2', \<Sigma>2)" by simp
    from dops op2 st'_eq denote_ir_ops_append
    have dops': "denote_ir_ops L (Map.empty, Map.empty, Map.empty) (rev (rp_out_rev st')) =
                 Some (ssa2, ?slots2', \<Sigma>2)" by simp
    have sc': "slots_compat slots1' ?slots2'" using sc out1(2) unfolding slots_compat_def by auto
    have fr_nxt': "\<forall>k \<ge> rp_next st'. mk_fresh_ssa pfx k \<notin> dom ssa2 \<and> mk_fresh_ssa pfx k \<notin> dom ?slots2'"
      using fr_nxt pfx_fresh IRAlloca st'_eq by auto
    have fr_1': "\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1' \<and> mk_fresh_ssa pfx k \<notin> dom slots1'"
      using fr_1 out1 pfx_fresh IRAlloca by auto
    from wf1' wf2' eq' dops' defs defs_dom sc' im2 id_out fr_nxt' dom2_sub fr_1' out1 st'_eq
    show ?thesis
      unfolding replay_inv_def
      by (intro exI[of _ ssa2] exI[of _ ?slots2'] exI[of _ \<Sigma>2]) simp
  next
    case (IRStore v_ssa slot)
    with denote_ir_op_store_inv[OF op1[unfolded IRStore]] obtain v1 \<tau> opt1 where
      hv1: "ssa1 v_ssa = Some v1" and hs1: "slots1 slot = Some (\<tau>, opt1)" and
      vt1: "val_has_type \<Sigma>1 v1 \<tau>" and
      out1: "ssa1' = ssa1" "slots1' = slots1(slot \<mapsto> (\<tau>, Some v1))" "\<Sigma>1' = \<Sigma>1" by blast
    from sc[unfolded slots_compat_def, THEN conjunct2, rule_format, OF hs1]
    obtain opt2 where hs2: "slots2 slot = Some (\<tau>, opt2)" by blast
    have h1v: "?\<eta>1 (ssa_vname v_ssa) = Some v1" using hv1 by simp
    from fun_cong[OF sh_eq, of "ssa_vname v_ssa"] h1v hv1
    obtain v2 where hv2_r: "?r2 v_ssa = Some v2" and h2v: "?\<eta>2 (ssa_vname v_ssa) = Some v2"
      by (cases "?r2 v_ssa") (auto simp: shape_env_def)
    from hv1 hv2_r have hv2: "ssa2 (?\<sigma> v_ssa) = Some v2"
      by (simp add: replay_ssa_env_def split: if_splits)
    from obs_equiv_val_has_type_fwd[OF wf1 wf_r2 eq h1v h2v vt1]
    have vt2: "val_has_type \<Sigma>2 v2 \<tau>" .
    let ?op' = "IRStore (?\<sigma> v_ssa) slot"
    let ?slots2' = "slots2(slot \<mapsto> (\<tau>, Some v2))"
    from hv2 hs2 vt2 have op2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) ?op' = Some (ssa2, ?slots2', \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 op2]
    have wf2': "wf_state (lift_ir_env ssa2 ?slots2') \<Sigma>2" by blast
    from IRStore rep have st'_eq: "st' = st\<lparr> rp_out_rev := ?op' # rp_out_rev st \<rparr>"
      by (simp add: replay_ir_op_def Let_def)
    let ?stmt = "SAssign (slot_vname slot) (EVar (ssa_vname v_ssa))"
    from h1v h2v have ds1: "denote_s ?\<eta>1 \<Sigma>1 ?stmt = Some (?\<eta>1(slot_vname slot \<mapsto> v1), \<Sigma>1)"
      and ds2: "denote_s ?\<eta>2 \<Sigma>2 ?stmt = Some (?\<eta>2(slot_vname slot \<mapsto> v2), \<Sigma>2)" by simp_all
    from A4_stmt_abstraction(2)[OF wf1 wf_r2 eq ds1 ds2]
    have eq1: "(?\<eta>1(slot_vname slot \<mapsto> v1), \<Sigma>1) \<approx> (?\<eta>2(slot_vname slot \<mapsto> v2), \<Sigma>2)" by blast
    with out1 st'_eq lift_ir_env_slot_store
    have eq': "(lift_ir_env ssa1' slots1', \<Sigma>1') \<approx>
               (lift_ir_env (replay_ssa_env ssa1' ssa2 (rp_subst st')) ?slots2', \<Sigma>2)" by simp
    from dops op2 st'_eq denote_ir_ops_append
    have dops': "denote_ir_ops L (Map.empty, Map.empty, Map.empty) (rev (rp_out_rev st')) =
                 Some (ssa2, ?slots2', \<Sigma>2)" by simp
    have sc': "slots_compat slots1' ?slots2'" using sc out1(2) hs1 unfolding slots_compat_def by auto
    have fr_nxt': "\<forall>k \<ge> rp_next st'. mk_fresh_ssa pfx k \<notin> dom ssa2 \<and> mk_fresh_ssa pfx k \<notin> dom ?slots2'"
      using fr_nxt pfx_fresh IRStore st'_eq by auto
    have fr_1': "\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1' \<and> mk_fresh_ssa pfx k \<notin> dom slots1'"
      using fr_1 out1 pfx_fresh IRStore by auto
    from wf1' wf2' eq' dops' defs defs_dom sc' im2 id_out fr_nxt' dom2_sub fr_1' out1 st'_eq
    show ?thesis
      unfolding replay_inv_def
      by (intro exI[of _ ssa2] exI[of _ ?slots2'] exI[of _ \<Sigma>2]) simp
  next
    case (IRLoad dst slot \<tau>)
    with denote_ir_op_load_inv[OF op1[unfolded IRLoad]] obtain v1 where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and hs1: "slots1 slot = Some (\<tau>, Some v1)" and
      vt1: "val_has_type \<Sigma>1 v1 \<tau>" and
      out1: "ssa1' = ssa1(dst \<mapsto> v1)" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1" by blast
    from fr2_of[OF fr1] IRLoad have fr2: "DistIR.fresh_ssa ssa2 slots2 dst" by simp
    from sc[unfolded slots_compat_def, THEN conjunct2, rule_format, OF hs1]
    obtain opt2 where hs2_opt: "slots2 slot = Some (\<tau>, opt2)" and hs2_ne: "Some v1 = None \<longleftrightarrow> opt2 = None"
      by blast
    from hs2_opt hs2_ne obtain v2 where hs2: "slots2 slot = Some (\<tau>, Some v2)"
      by (cases opt2) auto
    have h1s: "?\<eta>1 (slot_vname slot) = Some v1" and h2s: "?\<eta>2 (slot_vname slot) = Some v2"
      using hs1 hs2 by simp_all
    from obs_equiv_val_has_type_fwd[OF wf1 wf_r2 eq h1s h2s vt1] have vt2: "val_has_type \<Sigma>2 v2 \<tau>" .
    let ?ssa2' = "ssa2(dst \<mapsto> v2)"
    from fr2 hs2 vt2 IRLoad
    have op2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 op2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" and ext2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2"
      and ag2: "\<forall>x \<in> dom ssa2. ?ssa2' x = ssa2 x" by blast+
    from IRLoad rep have st'_eq: "st' = st\<lparr> rp_out_rev := op # rp_out_rev st \<rparr>"
      by (simp add: replay_ir_op_def Let_def)
    let ?stmt = "SAssign (ssa_vname dst) (EVar (slot_vname slot))"
    from h1s h2s have ds1: "denote_s ?\<eta>1 \<Sigma>1 ?stmt = Some (?\<eta>1(ssa_vname dst \<mapsto> v1), \<Sigma>1)"
      and ds2: "denote_s ?\<eta>2 \<Sigma>2 ?stmt = Some (?\<eta>2(ssa_vname dst \<mapsto> v2), \<Sigma>2)" by simp_all
    from A4_stmt_abstraction(2)[OF wf1 wf_r2 eq ds1 ds2]
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> v1), \<Sigma>1) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> v2), \<Sigma>2)" by blast
    from fr1 fr2 id_out have dn1: "dst \<notin> dom ssa1" and dn2: "dst \<notin> dom ssa2" and idd: "?\<sigma> dst = dst"
      by (auto simp: DistIR.fresh_ssa_def)
    from lift_ir_env_replay_upd[OF dn1 dn2 im2 idd, of v1 v2 slots2] out1 st'_eq eq1
    have eq': "(lift_ir_env ssa1' slots1', \<Sigma>1') \<approx>
               (lift_ir_env (replay_ssa_env ssa1' ?ssa2' (rp_subst st')) slots2, \<Sigma>2)"
      by simp
    note dops' = dops op2 st'_eq denote_ir_ops_append
    from wf2' have wft2': "wf_table \<Sigma>2" unfolding wf_state_def by simp
    from defs_ok_mono[OF defs wft2' ext2 ag2]
    have defs': "defs_ok L ?ssa2' \<Sigma>2 (rp_defs_rev st')" using st'_eq IRLoad
      by (simp add: fun_upd_def)
    have defs_dom': "\<forall>x \<in> set (map (the \<circ> op_dst) (rp_defs_rev st')). x \<in> dom ?ssa2'"
      using defs_dom st'_eq IRLoad by auto
    have im2': "\<forall>x \<in> dom ssa1'. rp_subst st' x \<in> dom ?ssa2'"
      using im2 idd out1 st'_eq by auto
    have id_out': "\<forall>x. x \<notin> dom ssa1' \<longrightarrow> rp_subst st' x = x"
      using id_out out1 st'_eq by auto
    have fr_nxt': "\<forall>k \<ge> rp_next st'. mk_fresh_ssa pfx k \<notin> dom ?ssa2' \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      using fr_nxt pfx_fresh IRLoad st'_eq by auto
    have dom2_sub': "\<forall>x \<in> dom ?ssa2'. x \<in> dom ssa1' \<or> (\<exists>k < rp_next st'. x = mk_fresh_ssa pfx k)"
      using dom2_sub out1 st'_eq by auto
    have fr_1': "\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1' \<and> mk_fresh_ssa pfx k \<notin> dom slots1'"
      using fr_1 out1 pfx_fresh IRLoad by auto
    from wf1' wf2' eq' dops' defs' defs_dom' sc out1 im2' id_out' fr_nxt' dom2_sub' fr_1' st'_eq IRLoad
    show ?thesis
      unfolding replay_inv_def
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2])
         (auto simp: denote_ir_ops_append)
  next
    case (IRConst dst r)
    with op1 have fr1: "DistIR.fresh_ssa ssa1 slots1 dst"
      and out1: "ssa1' = ssa1(dst \<mapsto> VScalar (SReal (Some (of_rat r))))" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1"
      by (auto simp: denote_ir_op_def split: if_splits)
    from fr2_of[OF fr1] IRConst have fr2: "DistIR.fresh_ssa ssa2 slots2 dst" by simp
    let ?v = "VScalar (SReal (Some (of_rat r)))"
    let ?ssa2' = "ssa2(dst \<mapsto> ?v)"
    from fr2 IRConst have op2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 op2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" by blast
    from IRConst rep have st'_eq: "st' = st\<lparr> rp_defs_rev := op # rp_defs_rev st, rp_out_rev := op # rp_out_rev st \<rparr>"
      by (simp add: replay_ir_op_def Let_def)
    let ?stmt = "SAssign (ssa_vname dst) (EReal (of_rat r))"
    have ds1: "denote_s ?\<eta>1 \<Sigma>1 ?stmt = Some (?\<eta>1(ssa_vname dst \<mapsto> ?v), \<Sigma>1)"
      and ds2: "denote_s ?\<eta>2 \<Sigma>2 ?stmt = Some (?\<eta>2(ssa_vname dst \<mapsto> ?v), \<Sigma>2)" by simp_all
    from A4_stmt_abstraction(2)[OF wf1 wf_r2 eq ds1 ds2]
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> ?v), \<Sigma>1) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> ?v), \<Sigma>2)" by blast
    from fr1 fr2 id_out have dn1: "dst \<notin> dom ssa1" and dn2: "dst \<notin> dom ssa2" and idd: "?\<sigma> dst = dst"
      by (auto simp: DistIR.fresh_ssa_def)
    from lift_ir_env_replay_upd[OF dn1 dn2 im2 idd, of ?v ?v slots2] out1 st'_eq eq1
    have eq': "(lift_ir_env ssa1' slots1', \<Sigma>1') \<approx>
               (lift_ir_env (replay_ssa_env ssa1' ?ssa2' (rp_subst st')) slots2, \<Sigma>2)"
      by simp
    from defs_ok_step_ir_op[OF wfl defs op2 _ defs_dom wf2] IRConst st'_eq
    have defs': "defs_ok L ?ssa2' \<Sigma>2 (rp_defs_rev st')" by simp
    have defs_dom': "\<forall>x \<in> set (map (the \<circ> op_dst) (rp_defs_rev st')). x \<in> dom ?ssa2'"
      using defs_dom st'_eq IRConst by auto
    have im2': "\<forall>x \<in> dom ssa1'. rp_subst st' x \<in> dom ?ssa2'"
      using im2 idd out1 st'_eq by auto
    have id_out': "\<forall>x. x \<notin> dom ssa1' \<longrightarrow> rp_subst st' x = x"
      using id_out out1 st'_eq by auto
    have fr_nxt': "\<forall>k \<ge> rp_next st'. mk_fresh_ssa pfx k \<notin> dom ?ssa2' \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      using fr_nxt pfx_fresh IRConst st'_eq by auto
    have dom2_sub': "\<forall>x \<in> dom ?ssa2'. x \<in> dom ssa1' \<or> (\<exists>k < rp_next st'. x = mk_fresh_ssa pfx k)"
      using dom2_sub out1 st'_eq by auto
    have fr_1': "\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1' \<and> mk_fresh_ssa pfx k \<notin> dom slots1'"
      using fr_1 out1 pfx_fresh IRConst by auto
    from wf1' wf2' eq' dops op2 denote_ir_ops_append defs' defs_dom' sc out1 im2' id_out'
         fr_nxt' dom2_sub' fr_1' st'_eq IRConst
    show ?thesis
      unfolding replay_inv_def
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2]) auto
  next
    case (IRDist dst k)
    with op1 have fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and isk: "is_real_law (L k)"
      and out1: "ssa1' = ssa1(dst \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>1))))"
                "slots1' = slots1"
                "\<Sigma>1' = \<Sigma>1(fresh_inst \<Sigma>1 \<mapsto> embed_real_law (L k))"
      by (auto simp: denote_ir_op_def Let_def split: if_splits)
    from fr2_of[OF fr1] IRDist have fr2: "DistIR.fresh_ssa ssa2 slots2 dst" by simp
    let ?v2 = "VScalar (SRV (proj_inst (fresh_inst \<Sigma>2)))"
    let ?ssa2' = "ssa2(dst \<mapsto> ?v2)"
    let ?\<Sigma>2' = "\<Sigma>2(fresh_inst \<Sigma>2 \<mapsto> embed_real_law (L k))"
    from fr2 isk IRDist have op2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) op = Some (?ssa2', slots2, ?\<Sigma>2')"
      by (simp add: denote_ir_op_def Let_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 op2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) ?\<Sigma>2'" by blast
    from IRDist rep have st'_eq: "st' = st\<lparr> rp_defs_rev := op # rp_defs_rev st, rp_out_rev := op # rp_out_rev st \<rparr>"
      by (simp add: replay_ir_op_def Let_def)
    let ?stmt = "SAssign (ssa_vname dst) (EDist (L k))"
    from isk have ds1: "denote_s ?\<eta>1 \<Sigma>1 ?stmt = Some (?\<eta>1(ssa_vname dst \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>1)))), \<Sigma>1')"
      and ds2: "denote_s ?\<eta>2 \<Sigma>2 ?stmt = Some (?\<eta>2(ssa_vname dst \<mapsto> ?v2), ?\<Sigma>2')"
      using out1(3) by (simp_all add: Let_def)
    from A4_stmt_abstraction(2)[OF wf1 wf_r2 eq ds1 ds2]
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>1)))), \<Sigma>1') \<approx>
               (?\<eta>2(ssa_vname dst \<mapsto> ?v2), ?\<Sigma>2')" by blast
    from fr1 fr2 id_out have dn1: "dst \<notin> dom ssa1" and dn2: "dst \<notin> dom ssa2" and idd: "?\<sigma> dst = dst"
      by (auto simp: DistIR.fresh_ssa_def)
    from lift_ir_env_replay_upd[OF dn1 dn2 im2 idd, of "VScalar (SRV (proj_inst (fresh_inst \<Sigma>1)))" ?v2 slots2]
         out1 st'_eq eq1
    have eq': "(lift_ir_env ssa1' slots1', \<Sigma>1') \<approx>
               (lift_ir_env (replay_ssa_env ssa1' ?ssa2' (rp_subst st')) slots2, ?\<Sigma>2')"
      by simp
    from defs_ok_step_ir_op[OF wfl defs op2 _ defs_dom wf2] IRDist st'_eq
    have defs': "defs_ok L ?ssa2' ?\<Sigma>2' (rp_defs_rev st')" by simp
    have defs_dom': "\<forall>x \<in> set (map (the \<circ> op_dst) (rp_defs_rev st')). x \<in> dom ?ssa2'"
      using defs_dom st'_eq IRDist by auto
    have im2': "\<forall>x \<in> dom ssa1'. rp_subst st' x \<in> dom ?ssa2'"
      using im2 idd out1 st'_eq by auto
    have id_out': "\<forall>x. x \<notin> dom ssa1' \<longrightarrow> rp_subst st' x = x"
      using id_out out1 st'_eq by auto
    have fr_nxt': "\<forall>k \<ge> rp_next st'. mk_fresh_ssa pfx k \<notin> dom ?ssa2' \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      using fr_nxt pfx_fresh IRDist st'_eq by auto
    have dom2_sub': "\<forall>x \<in> dom ?ssa2'. x \<in> dom ssa1' \<or> (\<exists>k < rp_next st'. x = mk_fresh_ssa pfx k)"
      using dom2_sub out1 st'_eq by auto
    have fr_1': "\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1' \<and> mk_fresh_ssa pfx k \<notin> dom slots1'"
      using fr_1 out1 pfx_fresh IRDist by auto
    from wf1' wf2' eq' dops op2 denote_ir_ops_append defs' defs_dom' sc out1 im2' id_out'
         fr_nxt' dom2_sub' fr_1' st'_eq IRDist
    show ?thesis
      unfolding replay_inv_def
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ ?\<Sigma>2']) auto
  next
    case (IROp dst bop lhs rhs res_\<tau>)
    with denote_ir_op_op_inv[OF op1[unfolded IROp]] obtain v11 v21 w1 where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and
      hl1: "ssa1 lhs = Some v11" and hr1: "ssa1 rhs = Some v21" and
      nvv1: "\<not> (bop = Mul \<and> is_vec_val v11 \<and> is_vec_val v21)" and
      opv1: "op_val v11 bop v21 = Some w1" and
      vt1: "val_has_type \<Sigma>1 w1 res_\<tau>" and
      out1: "ssa1' = ssa1(dst \<mapsto> w1)" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1" by blast
    from fr2_of[OF fr1] IROp have fr2: "DistIR.fresh_ssa ssa2 slots2 dst" by simp
    have h11: "?\<eta>1 (ssa_vname lhs) = Some v11" and h21: "?\<eta>1 (ssa_vname rhs) = Some v21"
      using hl1 hr1 by simp_all
    from fun_cong[OF sh_eq, of "ssa_vname lhs"] h11 hl1
    obtain v12 where hl2_r: "?r2 lhs = Some v12" and h12: "?\<eta>2 (ssa_vname lhs) = Some v12"
      and shv1: "shape_val v11 = shape_val v12" by (cases "?r2 lhs") (auto simp: shape_env_def)
    from fun_cong[OF sh_eq, of "ssa_vname rhs"] h21 hr1
    obtain v22 where hr2_r: "?r2 rhs = Some v22" and h22: "?\<eta>2 (ssa_vname rhs) = Some v22"
      and shv2: "shape_val v21 = shape_val v22" by (cases "?r2 rhs") (auto simp: shape_env_def)
    from hl1 hl2_r have hl2: "ssa2 (?\<sigma> lhs) = Some v12"
      by (simp add: replay_ssa_env_def split: if_splits)
    from hr1 hr2_r have hr2: "ssa2 (?\<sigma> rhs) = Some v22"
      by (simp add: replay_ssa_env_def split: if_splits)
    from shv1 shv2 nvv1 have nvv2: "\<not> (bop = Mul \<and> is_vec_val v12 \<and> is_vec_val v22)"
      by (cases v11; cases v12; cases v21; cases v22) auto
    from fr1 have nmem: "ssa_vname dst \<notin> dom ?\<eta>1"
      by (auto simp: DistIR.fresh_ssa_def domIff)
    from A3_op_val_computing(1)[OF wf1 wf_r2 eq h11 h12 h21 h22 nmem, of bop] opv1
    obtain w2 where opv2: "op_val v12 bop v22 = Some w2" by auto
    from A3_op_val_computing(2)[OF wf1 wf_r2 eq h11 h12 h21 h22 nmem opv1 opv2]
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> w1), \<Sigma>1) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> w2), \<Sigma>2)"
      and wfa1: "wf_state (?\<eta>1(ssa_vname dst \<mapsto> w1)) \<Sigma>1"
      and wfa2: "wf_state (?\<eta>2(ssa_vname dst \<mapsto> w2)) \<Sigma>2" by blast+
    from obs_equiv_val_has_type_fwd[OF wfa1 wfa2 eq1, of "ssa_vname dst" w1 w2 res_\<tau>] vt1
    have vt2: "val_has_type \<Sigma>2 w2 res_\<tau>" by simp
    let ?op' = "IROp dst bop (?\<sigma> lhs) (?\<sigma> rhs) res_\<tau>"
    let ?ssa2' = "ssa2(dst \<mapsto> w2)"
    from fr2 hl2 hr2 nvv2 opv2 vt2 have op2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) ?op' = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 op2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" by blast
    from IROp rep have st'_eq: "st' = st\<lparr> rp_defs_rev := ?op' # rp_defs_rev st, rp_out_rev := ?op' # rp_out_rev st \<rparr>"
      by (simp add: replay_ir_op_def Let_def)
    from fr1 fr2 id_out have dn1: "dst \<notin> dom ssa1" and dn2: "dst \<notin> dom ssa2" and idd: "?\<sigma> dst = dst"
      by (auto simp: DistIR.fresh_ssa_def)
    from lift_ir_env_replay_upd[OF dn1 dn2 im2 idd, of w1 w2 slots2] out1 st'_eq eq1
    have eq': "(lift_ir_env ssa1' slots1', \<Sigma>1') \<approx>
               (lift_ir_env (replay_ssa_env ssa1' ?ssa2' (rp_subst st')) slots2, \<Sigma>2)"
      by simp
    from defs_ok_step_ir_op[OF wfl defs op2 _ defs_dom wf2] st'_eq
    have defs': "defs_ok L ?ssa2' \<Sigma>2 (rp_defs_rev st')" by simp
    have defs_dom': "\<forall>x \<in> set (map (the \<circ> op_dst) (rp_defs_rev st')). x \<in> dom ?ssa2'"
      using defs_dom st'_eq by auto
    have im2': "\<forall>x \<in> dom ssa1'. rp_subst st' x \<in> dom ?ssa2'"
      using im2 idd out1 st'_eq by auto
    have id_out': "\<forall>x. x \<notin> dom ssa1' \<longrightarrow> rp_subst st' x = x"
      using id_out out1 st'_eq by auto
    have fr_nxt': "\<forall>k \<ge> rp_next st'. mk_fresh_ssa pfx k \<notin> dom ?ssa2' \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      using fr_nxt pfx_fresh IROp st'_eq by auto
    have dom2_sub': "\<forall>x \<in> dom ?ssa2'. x \<in> dom ssa1' \<or> (\<exists>k < rp_next st'. x = mk_fresh_ssa pfx k)"
      using dom2_sub out1 st'_eq by auto
    have fr_1': "\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1' \<and> mk_fresh_ssa pfx k \<notin> dom slots1'"
      using fr_1 out1 pfx_fresh IROp by auto
    from wf1' wf2' eq' dops op2 denote_ir_ops_append defs' defs_dom' sc out1 im2' id_out'
         fr_nxt' dom2_sub' fr_1' st'_eq
    show ?thesis
      unfolding replay_inv_def
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2]) auto
  next
    case (IRDot dst lhs rhs res_\<tau>)
    with denote_ir_op_dot_inv[OF op1[unfolded IRDot]] obtain xs1 ys1 w1 where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and
      hl1: "ssa1 lhs = Some (VVec xs1)" and hr1: "ssa1 rhs = Some (VVec ys1)" and
      opv1: "op_val (VVec xs1) Mul (VVec ys1) = Some w1" and
      vt1: "val_has_type \<Sigma>1 w1 res_\<tau>" and
      out1: "ssa1' = ssa1(dst \<mapsto> w1)" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1" by blast
    from fr2_of[OF fr1] IRDot have fr2: "DistIR.fresh_ssa ssa2 slots2 dst" by simp
    have h11: "?\<eta>1 (ssa_vname lhs) = Some (VVec xs1)" and h21: "?\<eta>1 (ssa_vname rhs) = Some (VVec ys1)"
      using hl1 hr1 by simp_all
    from fun_cong[OF sh_eq, of "ssa_vname lhs"] h11 hl1
    obtain v12 where hl2_r: "?r2 lhs = Some v12" and h12: "?\<eta>2 (ssa_vname lhs) = Some v12"
      and shv1: "shape_val (VVec xs1) = shape_val v12" by (cases "?r2 lhs") (auto simp: shape_env_def)
    from shv1 obtain xs2 where v12_eq: "v12 = VVec xs2" by (cases v12) auto
    from fun_cong[OF sh_eq, of "ssa_vname rhs"] h21 hr1
    obtain v22 where hr2_r: "?r2 rhs = Some v22" and h22: "?\<eta>2 (ssa_vname rhs) = Some v22"
      and shv2: "shape_val (VVec ys1) = shape_val v22" by (cases "?r2 rhs") (auto simp: shape_env_def)
    from shv2 obtain ys2 where v22_eq: "v22 = VVec ys2" by (cases v22) auto
    from hl1 hl2_r v12_eq have hl2: "ssa2 (?\<sigma> lhs) = Some (VVec xs2)"
      by (simp add: replay_ssa_env_def split: if_splits)
    from hr1 hr2_r v22_eq have hr2: "ssa2 (?\<sigma> rhs) = Some (VVec ys2)"
      by (simp add: replay_ssa_env_def split: if_splits)
    from fr1 have nmem: "ssa_vname dst \<notin> dom ?\<eta>1"
      by (auto simp: DistIR.fresh_ssa_def domIff)
    from A3_op_val_computing(1)[OF wf1 wf_r2 eq h11 h12 h21 h22 nmem, of Mul] opv1 v12_eq v22_eq
    obtain w2 where opv2: "op_val (VVec xs2) Mul (VVec ys2) = Some w2" by auto
    from A3_op_val_computing(2)[OF wf1 wf_r2 eq h11 h12 h21 h22 nmem opv1 opv2[folded v12_eq v22_eq]]
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> w1), \<Sigma>1) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> w2), \<Sigma>2)"
      and wfa1: "wf_state (?\<eta>1(ssa_vname dst \<mapsto> w1)) \<Sigma>1"
      and wfa2: "wf_state (?\<eta>2(ssa_vname dst \<mapsto> w2)) \<Sigma>2" by blast+
    from obs_equiv_val_has_type_fwd[OF wfa1 wfa2 eq1, of "ssa_vname dst" w1 w2 res_\<tau>] vt1
    have vt2: "val_has_type \<Sigma>2 w2 res_\<tau>" by simp
    let ?op' = "IRDot dst (?\<sigma> lhs) (?\<sigma> rhs) res_\<tau>"
    let ?ssa2' = "ssa2(dst \<mapsto> w2)"
    from fr2 hl2 hr2 opv2 vt2 have op2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) ?op' = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 op2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" by blast
    from IRDot rep have st'_eq: "st' = st\<lparr> rp_defs_rev := ?op' # rp_defs_rev st, rp_out_rev := ?op' # rp_out_rev st \<rparr>"
      by (simp add: replay_ir_op_def Let_def)
    from fr1 fr2 id_out have dn1: "dst \<notin> dom ssa1" and dn2: "dst \<notin> dom ssa2" and idd: "?\<sigma> dst = dst"
      by (auto simp: DistIR.fresh_ssa_def)
    from lift_ir_env_replay_upd[OF dn1 dn2 im2 idd, of w1 w2 slots2] out1 st'_eq eq1
    have eq': "(lift_ir_env ssa1' slots1', \<Sigma>1') \<approx>
               (lift_ir_env (replay_ssa_env ssa1' ?ssa2' (rp_subst st')) slots2, \<Sigma>2)"
      by simp
    from defs_ok_step_ir_op[OF wfl defs op2 _ defs_dom wf2] st'_eq
    have defs': "defs_ok L ?ssa2' \<Sigma>2 (rp_defs_rev st')" by simp
    have defs_dom': "\<forall>x \<in> set (map (the \<circ> op_dst) (rp_defs_rev st')). x \<in> dom ?ssa2'"
      using defs_dom st'_eq by auto
    have im2': "\<forall>x \<in> dom ssa1'. rp_subst st' x \<in> dom ?ssa2'"
      using im2 idd out1 st'_eq by auto
    have id_out': "\<forall>x. x \<notin> dom ssa1' \<longrightarrow> rp_subst st' x = x"
      using id_out out1 st'_eq by auto
    have fr_nxt': "\<forall>k \<ge> rp_next st'. mk_fresh_ssa pfx k \<notin> dom ?ssa2' \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      using fr_nxt pfx_fresh IRDot st'_eq by auto
    have dom2_sub': "\<forall>x \<in> dom ?ssa2'. x \<in> dom ssa1' \<or> (\<exists>k < rp_next st'. x = mk_fresh_ssa pfx k)"
      using dom2_sub out1 st'_eq by auto
    have fr_1': "\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1' \<and> mk_fresh_ssa pfx k \<notin> dom slots1'"
      using fr_1 out1 pfx_fresh IRDot by auto
    from wf1' wf2' eq' dops op2 denote_ir_ops_append defs' defs_dom' sc out1 im2' id_out'
         fr_nxt' dom2_sub' fr_1' st'_eq
    show ?thesis
      unfolding replay_inv_def
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2]) auto
  next
    case (IRVec dst elems res_\<tau>)
    with denote_ir_op_vec_inv[OF op1[unfolded IRVec]] obtain as1 where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and ne: "elems \<noteq> []" and
      lk1: "lookup_scalars ssa1 elems = Some as1" and
      vt1: "val_has_type \<Sigma>1 (VVec as1) res_\<tau>" and
      out1: "ssa1' = ssa1(dst \<mapsto> VVec as1)" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1" by blast
    from fr2_of[OF fr1] IRVec have fr2: "DistIR.fresh_ssa ssa2 slots2 dst" by simp
    let ?stmt = "SAssign (ssa_vname dst) (EVec (map (\<lambda>e. EVar (ssa_vname e)) elems))"
    have lk1': "lookup_scalars (\<lambda>k. ?\<eta>1 (ssa_vname k)) elems = Some as1"
      using lk1 by (induction elems arbitrary: as1) (auto split: option.splits val.splits)
    from ne lk1' have ds1: "denote_s ?\<eta>1 \<Sigma>1 ?stmt = Some (?\<eta>1(ssa_vname dst \<mapsto> VVec as1), \<Sigma>1)"
      by (simp add: denote_e_list_vars)
    from A4_stmt_abstraction(1)[OF wf1 wf_r2 eq, of ?stmt] ds1
    obtain \<eta>2' \<Sigma>2_tmp where ds2: "denote_s ?\<eta>2 \<Sigma>2 ?stmt = Some (\<eta>2', \<Sigma>2_tmp)" by auto
    from ds2 ne obtain as2 where
      lk2': "lookup_scalars (\<lambda>k. ?\<eta>2 (ssa_vname k)) elems = Some as2" and
      e2': "\<eta>2' = ?\<eta>2(ssa_vname dst \<mapsto> VVec as2)" and s2': "\<Sigma>2_tmp = \<Sigma>2"
      by (auto simp: denote_e_list_vars split: if_splits option.splits prod.splits)
    have el_dom: "\<forall>e \<in> set elems. e \<in> dom ssa1"
      using lk1 by (induction elems arbitrary: as1) (auto simp: domIff split: option.splits val.splits)
    have lk2: "lookup_scalars ssa2 (map ?\<sigma> elems) = Some as2"
      using lk2' el_dom
      by (induction elems arbitrary: as2)
         (auto simp: lift_ir_env_def replay_ssa_env_def ssa_vname_def domIff split: option.splits val.splits if_splits)
    from A4_stmt_abstraction(2)[OF wf1 wf_r2 eq ds1 ds2] e2' s2'
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> VVec as1), \<Sigma>1) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> VVec as2), \<Sigma>2)"
      and wfa1: "wf_state (?\<eta>1(ssa_vname dst \<mapsto> VVec as1)) \<Sigma>1"
      and wfa2: "wf_state (?\<eta>2(ssa_vname dst \<mapsto> VVec as2)) \<Sigma>2" by blast+
    from obs_equiv_val_has_type_fwd[OF wfa1 wfa2 eq1, of "ssa_vname dst" "VVec as1" "VVec as2" res_\<tau>] vt1
    have vt2: "val_has_type \<Sigma>2 (VVec as2) res_\<tau>" by simp
    let ?op' = "IRVec dst (map ?\<sigma> elems) res_\<tau>"
    let ?ssa2' = "ssa2(dst \<mapsto> VVec as2)"
    from fr2 ne lk2 vt2 have op2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) ?op' = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 op2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" by blast
    from IRVec rep have st'_eq: "st' = st\<lparr> rp_defs_rev := ?op' # rp_defs_rev st, rp_out_rev := ?op' # rp_out_rev st \<rparr>"
      by (simp add: replay_ir_op_def Let_def)
    from fr1 fr2 id_out have dn1: "dst \<notin> dom ssa1" and dn2: "dst \<notin> dom ssa2" and idd: "?\<sigma> dst = dst"
      by (auto simp: DistIR.fresh_ssa_def)
    from lift_ir_env_replay_upd[OF dn1 dn2 im2 idd, of "VVec as1" "VVec as2" slots2] out1 st'_eq eq1
    have eq': "(lift_ir_env ssa1' slots1', \<Sigma>1') \<approx>
               (lift_ir_env (replay_ssa_env ssa1' ?ssa2' (rp_subst st')) slots2, \<Sigma>2)"
      by simp
    from defs_ok_step_ir_op[OF wfl defs op2 _ defs_dom wf2] st'_eq
    have defs': "defs_ok L ?ssa2' \<Sigma>2 (rp_defs_rev st')" by simp
    have defs_dom': "\<forall>x \<in> set (map (the \<circ> op_dst) (rp_defs_rev st')). x \<in> dom ?ssa2'"
      using defs_dom st'_eq by auto
    have im2': "\<forall>x \<in> dom ssa1'. rp_subst st' x \<in> dom ?ssa2'"
      using im2 idd out1 st'_eq by auto
    have id_out': "\<forall>x. x \<notin> dom ssa1' \<longrightarrow> rp_subst st' x = x"
      using id_out out1 st'_eq by auto
    have fr_nxt': "\<forall>k \<ge> rp_next st'. mk_fresh_ssa pfx k \<notin> dom ?ssa2' \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      using fr_nxt pfx_fresh IRVec st'_eq by auto
    have dom2_sub': "\<forall>x \<in> dom ?ssa2'. x \<in> dom ssa1' \<or> (\<exists>k < rp_next st'. x = mk_fresh_ssa pfx k)"
      using dom2_sub out1 st'_eq by auto
    have fr_1': "\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1' \<and> mk_fresh_ssa pfx k \<notin> dom slots1'"
      using fr_1 out1 pfx_fresh IRVec by auto
    from wf1' wf2' eq' dops op2 denote_ir_ops_append defs' defs_dom' sc out1 im2' id_out'
         fr_nxt' dom2_sub' fr_1' st'_eq
    show ?thesis
      unfolding replay_inv_def
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2]) auto
  next
    case (IRExtract dst v_ssa idx res_\<tau>)
    with denote_ir_op_extract_inv[OF op1[unfolded IRExtract]] obtain vs1 where
      fr1: "DistIR.fresh_ssa ssa1 slots1 dst" and
      hv1: "ssa1 v_ssa = Some (VVec vs1)" and
      idx1: "idx < length vs1" and
      vt1: "val_has_type \<Sigma>1 (VScalar (vs1 ! idx)) res_\<tau>" and
      out1: "ssa1' = ssa1(dst \<mapsto> VScalar (vs1 ! idx))" "slots1' = slots1" "\<Sigma>1' = \<Sigma>1" by blast
    from fr2_of[OF fr1] IRExtract have fr2: "DistIR.fresh_ssa ssa2 slots2 dst" by simp
    have h1v: "?\<eta>1 (ssa_vname v_ssa) = Some (VVec vs1)" using hv1 by simp
    from fun_cong[OF sh_eq, of "ssa_vname v_ssa"] h1v hv1
    obtain vv2 where hv2_r: "?r2 v_ssa = Some vv2" and h2v: "?\<eta>2 (ssa_vname v_ssa) = Some vv2"
      and shv: "shape_val (VVec vs1) = shape_val vv2" by (cases "?r2 v_ssa") (auto simp: shape_env_def)
    from shv obtain vs2 where vv2_eq: "vv2 = VVec vs2" and len_eq: "length vs1 = length vs2"
      by (cases vv2) (auto dest: map_eq_imp_length_eq)
    from hv1 hv2_r vv2_eq have hv2: "ssa2 (?\<sigma> v_ssa) = Some (VVec vs2)"
      by (simp add: replay_ssa_env_def split: if_splits)
    from idx1 len_eq have idx2: "idx < length vs2" by simp
    from fr1 have nmem: "ssa_vname dst \<notin> dom ?\<eta>1"
      by (auto simp: DistIR.fresh_ssa_def domIff)
    from obs_equiv_extract_vec[OF wf1 wf_r2 eq h1v h2v[unfolded vv2_eq] idx1 nmem] len_eq
    have eq1: "(?\<eta>1(ssa_vname dst \<mapsto> VScalar (vs1 ! idx)), \<Sigma>1) \<approx>
               (?\<eta>2(ssa_vname dst \<mapsto> VScalar (vs2 ! idx)), \<Sigma>2)"
      and wfa1: "wf_state (?\<eta>1(ssa_vname dst \<mapsto> VScalar (vs1 ! idx))) \<Sigma>1"
      and wfa2: "wf_state (?\<eta>2(ssa_vname dst \<mapsto> VScalar (vs2 ! idx))) \<Sigma>2" by simp_all
    from obs_equiv_val_has_type_fwd[OF wfa1 wfa2 eq1, of "ssa_vname dst" "VScalar (vs1 ! idx)" "VScalar (vs2 ! idx)" res_\<tau>] vt1
    have vt2: "val_has_type \<Sigma>2 (VScalar (vs2 ! idx)) res_\<tau>" by simp
    let ?op' = "IRExtract dst (?\<sigma> v_ssa) idx res_\<tau>"
    let ?ssa2' = "ssa2(dst \<mapsto> VScalar (vs2 ! idx))"
    from fr2 hv2 idx2 vt2 have op2: "denote_ir_op L (ssa2, slots2, \<Sigma>2) ?op' = Some (?ssa2', slots2, \<Sigma>2)"
      by (simp add: denote_ir_op_def)
    from denote_ir_op_preserves_wf[OF wfl wf2 op2]
    have wf2': "wf_state (lift_ir_env ?ssa2' slots2) \<Sigma>2" by blast
    from IRExtract rep have st'_eq: "st' = st\<lparr> rp_defs_rev := ?op' # rp_defs_rev st, rp_out_rev := ?op' # rp_out_rev st \<rparr>"
      by (simp add: replay_ir_op_def Let_def)
    from fr1 fr2 id_out have dn1: "dst \<notin> dom ssa1" and dn2: "dst \<notin> dom ssa2" and idd: "?\<sigma> dst = dst"
      by (auto simp: DistIR.fresh_ssa_def)
    from lift_ir_env_replay_upd[OF dn1 dn2 im2 idd, of "VScalar (vs1 ! idx)" "VScalar (vs2 ! idx)" slots2]
         out1 st'_eq eq1
    have eq': "(lift_ir_env ssa1' slots1', \<Sigma>1') \<approx>
               (lift_ir_env (replay_ssa_env ssa1' ?ssa2' (rp_subst st')) slots2, \<Sigma>2)"
      by simp
    from defs_ok_step_ir_op[OF wfl defs op2 _ defs_dom wf2] st'_eq
    have defs': "defs_ok L ?ssa2' \<Sigma>2 (rp_defs_rev st')" by simp
    have defs_dom': "\<forall>x \<in> set (map (the \<circ> op_dst) (rp_defs_rev st')). x \<in> dom ?ssa2'"
      using defs_dom st'_eq by auto
    have im2': "\<forall>x \<in> dom ssa1'. rp_subst st' x \<in> dom ?ssa2'"
      using im2 idd out1 st'_eq by auto
    have id_out': "\<forall>x. x \<notin> dom ssa1' \<longrightarrow> rp_subst st' x = x"
      using id_out out1 st'_eq by auto
    have fr_nxt': "\<forall>k \<ge> rp_next st'. mk_fresh_ssa pfx k \<notin> dom ?ssa2' \<and> mk_fresh_ssa pfx k \<notin> dom slots2"
      using fr_nxt pfx_fresh IRExtract st'_eq by auto
    have dom2_sub': "\<forall>x \<in> dom ?ssa2'. x \<in> dom ssa1' \<or> (\<exists>k < rp_next st'. x = mk_fresh_ssa pfx k)"
      using dom2_sub out1 st'_eq by auto
    have fr_1': "\<forall>k. mk_fresh_ssa pfx k \<notin> dom ssa1' \<and> mk_fresh_ssa pfx k \<notin> dom slots1'"
      using fr_1 out1 pfx_fresh IRExtract by auto
    from wf1' wf2' eq' dops op2 denote_ir_ops_append defs' defs_dom' sc out1 im2' id_out'
         fr_nxt' dom2_sub' fr_1' st'_eq
    show ?thesis
      unfolding replay_inv_def
      by (intro exI[of _ ?ssa2'] exI[of _ slots2] exI[of _ \<Sigma>2]) auto
  qed
qed

lemma replay_ir_ops_sound:
  assumes wfl: "wf_law_env L"
  shows "\<forall>op \<in> set ops. \<forall>k. mk_fresh_ssa pfx k \<notin> set (op_all_names op) \<Longrightarrow>
         replay_inv L pfx ssa1 slots1 \<Sigma>1 st ssa2 slots2 \<Sigma>2 \<Longrightarrow>
         denote_ir_ops L (ssa1, slots1, \<Sigma>1) ops = Some (ssa1', slots1', \<Sigma>1') \<Longrightarrow>
         replay_ir_ops pfx ops st = Inr st' \<Longrightarrow>
         \<exists>ssa2' slots2' \<Sigma>2'.
           replay_inv L pfx ssa1' slots1' \<Sigma>1' st' ssa2' slots2' \<Sigma>2'"
proof (induction ops arbitrary: ssa1 slots1 \<Sigma>1 st ssa2 slots2 \<Sigma>2)
  case Nil
  then show ?case by auto
next
  case (Cons op ops')
  from Cons.prems(1) have fr_op: "\<forall>k. mk_fresh_ssa pfx k \<notin> set (op_all_names op)"
    and fr_rest: "\<forall>q \<in> set ops'. \<forall>k. mk_fresh_ssa pfx k \<notin> set (op_all_names q)" by simp_all
  from Cons.prems(3) obtain ssa1_m slots1_m \<Sigma>1_m where
    op1: "denote_ir_op L (ssa1, slots1, \<Sigma>1) op = Some (ssa1_m, slots1_m, \<Sigma>1_m)" and
    rest1: "denote_ir_ops L (ssa1_m, slots1_m, \<Sigma>1_m) ops' = Some (ssa1', slots1', \<Sigma>1')"
    by (auto split: option.splits prod.splits)
  from Cons.prems(4) obtain st_m where
    rep1: "replay_ir_op pfx op st = Inr st_m" and
    rep_rest: "replay_ir_ops pfx ops' st_m = Inr st'"
    by (auto split: sum.splits)
  from replay_ir_op_sound[OF wfl fr_op Cons.prems(2) op1 rep1]
  obtain ssa2_m slots2_m \<Sigma>2_m where
    inv_m: "replay_inv L pfx ssa1_m slots1_m \<Sigma>1_m st_m ssa2_m slots2_m \<Sigma>2_m" by blast
  from Cons.IH[OF fr_rest inv_m rest1 rep_rest] show ?case .
qed

lemma replay_ir_prog_correct:
  assumes wfl: "wf_law_env L"
    and ok: "denote_ir L ir = Some \<mu>"
    and rep: "replay_ir_prog ir = Inr ir'"
  shows "denote_ir L ir' = Some \<mu>"
proof -
  obtain ops ret_ssa ret_\<tau> where ir_eq: "ir = IRProg ops ret_ssa ret_\<tau>" by (cases ir) auto
  let ?pfx = "fresh_prefix_for ir"
  from rep ir_eq obtain st' where
    reps: "replay_ir_ops ?pfx ops replay_init = Inr st'" and
    ir'_eq: "ir' = IRProg (rev (rp_out_rev st')) (rp_subst st' ret_ssa) ret_\<tau>"
    by (auto simp: replay_ir_prog_def Let_def split: sum.splits)
  from ok ir_eq obtain ssa1 slots1 \<Sigma>1 a1 where
    dops1: "denote_ir_ops L (Map.empty, Map.empty, Map.empty) ops = Some (ssa1, slots1, \<Sigma>1)" and
    hr1: "ssa1 ret_ssa = Some (VScalar a1)" and
    sc_ret: "is_scalar_ty ret_\<tau>" and
    vt1: "val_has_type \<Sigma>1 (VScalar a1) ret_\<tau>" and
    mu_eq: "\<mu> = out_law \<Sigma>1 a1"
    by (auto simp: denote_ir_def split: option.splits prod.splits val.splits if_splits)
  have r0: "replay_ssa_env Map.empty Map.empty id = Map.empty"
    by (intro ext) (simp add: replay_ssa_env_def)
  have inv0: "replay_inv L ?pfx Map.empty Map.empty Map.empty replay_init Map.empty Map.empty Map.empty"
    by (simp add: replay_inv_def wf_state_def obs_equiv_def replay_init_def slots_compat_def r0)
  have fr_ops: "\<forall>op \<in> set ops. \<forall>k. mk_fresh_ssa ?pfx k \<notin> set (op_all_names op)"
    using mk_fresh_ssa_notin_prog[where ir=ir] ir_eq by (auto simp: prog_all_names_def)
  from replay_ir_ops_sound[OF wfl fr_ops inv0 dops1 reps]
  obtain ssa2 slots2 \<Sigma>2 where inv': "replay_inv L ?pfx ssa1 slots1 \<Sigma>1 st' ssa2 slots2 \<Sigma>2" by blast
  from inv' have
    wf1: "wf_state (lift_ir_env ssa1 slots1) \<Sigma>1" and
    wf2: "wf_state (lift_ir_env ssa2 slots2) \<Sigma>2" and
    eq': "(lift_ir_env ssa1 slots1, \<Sigma>1) \<approx>
          (lift_ir_env (replay_ssa_env ssa1 ssa2 (rp_subst st')) slots2, \<Sigma>2)" and
    dops2: "denote_ir_ops L (Map.empty, Map.empty, Map.empty) (rev (rp_out_rev st')) = Some (ssa2, slots2, \<Sigma>2)"
    unfolding replay_inv_def by blast+
  from wf_state_replay_ssa_env[OF wf1 wf2]
  have wf_r2: "wf_state (lift_ir_env (replay_ssa_env ssa1 ssa2 (rp_subst st')) slots2) \<Sigma>2" .
  have h1r: "lift_ir_env ssa1 slots1 (ssa_vname ret_ssa) = Some (VScalar a1)" using hr1 by simp
  from eq' have sh_eq: "shape_env (lift_ir_env ssa1 slots1) =
                       shape_env (lift_ir_env (replay_ssa_env ssa1 ssa2 (rp_subst st')) slots2)"
    by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of "ssa_vname ret_ssa"] h1r hr1
  obtain v2 where hr2_r: "replay_ssa_env ssa1 ssa2 (rp_subst st') ret_ssa = Some v2"
    and h2r: "lift_ir_env (replay_ssa_env ssa1 ssa2 (rp_subst st')) slots2 (ssa_vname ret_ssa) = Some v2"
    and shv: "shape_val (VScalar a1) = shape_val v2"
    by (cases "replay_ssa_env ssa1 ssa2 (rp_subst st') ret_ssa") (auto simp: shape_env_def)
  from shv obtain a2 where v2_eq: "v2 = VScalar a2" and sha: "shape_scalar a1 = shape_scalar a2"
    by (cases v2) auto
  from hr1 hr2_r v2_eq have hr2: "ssa2 (rp_subst st' ret_ssa) = Some (VScalar a2)"
    by (simp add: replay_ssa_env_def split: if_splits)
  from obs_equiv_val_has_type_fwd[OF wf1 wf_r2 eq' h1r h2r[unfolded v2_eq] vt1]
  have vt2: "val_has_type \<Sigma>2 (VScalar a2) ret_\<tau>" .
  have out_eq: "out_law \<Sigma>2 a2 = out_law \<Sigma>1 a1"
  proof (cases a1)
    case (SReal r)
    with sha have "a2 = SReal r" by (cases a2) simp_all
    with SReal show ?thesis by simp
  next
    case (SRV X1)
    with sha obtain X2 where a2_eq: "a2 = SRV X2" by (cases a2) simp_all
    from out_law_eq_of_obs_equiv[OF wf1 wf_r2 eq' h1r[unfolded SRV] h2r[unfolded v2_eq a2_eq]]
         SRV a2_eq show ?thesis by simp
  qed
  from ir'_eq dops2 hr2 sc_ret vt2 out_eq mu_eq
  show ?thesis by (simp add: denote_ir_def)
qed

theorem resolve_ir_instances_correct:
  "\<forall>ir ir' L. wf_law_env L \<longrightarrow> denote_ir L ir = Some \<mu> \<longrightarrow>
              resolve_ir_instances ir = Inr ir' \<longrightarrow> denote_ir L ir' = Some \<mu>"
proof (intro allI impI)
  fix ir ir' L
  assume wfl: "wf_law_env L" and ok: "denote_ir L ir = Some \<mu>" and res: "resolve_ir_instances ir = Inr ir'"
  from res obtain ir1 where rep: "replay_ir_prog ir = Inr ir1" and dce: "ir' = dce_ir_prog ir1"
    by (auto simp: resolve_ir_instances_def split: sum.splits)
  from replay_ir_prog_correct[OF wfl ok rep] have ok1: "denote_ir L ir1 = Some \<mu>" .
  from dce_ir_prog_correct[OF wfl ok1] dce show "denote_ir L ir' = Some \<mu>" by simp
qed

end
