theory SymEvalIR
  imports SymEvalAST
begin

section \<open>Symbolic Value-Dist IR Evaluator and State Equivalence\<close>

text \<open>
  Symbolic evaluator for Value-Dist IR (\<open>sym_eval_ir_op\<close>, \<open>sym_eval_ir_ops\<close>,
  \<open>sym_eval_ir\<close>) and observational-equivalence soundness (\<open>sym_eval_ir_sound\<close>).

  To reuse Model B's single \<open>val_env\<close> namespace without aliasing between SSA
  values and \<open>memref.alloca\<close> slots, \<open>ssa_vname\<close> and \<open>slot_vname\<close> tag SSA and
  slot identifiers with disjoint \<open>''V''\<close> and \<open>''S''\<close> prefixes via
  \<open>lift_ir_env\<close> and \<open>lift_sym_ir\<close>.
\<close>

type_synonym sym_slot_env = "ssa \<Rightarrow> (ty \<times> sym_val option) option"
type_synonym sym_ir_state = "sym_env \<times> sym_slot_env \<times> string list"

fun sym_lookup_scalars :: "sym_env \<Rightarrow> ssa list \<Rightarrow> (scalar_ty list \<times> sym_scalar list) option" where
  "sym_lookup_scalars _ [] = Some ([], [])"
| "sym_lookup_scalars ssa (x # xs) =
    (case ssa x of
       Some (TScalar \<alpha>, SymScalar s) \<Rightarrow>
         map_option (\<lambda>(\<alpha>s, ss). (\<alpha> # \<alpha>s, s # ss)) (sym_lookup_scalars ssa xs)
     | _ \<Rightarrow> None)"

definition sym_eval_ir_op :: "sym_ir_state \<Rightarrow> ir_op \<Rightarrow> sym_ir_state option" where
  "sym_eval_ir_op st op = (let (ssa, slots, laws) = st in
    case op of
      IRAlloca slot \<tau> \<Rightarrow>
        if fresh_ssa ssa slots slot \<and> wf_ty \<tau>
        then Some (ssa, slots(slot \<mapsto> (\<tau>, None)), laws)
        else None
    | IRStore v_ssa slot \<Rightarrow>
        (case (ssa v_ssa, slots slot) of
           (Some (\<tau>v, sv), Some (\<tau>, _)) \<Rightarrow>
             if \<tau>v = \<tau>
             then Some (ssa, slots(slot \<mapsto> (\<tau>, Some sv)), laws)
             else None
         | _ \<Rightarrow> None)
    | IRLoad dst slot \<tau> \<Rightarrow>
        if fresh_ssa ssa slots dst
        then (case slots slot of
                Some (\<tau>', Some sv) \<Rightarrow>
                  if \<tau>' = \<tau>
                  then Some (ssa(dst \<mapsto> (\<tau>, sv)), slots, laws)
                  else None
              | _ \<Rightarrow> None)
        else None
    | IRConst dst r \<Rightarrow>
        if fresh_ssa ssa slots dst
        then Some (ssa(dst \<mapsto> (TScalar TReal, SymScalar (SymRat r))), slots, laws)
        else None
    | IRDist dst k \<Rightarrow>
        if fresh_ssa ssa slots dst
        then Some (ssa(dst \<mapsto> (TScalar TDist, SymScalar (SymLeaf (length laws)))), slots, laws @ [k])
        else None
    | IROp dst bop lhs rhs res_\<tau> \<Rightarrow>
        if fresh_ssa ssa slots dst
        then (case (ssa lhs, ssa rhs) of
                (Some (\<tau>1, sv1), Some (\<tau>2, sv2)) \<Rightarrow>
                  if \<not> (bop = Mul \<and> \<not> is_scalar_ty \<tau>1 \<and> \<not> is_scalar_ty \<tau>2)
                  then (case sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 of
                          Some (\<tau>', sv') \<Rightarrow>
                            if \<tau>' = res_\<tau>
                            then Some (ssa(dst \<mapsto> (res_\<tau>, sv')), slots, laws)
                            else None
                        | None \<Rightarrow> None)
                  else None
              | _ \<Rightarrow> None)
        else None
    | IRDot dst lhs rhs res_\<tau> \<Rightarrow>
        if fresh_ssa ssa slots dst
        then (case (ssa lhs, ssa rhs) of
                (Some (TVec \<alpha>s, SymVec vs), Some (TVec \<beta>s, SymVec ws)) \<Rightarrow>
                  (case sym_op_val (TVec \<alpha>s) (SymVec vs) Mul (TVec \<beta>s) (SymVec ws) of
                     Some (\<tau>', sv') \<Rightarrow>
                       if \<tau>' = res_\<tau>
                       then Some (ssa(dst \<mapsto> (res_\<tau>, sv')), slots, laws)
                       else None
                   | None \<Rightarrow> None)
              | _ \<Rightarrow> None)
        else None
    | IRVec dst elems res_\<tau> \<Rightarrow>
        if fresh_ssa ssa slots dst \<and> elems \<noteq> []
        then (case sym_lookup_scalars ssa elems of
                Some (\<alpha>s, ss) \<Rightarrow>
                  if res_\<tau> = TVec \<alpha>s
                  then Some (ssa(dst \<mapsto> (res_\<tau>, SymVec ss)), slots, laws)
                  else None
              | None \<Rightarrow> None)
        else None
    | IRExtract dst v_ssa idx res_\<tau> \<Rightarrow>
        if fresh_ssa ssa slots dst
        then (case ssa v_ssa of
                Some (TVec \<alpha>s, SymVec ss) \<Rightarrow>
                  if idx < length ss \<and> res_\<tau> = TScalar (\<alpha>s ! idx)
                  then Some (ssa(dst \<mapsto> (res_\<tau>, SymScalar (ss ! idx))), slots, laws)
                  else None
              | _ \<Rightarrow> None)
        else None
    | IRInstance dst src \<Rightarrow>
        if fresh_ssa ssa slots dst
        then (case ssa src of
                Some (TScalar TDist, SymScalar s) \<Rightarrow>
                  let (s', laws') = sym_fresh_scalar_inst s laws in
                  Some (ssa(dst \<mapsto> (TScalar TDist, SymScalar s')), slots, laws')
              | _ \<Rightarrow> None)
        else None)"

fun sym_eval_ir_ops :: "sym_ir_state \<Rightarrow> ir_op list \<Rightarrow> sym_ir_state option" where
  "sym_eval_ir_ops st [] = Some st"
| "sym_eval_ir_ops st (op # ops) =
    (case sym_eval_ir_op st op of
       None \<Rightarrow> None
     | Some st' \<Rightarrow> sym_eval_ir_ops st' ops)"

definition sym_eval_ir :: "ir_prog \<Rightarrow> (sym_scalar \<times> string list) option" where
  "sym_eval_ir ir = (case ir of IRProg ops ret_ssa ret_\<tau> \<Rightarrow>
    (case sym_eval_ir_ops (Map.empty, Map.empty, []) ops of
       None \<Rightarrow> None
     | Some (ssa, _, laws) \<Rightarrow>
         (case ssa ret_ssa of
            Some (\<tau>, SymScalar s) \<Rightarrow>
              if is_scalar_ty ret_\<tau> \<and> \<tau> = ret_\<tau>
              then Some (s, laws)
              else None
          | _ \<Rightarrow> None)))"

definition ssa_vname :: "ssa \<Rightarrow> vname" where "ssa_vname x = CHR ''V'' # x"
definition slot_vname :: "ssa \<Rightarrow> vname" where "slot_vname x = CHR ''S'' # x"

lemma ssa_slot_vname_inj[simp]:
  "ssa_vname x = ssa_vname y \<longleftrightarrow> x = y"
  "slot_vname x = slot_vname y \<longleftrightarrow> x = y"
  "ssa_vname x \<noteq> slot_vname y"
  "slot_vname y \<noteq> ssa_vname x"
  by (auto simp: ssa_vname_def slot_vname_def)

definition lift_ir_env :: "ssa_env \<Rightarrow> slot_env \<Rightarrow> val_env" where
  "lift_ir_env ssa slots k =
     (case k of
        c # rest \<Rightarrow>
          if c = CHR ''V'' then ssa rest
          else if c = CHR ''S'' then (case slots rest of Some (_, Some v) \<Rightarrow> Some v | _ \<Rightarrow> None)
          else None
      | [] \<Rightarrow> None)"

definition lift_sym_ir :: "sym_env \<Rightarrow> sym_slot_env \<Rightarrow> sym_env" where
  "lift_sym_ir ssa slots k =
     (case k of
        c # rest \<Rightarrow>
          if c = CHR ''V'' then ssa rest
          else if c = CHR ''S'' then (case slots rest of Some (\<tau>, Some sv) \<Rightarrow> Some (\<tau>, sv) | _ \<Rightarrow> None)
          else None
      | [] \<Rightarrow> None)"

lemma lift_ir_simps[simp]:
  "lift_ir_env ssa slots (ssa_vname x) = ssa x"
  "lift_ir_env ssa slots (slot_vname slot) = (case slots slot of Some (_, Some v) \<Rightarrow> Some v | _ \<Rightarrow> None)"
  "lift_sym_ir ssa_s slots_s (ssa_vname x) = ssa_s x"
  "lift_sym_ir ssa_s slots_s (slot_vname slot) = (case slots_s slot of Some (\<tau>, Some sv) \<Rightarrow> Some (\<tau>, sv) | _ \<Rightarrow> None)"
  by (simp_all add: lift_ir_env_def lift_sym_ir_def ssa_vname_def slot_vname_def)

lemma lift_ir_upd[simp]:
  "lift_ir_env (ssa(x \<mapsto> v)) slots = (lift_ir_env ssa slots)(ssa_vname x \<mapsto> v)"
  "lift_ir_env ssa (slots(slot \<mapsto> (\<tau>, Some v))) = (lift_ir_env ssa slots)(slot_vname slot \<mapsto> v)"
  "slots slot = None \<Longrightarrow> lift_ir_env ssa (slots(slot \<mapsto> (\<tau>, None))) = lift_ir_env ssa slots"
  "lift_sym_ir (ssa_s(x \<mapsto> p)) slots_s = (lift_sym_ir ssa_s slots_s)(ssa_vname x \<mapsto> p)"
  "lift_sym_ir ssa_s (slots_s(slot \<mapsto> (\<tau>, Some sv))) = (lift_sym_ir ssa_s slots_s)(slot_vname slot \<mapsto> (\<tau>, sv))"
  "slots_s slot = None \<Longrightarrow> lift_sym_ir ssa_s (slots_s(slot \<mapsto> (\<tau>, None))) = lift_sym_ir ssa_s slots_s"
  by (intro ext; auto simp: lift_ir_env_def lift_sym_ir_def ssa_vname_def slot_vname_def split: list.splits if_splits)+

lemma ssa_vname_dom_lift_ir[simp]:
  "ssa_vname x \<in> dom (lift_ir_env ssa slots) \<longleftrightarrow> x \<in> dom ssa"
  "ssa_vname x \<in> dom (lift_sym_ir ssa_s slots_s) \<longleftrightarrow> x \<in> dom ssa_s"
  by (auto simp: domIff)

lemma denote_e_list_vars:
  "denote_e_list \<eta> \<Sigma> (map (\<lambda>e. EVar (ssa_vname e)) xs) =
   map_option (\<lambda>as. (as, \<Sigma>)) (lookup_scalars (\<lambda>k. \<eta> (ssa_vname k)) xs)"
  by (induction xs) (auto split: option.splits val.splits)

lemma sym_lookup_scalars_sound:
  assumes "\<forall>x \<tau> sv. ssa_s x = Some (\<tau>, sv) \<longrightarrow> sym_val_has_type n sv \<tau>"
    and "sym_lookup_scalars ssa_s xs = Some (\<alpha>s, ss)"
  shows "length ss = length xs \<and> list_all2 (sym_scalar_has_type n) ss \<alpha>s \<and>
         lookup_scalars (sem_sym_env ssa_s) xs = Some (map sem_sym_scalar ss)"
  using assms(2)
proof (induction xs arbitrary: \<alpha>s ss)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  from Cons.prems obtain \<alpha> s \<alpha>s' ss' where
    hx: "ssa_s x = Some (TScalar \<alpha>, SymScalar s)" and
    rest: "sym_lookup_scalars ssa_s xs = Some (\<alpha>s', ss')" and
    eqs: "\<alpha>s = \<alpha> # \<alpha>s'" "ss = s # ss'"
    by (auto split: option.splits prod.splits ty.splits sym_val.splits)
  from assms(1) hx have ts: "sym_scalar_has_type n s \<alpha>" by fastforce
  from Cons.IH[OF rest] hx ts eqs show ?case by (simp add: sem_sym_env_def)
qed

definition wf_ir_sym_state :: "nat \<Rightarrow> sym_env \<Rightarrow> sym_slot_env \<Rightarrow> bool" where
  "wf_ir_sym_state n ssa_s slots_s \<longleftrightarrow>
     finite (dom ssa_s) \<and> finite (dom slots_s) \<and>
     (\<forall>x \<tau> sv. ssa_s x = Some (\<tau>, sv) \<longrightarrow> sym_val_has_type n sv \<tau>) \<and>
     (\<forall>slot \<tau> opt. slots_s slot = Some (\<tau>, opt) \<longrightarrow>
        wf_ty \<tau> \<and> (\<forall>sv. opt = Some sv \<longrightarrow> sym_val_has_type n sv \<tau>))"

lemma wf_ir_sym_state_mono:
  assumes "wf_ir_sym_state n ssa_s slots_s" "n \<le> m"
  shows "wf_ir_sym_state m ssa_s slots_s"
  using assms sym_val_has_type_mono[OF _ assms(2)]
  by (auto simp: wf_ir_sym_state_def)

lemma wf_sym_env_lift_sym_ir:
  assumes "wf_ir_sym_state n ssa_s slots_s"
  shows "wf_sym_env n (lift_sym_ir ssa_s slots_s)"
proof -
  have "dom (lift_sym_ir ssa_s slots_s) \<subseteq> ssa_vname ` dom ssa_s \<union> slot_vname ` dom slots_s"
  proof
    fix k assume "k \<in> dom (lift_sym_ir ssa_s slots_s)"
    then obtain p where kp: "lift_sym_ir ssa_s slots_s k = Some p" by blast
    then show "k \<in> ssa_vname ` dom ssa_s \<union> slot_vname ` dom slots_s"
      by (cases k rule: list.exhaust)
         (auto simp: lift_sym_ir_def ssa_vname_def slot_vname_def split: if_splits option.splits prod.splits)
  qed
  moreover from assms have "finite (ssa_vname ` dom ssa_s \<union> slot_vname ` dom slots_s)"
    by (simp add: wf_ir_sym_state_def)
  ultimately have fin: "finite (dom (lift_sym_ir ssa_s slots_s))" by (rule finite_subset)
  moreover have wt: "\<forall>k \<tau> sv. lift_sym_ir ssa_s slots_s k = Some (\<tau>, sv) \<longrightarrow> sym_val_has_type n sv \<tau>"
    using assms unfolding wf_ir_sym_state_def lift_sym_ir_def
    by (auto split: list.splits if_splits option.splits prod.splits)
  ultimately show ?thesis unfolding wf_sym_env_def by blast
qed

definition slots_compat :: "slot_env \<Rightarrow> sym_slot_env \<Rightarrow> bool" where
  "slots_compat slots slots_s \<longleftrightarrow>
     (\<forall>slot. case slots_s slot of
               None \<Rightarrow> slots slot = None
             | Some (\<tau>, opt) \<Rightarrow> (\<exists>vopt. slots slot = Some (\<tau>, vopt) \<and> (opt = None \<longleftrightarrow> vopt = None)))"

lemma slots_compat_dom:
  "slots_compat slots slots_s \<Longrightarrow> dom slots = dom slots_s"
  by (auto simp: slots_compat_def domIff split: option.splits prod.splits) (metis option.exhaust)

lemma slots_compat_upd_none:
  assumes "slots_compat slots slots_s"
  shows "slots_compat (slots(slot \<mapsto> (\<tau>, None))) (slots_s(slot \<mapsto> (\<tau>, None)))"
  unfolding slots_compat_def
proof (intro allI)
  fix s show "case (slots_s(slot \<mapsto> (\<tau>, None))) s of
                None \<Rightarrow> (slots(slot \<mapsto> (\<tau>, None))) s = None
              | Some (\<tau>', opt) \<Rightarrow> \<exists>vopt. (slots(slot \<mapsto> (\<tau>, None))) s = Some (\<tau>', vopt) \<and> (opt = None \<longleftrightarrow> vopt = None)"
    using assms[unfolded slots_compat_def, rule_format, of s]
    by (cases "s = slot"; cases "slots_s s") auto
qed

lemma slots_compat_upd_some:
  assumes "slots_compat slots slots_s"
  shows "slots_compat (slots(slot \<mapsto> (\<tau>, Some v))) (slots_s(slot \<mapsto> (\<tau>, Some sv)))"
  unfolding slots_compat_def
proof (intro allI)
  fix s show "case (slots_s(slot \<mapsto> (\<tau>, Some sv))) s of
                None \<Rightarrow> (slots(slot \<mapsto> (\<tau>, Some v))) s = None
              | Some (\<tau>', opt) \<Rightarrow> \<exists>vopt. (slots(slot \<mapsto> (\<tau>, Some v))) s = Some (\<tau>', vopt) \<and> (opt = None \<longleftrightarrow> vopt = None)"
    using assms[unfolded slots_compat_def, rule_format, of s]
    by (cases "s = slot"; cases "slots_s s") auto
qed

definition ir_state_equiv :: "law_env \<Rightarrow> ir_state \<Rightarrow> sym_ir_state \<Rightarrow> bool" where
  "ir_state_equiv L st st_s \<longleftrightarrow>
     (let (ssa, slots, \<Sigma>) = st; (ssa_s, slots_s, laws) = st_s in
      wf_ir_sym_state (length laws) ssa_s slots_s \<and>
      slots_compat slots slots_s \<and>
      wf_state (lift_ir_env ssa slots) \<Sigma> \<and>
      (lift_ir_env ssa slots, \<Sigma>) \<approx> (sem_sym_env (lift_sym_ir ssa_s slots_s), table_of_laws L laws))"

lemma ir_state_equiv_dom_ssa:
  assumes "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
  shows "dom ssa = dom ssa_s"
proof -
  from assms have eq: "(lift_ir_env ssa slots, \<Sigma>) \<approx> (sem_sym_env (lift_sym_ir ssa_s slots_s), table_of_laws L laws)"
    by (simp add: ir_state_equiv_def)
  then have sh_eq: "shape_env (lift_ir_env ssa slots) = shape_env (sem_sym_env (lift_sym_ir ssa_s slots_s))"
    by (simp add: obs_equiv_def obs_def)
  from shape_env_eq_dom[OF sh_eq]
  have "dom (lift_ir_env ssa slots) = dom (sem_sym_env (lift_sym_ir ssa_s slots_s))" by simp
  then have "ssa_vname x \<in> dom (lift_ir_env ssa slots) \<longleftrightarrow> ssa_vname x \<in> dom (lift_sym_ir ssa_s slots_s)" for x
    by simp
  then show ?thesis by (auto simp: set_eq_iff)
qed

lemma ir_state_equiv_facts:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
  shows "wf_ir_sym_state (length laws) ssa_s slots_s"
    and "slots_compat slots slots_s"
    and "wf_state (lift_ir_env ssa slots) \<Sigma>"
    and "wf_state (sem_sym_env (lift_sym_ir ssa_s slots_s)) (table_of_laws L laws)"
    and "(lift_ir_env ssa slots, \<Sigma>) \<approx> (sem_sym_env (lift_sym_ir ssa_s slots_s), table_of_laws L laws)"
    and "dom ssa = dom ssa_s"
    and "dom slots = dom slots_s"
  using eq_st wfl wf_state_sem_sym_env[OF wfl wf_sym_env_lift_sym_ir]
        ir_state_equiv_dom_ssa[OF eq_st] slots_compat_dom
  by (simp_all add: ir_state_equiv_def)

section \<open>Per-Operation Soundness Helpers\<close>

lemma sym_eval_ir_alloca_sound:
  assumes eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) (IRAlloca slot \<tau>) = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) (IRAlloca slot \<tau>) = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof -
  from eq_st have wfs: "wf_ir_sym_state (length laws) ssa_s slots_s"
    and sc: "slots_compat slots slots_s"
    and wf1: "wf_state (lift_ir_env ssa slots) \<Sigma>"
    and eq: "(lift_ir_env ssa slots, \<Sigma>) \<approx> (sem_sym_env (lift_sym_ir ssa_s slots_s), table_of_laws L laws)"
    by (simp_all add: ir_state_equiv_def)
  have dssa: "dom ssa = dom ssa_s" by (rule ir_state_equiv_dom_ssa[OF eq_st])
  have dslots: "dom slots = dom slots_s" by (rule slots_compat_dom[OF sc])
  from op_ok have fr: "fresh_ssa ssa_s slots_s slot" and wt: "wf_ty \<tau>"
    and out: "ssa_s' = ssa_s" "slots_s' = slots_s(slot \<mapsto> (\<tau>, None))" "laws' = laws"
    by (auto simp: sym_eval_ir_op_def split: if_splits)
  from fr have sn2: "slots_s slot = None" by (cases "slots_s slot") (auto simp: fresh_ssa_def)
  from sn2 dslots have sn1: "slots slot = None" by (metis domIff)
  from fr dssa dslots wt out sn1 sn2 wfs sc wf1 eq
  show ?thesis
    by (intro exI[of _ ssa] exI[of _ "slots(slot \<mapsto> (\<tau>, None))"] exI[of _ \<Sigma>])
       (auto simp: denote_ir_op_def fresh_ssa_def ir_state_equiv_def wf_ir_sym_state_def slots_compat_upd_none)
qed

lemma sym_eval_ir_store_sound:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) (IRStore v_ssa slot) = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) (IRStore v_ssa slot) = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof -
  note f = ir_state_equiv_facts[OF wfl eq_st]
  let ?\<eta>1 = "lift_ir_env ssa slots"
  let ?\<eta>2 = "sem_sym_env (lift_sym_ir ssa_s slots_s)"
  let ?\<Sigma>2 = "table_of_laws L laws"
  from op_ok obtain \<tau> sv opt where
    vs_s: "ssa_s v_ssa = Some (\<tau>, sv)" and sl_s: "slots_s slot = Some (\<tau>, opt)" and
    out: "ssa_s' = ssa_s" "slots_s' = slots_s(slot \<mapsto> (\<tau>, Some sv))" "laws' = laws"
    by (auto simp: sym_eval_ir_op_def split: option.splits prod.splits if_splits)
  from f(2)[unfolded slots_compat_def, rule_format, of slot] sl_s
  obtain vopt where sl_1: "slots slot = Some (\<tau>, vopt)" by auto
  from vs_s have h2v: "?\<eta>2 (ssa_vname v_ssa) = Some (sem_sym_val sv)" by (simp add: sem_sym_env_def)
  from vs_s f(6) obtain v where vs_1: "ssa v_ssa = Some v" by (auto simp: domIff)
  then have h1v: "?\<eta>1 (ssa_vname v_ssa) = Some v" by simp
  from f(1) vs_s have tsv: "sym_val_has_type (length laws) sv \<tau>" unfolding wf_ir_sym_state_def by blast
  from obs_equiv_val_has_type[OF f(3,4,5) h1v h2v sym_val_has_type_val_has_type[OF tsv]]
  have vt1: "val_has_type \<Sigma> v \<tau>" .
  let ?stmt = "SAssign (slot_vname slot) (EVar (ssa_vname v_ssa))"
  from vs_1 h2v have ds1: "denote_s ?\<eta>1 \<Sigma> ?stmt = Some (?\<eta>1(slot_vname slot \<mapsto> v), \<Sigma>)"
    and ds2: "denote_s ?\<eta>2 ?\<Sigma>2 ?stmt = Some (?\<eta>2(slot_vname slot \<mapsto> sem_sym_val sv), ?\<Sigma>2)" by simp_all
  from A4_stmt_abstraction(2)[OF f(3,4,5) ds1 ds2]
  have eq': "(?\<eta>1(slot_vname slot \<mapsto> v), \<Sigma>) \<approx> (?\<eta>2(slot_vname slot \<mapsto> sem_sym_val sv), ?\<Sigma>2)"
    and wf1': "wf_state (?\<eta>1(slot_vname slot \<mapsto> v)) \<Sigma>" by blast+
  from f(1) sl_s tsv out have wfs': "wf_ir_sym_state (length laws') ssa_s' slots_s'"
    unfolding wf_ir_sym_state_def by auto
  from vs_1 sl_1 vt1 out wfs' slots_compat_upd_some[OF f(2)] wf1' eq'
  show ?thesis
    by (intro exI[of _ ssa] exI[of _ "slots(slot \<mapsto> (\<tau>, Some v))"] exI[of _ \<Sigma>])
       (simp add: denote_ir_op_def ir_state_equiv_def)
qed

lemma sym_eval_ir_load_sound:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) (IRLoad dst slot \<tau>) = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) (IRLoad dst slot \<tau>) = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof -
  note f = ir_state_equiv_facts[OF wfl eq_st]
  let ?\<eta>1 = "lift_ir_env ssa slots"
  let ?\<eta>2 = "sem_sym_env (lift_sym_ir ssa_s slots_s)"
  let ?\<Sigma>2 = "table_of_laws L laws"
  from op_ok obtain sv where
    fr: "fresh_ssa ssa_s slots_s dst" and sl_s: "slots_s slot = Some (\<tau>, Some sv)" and
    out: "ssa_s' = ssa_s(dst \<mapsto> (\<tau>, sv))" "slots_s' = slots_s" "laws' = laws"
    by (auto simp: sym_eval_ir_op_def split: if_splits option.splits prod.splits)
  from f(2)[unfolded slots_compat_def, rule_format, of slot] sl_s
  obtain v where sl_1: "slots slot = Some (\<tau>, Some v)" by auto
  then have h1s: "?\<eta>1 (slot_vname slot) = Some v" by simp
  from sl_s have h2s: "?\<eta>2 (slot_vname slot) = Some (sem_sym_val sv)" by (simp add: sem_sym_env_def)
  from f(1) sl_s have tsv: "sym_val_has_type (length laws) sv \<tau>" unfolding wf_ir_sym_state_def by blast
  from obs_equiv_val_has_type[OF f(3,4,5) h1s h2s sym_val_has_type_val_has_type[OF tsv]]
  have vt1: "val_has_type \<Sigma> v \<tau>" .
  let ?stmt = "SAssign (ssa_vname dst) (EVar (slot_vname slot))"
  from h1s h2s have ds1: "denote_s ?\<eta>1 \<Sigma> ?stmt = Some (?\<eta>1(ssa_vname dst \<mapsto> v), \<Sigma>)"
    and ds2: "denote_s ?\<eta>2 ?\<Sigma>2 ?stmt = Some (?\<eta>2(ssa_vname dst \<mapsto> sem_sym_val sv), ?\<Sigma>2)" by simp_all
  from A4_stmt_abstraction(2)[OF f(3,4,5) ds1 ds2]
  have eq': "(?\<eta>1(ssa_vname dst \<mapsto> v), \<Sigma>) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> sem_sym_val sv), ?\<Sigma>2)"
    and wf1': "wf_state (?\<eta>1(ssa_vname dst \<mapsto> v)) \<Sigma>" by blast+
  from f(1) tsv out have wfs': "wf_ir_sym_state (length laws') ssa_s' slots_s'"
    unfolding wf_ir_sym_state_def by auto
  from fr f(6,7) sl_1 vt1 out wfs' f(2) wf1' eq'
  show ?thesis
    by (intro exI[of _ "ssa(dst \<mapsto> v)"] exI[of _ slots] exI[of _ \<Sigma>])
       (simp add: denote_ir_op_def fresh_ssa_def ir_state_equiv_def)
qed

lemma sym_eval_ir_const_sound:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) (IRConst dst r) = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) (IRConst dst r) = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof -
  note f = ir_state_equiv_facts[OF wfl eq_st]
  let ?\<eta>1 = "lift_ir_env ssa slots"
  let ?\<eta>2 = "sem_sym_env (lift_sym_ir ssa_s slots_s)"
  let ?\<Sigma>2 = "table_of_laws L laws"
  from op_ok have fr: "fresh_ssa ssa_s slots_s dst"
    and out: "ssa_s' = ssa_s(dst \<mapsto> (TScalar TReal, SymScalar (SymRat r)))" "slots_s' = slots_s" "laws' = laws"
    by (auto simp: sym_eval_ir_op_def split: if_splits)
  let ?v = "VScalar (SReal (Some (of_rat r)))"
  let ?stmt = "SAssign (ssa_vname dst) (EReal (of_rat r))"
  have ds1: "denote_s ?\<eta>1 \<Sigma> ?stmt = Some (?\<eta>1(ssa_vname dst \<mapsto> ?v), \<Sigma>)"
    and ds2: "denote_s ?\<eta>2 ?\<Sigma>2 ?stmt = Some (?\<eta>2(ssa_vname dst \<mapsto> ?v), ?\<Sigma>2)" by simp_all
  from A4_stmt_abstraction(2)[OF f(3,4,5) ds1 ds2]
  have eq': "(?\<eta>1(ssa_vname dst \<mapsto> ?v), \<Sigma>) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> ?v), ?\<Sigma>2)"
    and wf1': "wf_state (?\<eta>1(ssa_vname dst \<mapsto> ?v)) \<Sigma>" by blast+
  from f(1) out have wfs': "wf_ir_sym_state (length laws') ssa_s' slots_s'"
    unfolding wf_ir_sym_state_def by auto
  from fr f(6,7) out wfs' f(2) wf1' eq'
  show ?thesis
    by (intro exI[of _ "ssa(dst \<mapsto> ?v)"] exI[of _ slots] exI[of _ \<Sigma>])
       (simp add: denote_ir_op_def fresh_ssa_def ir_state_equiv_def sem_sym_scalar_def)
qed

lemma sym_eval_ir_dist_sound:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) (IRDist dst k) = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) (IRDist dst k) = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof -
  note f = ir_state_equiv_facts[OF wfl eq_st]
  let ?\<eta>1 = "lift_ir_env ssa slots"
  let ?\<eta>2 = "sem_sym_env (lift_sym_ir ssa_s slots_s)"
  let ?\<Sigma>2 = "table_of_laws L laws"
  from op_ok have fr: "fresh_ssa ssa_s slots_s dst"
    and out: "ssa_s' = ssa_s(dst \<mapsto> (TScalar TDist, SymScalar (SymLeaf (length laws))))"
             "slots_s' = slots_s" "laws' = laws @ [k]"
    by (auto simp: sym_eval_ir_op_def split: if_splits)
  from wfl have isk: "is_real_law (L k)" unfolding wf_law_env_def by simp
  let ?s1 = "fresh_inst \<Sigma>"
  let ?s2 = "fresh_inst ?\<Sigma>2"
  let ?v1 = "VScalar (SRV (proj_inst ?s1))"
  let ?v2 = "VScalar (SRV (proj_inst ?s2))"
  let ?stmt = "SAssign (ssa_vname dst) (EDist (L k))"
  from isk have ds1: "denote_s ?\<eta>1 \<Sigma> ?stmt = Some (?\<eta>1(ssa_vname dst \<mapsto> ?v1), \<Sigma>(?s1 \<mapsto> embed_real_law (L k)))"
    and ds2: "denote_s ?\<eta>2 ?\<Sigma>2 ?stmt = Some (?\<eta>2(ssa_vname dst \<mapsto> ?v2), ?\<Sigma>2(?s2 \<mapsto> embed_real_law (L k)))"
    by (simp_all add: Let_def)
  from A4_stmt_abstraction(2)[OF f(3,4,5) ds1 ds2]
  have eq': "(?\<eta>1(ssa_vname dst \<mapsto> ?v1), \<Sigma>(?s1 \<mapsto> embed_real_law (L k))) \<approx>
             (?\<eta>2(ssa_vname dst \<mapsto> ?v2), ?\<Sigma>2(?s2 \<mapsto> embed_real_law (L k)))"
    and wf1': "wf_state (?\<eta>1(ssa_vname dst \<mapsto> ?v1)) (\<Sigma>(?s1 \<mapsto> embed_real_law (L k)))" by blast+
  have sem_leaf: "sem_sym_val (SymScalar (SymLeaf (length laws))) = ?v2"
    by (simp add: sem_sym_scalar_def fun_eq_iff proj_inst_def)
  from f(1) out have wfs': "wf_ir_sym_state (length laws') ssa_s' slots_s'"
    by (auto simp: wf_ir_sym_state_def intro: sym_val_has_type_mono[where n="length laws"])
  from fr f(6,7) isk out wfs' f(2) wf1' eq' sem_leaf
  show ?thesis
    by (intro exI[of _ "ssa(dst \<mapsto> ?v1)"] exI[of _ slots] exI[of _ "\<Sigma>(?s1 \<mapsto> embed_real_law (L k))"])
       (simp add: denote_ir_op_def fresh_ssa_def ir_state_equiv_def Let_def)
qed

lemma sym_eval_ir_binop_sound:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) (IROp dst bop lhs rhs res_\<tau>) = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) (IROp dst bop lhs rhs res_\<tau>) = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof -
  note f = ir_state_equiv_facts[OF wfl eq_st]
  let ?\<eta>1 = "lift_ir_env ssa slots"
  let ?\<eta>2 = "sem_sym_env (lift_sym_ir ssa_s slots_s)"
  let ?\<Sigma>2 = "table_of_laws L laws"
  from op_ok obtain \<tau>1 sv1 \<tau>2 sv2 sv' where
    fr: "fresh_ssa ssa_s slots_s dst" and
    hl: "ssa_s lhs = Some (\<tau>1, sv1)" and hr: "ssa_s rhs = Some (\<tau>2, sv2)" and
    nvv: "\<not> (bop = Mul \<and> \<not> is_scalar_ty \<tau>1 \<and> \<not> is_scalar_ty \<tau>2)" and
    sop: "sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 = Some (res_\<tau>, sv')" and
    out: "ssa_s' = ssa_s(dst \<mapsto> (res_\<tau>, sv'))" "slots_s' = slots_s" "laws' = laws"
    by (auto simp: sym_eval_ir_op_def split: if_splits option.splits prod.splits)
  from hl f(6) obtain v1 where hl1: "ssa lhs = Some v1" by (auto simp: domIff)
  from hr f(6) obtain v2 where hr1: "ssa rhs = Some v2" by (auto simp: domIff)
  from f(1) hl hr have t1: "sym_val_has_type (length laws) sv1 \<tau>1"
    and t2: "sym_val_has_type (length laws) sv2 \<tau>2" unfolding wf_ir_sym_state_def by blast+
  from sym_op_val_sound[OF sop t1 t2]
  have t': "sym_val_has_type (length laws) sv' res_\<tau>"
    and opv2: "op_val (sem_sym_val sv1) bop (sem_sym_val sv2) = Some (sem_sym_val sv')" by blast+
  have h11: "?\<eta>1 (ssa_vname lhs) = Some v1" and h12: "?\<eta>2 (ssa_vname lhs) = Some (sem_sym_val sv1)"
    and h21: "?\<eta>1 (ssa_vname rhs) = Some v2" and h22: "?\<eta>2 (ssa_vname rhs) = Some (sem_sym_val sv2)"
    using hl1 hr1 hl hr by (simp_all add: sem_sym_env_def)
  from fr f(6) have nmem': "ssa_vname dst \<notin> dom ?\<eta>1" by (simp add: fresh_ssa_def)
  from A3_op_val_computing(1)[OF f(3,4,5) h11 h12 h21 h22 nmem', of bop] opv2
  obtain v where opv1: "op_val v1 bop v2 = Some v" by auto
  from A3_op_val_computing(2)[OF f(3,4,5) h11 h12 h21 h22 nmem' opv1 opv2]
  have eq': "(?\<eta>1(ssa_vname dst \<mapsto> v), \<Sigma>) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> sem_sym_val sv'), ?\<Sigma>2)"
    and wf1': "wf_state (?\<eta>1(ssa_vname dst \<mapsto> v)) \<Sigma>"
    and wf2': "wf_state (?\<eta>2(ssa_vname dst \<mapsto> sem_sym_val sv')) ?\<Sigma>2" by blast+
  have vt1: "val_has_type \<Sigma> v res_\<tau>"
    using obs_equiv_val_has_type[OF wf1' wf2' eq', of "ssa_vname dst" v "sem_sym_val sv'" res_\<tau>]
          sym_val_has_type_val_has_type[OF t'] by simp
  from obs_equiv_val_has_type[OF f(3,4,5) h11 h12 sym_val_has_type_val_has_type[OF t1]]
       obs_equiv_val_has_type[OF f(3,4,5) h21 h22 sym_val_has_type_val_has_type[OF t2]] nvv
  have nvv1: "\<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2)"
    by (cases v1; cases v2; cases \<tau>1; cases \<tau>2) auto
  from f(1) t' out have wfs': "wf_ir_sym_state (length laws') ssa_s' slots_s'"
    unfolding wf_ir_sym_state_def by auto
  from fr f(6,7) hl1 hr1 nvv1 opv1 vt1 out wfs' f(2) wf1' eq'
  show ?thesis
    by (intro exI[of _ "ssa(dst \<mapsto> v)"] exI[of _ slots] exI[of _ \<Sigma>])
       (simp add: denote_ir_op_def fresh_ssa_def ir_state_equiv_def)
qed

lemma sym_eval_ir_dot_sound:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) (IRDot dst lhs rhs res_\<tau>) = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) (IRDot dst lhs rhs res_\<tau>) = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof -
  note f = ir_state_equiv_facts[OF wfl eq_st]
  let ?\<eta>1 = "lift_ir_env ssa slots"
  let ?\<eta>2 = "sem_sym_env (lift_sym_ir ssa_s slots_s)"
  let ?\<Sigma>2 = "table_of_laws L laws"
  from op_ok obtain \<alpha>s vs \<beta>s ws sv' where
    fr: "fresh_ssa ssa_s slots_s dst" and
    hl: "ssa_s lhs = Some (TVec \<alpha>s, SymVec vs)" and hr: "ssa_s rhs = Some (TVec \<beta>s, SymVec ws)" and
    sop: "sym_op_val (TVec \<alpha>s) (SymVec vs) Mul (TVec \<beta>s) (SymVec ws) = Some (res_\<tau>, sv')" and
    out: "ssa_s' = ssa_s(dst \<mapsto> (res_\<tau>, sv'))" "slots_s' = slots_s" "laws' = laws"
    by (auto simp: sym_eval_ir_op_def Let_def simp del: sym_fresh_scalar_inst.simps
             split: if_splits option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
  from hl f(6) obtain v1 where hl1: "ssa lhs = Some v1" by (auto simp: domIff)
  from hr f(6) obtain v2 where hr1: "ssa rhs = Some v2" by (auto simp: domIff)
  from f(1) hl hr have t1: "sym_val_has_type (length laws) (SymVec vs) (TVec \<alpha>s)"
    and t2: "sym_val_has_type (length laws) (SymVec ws) (TVec \<beta>s)" unfolding wf_ir_sym_state_def by blast+
  from sym_op_val_sound[OF sop t1 t2]
  have t': "sym_val_has_type (length laws) sv' res_\<tau>"
    and opv2: "op_val (VVec (map sem_sym_scalar vs)) Mul (VVec (map sem_sym_scalar ws)) = Some (sem_sym_val sv')"
    by auto
  have h11: "?\<eta>1 (ssa_vname lhs) = Some v1" and h12: "?\<eta>2 (ssa_vname lhs) = Some (VVec (map sem_sym_scalar vs))"
    and h21: "?\<eta>1 (ssa_vname rhs) = Some v2" and h22: "?\<eta>2 (ssa_vname rhs) = Some (VVec (map sem_sym_scalar ws))"
    using hl1 hr1 hl hr by (simp_all add: sem_sym_env_def)
  from obs_equiv_val_has_type[OF f(3,4,5) h11 h12, of "TVec \<alpha>s"] sym_val_has_type_val_has_type[OF t1, of L]
  obtain xs where xs_eq: "v1 = VVec xs" by (cases v1) auto
  from obs_equiv_val_has_type[OF f(3,4,5) h21 h22, of "TVec \<beta>s"] sym_val_has_type_val_has_type[OF t2, of L]
  obtain ys where ys_eq: "v2 = VVec ys" by (cases v2) auto
  from fr f(6) have nmem': "ssa_vname dst \<notin> dom ?\<eta>1" by (simp add: fresh_ssa_def)
  from A3_op_val_computing(1)[OF f(3,4,5) h11 h12 h21 h22 nmem', of Mul] opv2
  obtain v where opv1: "op_val v1 Mul v2 = Some v" by auto
  from A3_op_val_computing(2)[OF f(3,4,5) h11 h12 h21 h22 nmem' opv1 opv2]
  have eq': "(?\<eta>1(ssa_vname dst \<mapsto> v), \<Sigma>) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> sem_sym_val sv'), ?\<Sigma>2)"
    and wf1': "wf_state (?\<eta>1(ssa_vname dst \<mapsto> v)) \<Sigma>"
    and wf2': "wf_state (?\<eta>2(ssa_vname dst \<mapsto> sem_sym_val sv')) ?\<Sigma>2" by blast+
  have vt1: "val_has_type \<Sigma> v res_\<tau>"
    using obs_equiv_val_has_type[OF wf1' wf2' eq', of "ssa_vname dst" v "sem_sym_val sv'" res_\<tau>]
          sym_val_has_type_val_has_type[OF t'] by simp
  from f(1) t' out have wfs': "wf_ir_sym_state (length laws') ssa_s' slots_s'"
    unfolding wf_ir_sym_state_def by auto
  from fr f(6,7) hl1 hr1 xs_eq ys_eq opv1 vt1 out wfs' f(2) wf1' eq'
  show ?thesis
    by (intro exI[of _ "ssa(dst \<mapsto> v)"] exI[of _ slots] exI[of _ \<Sigma>])
       (simp add: denote_ir_op_def fresh_ssa_def ir_state_equiv_def)
qed

lemma sym_eval_ir_vec_sound:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) (IRVec dst elems res_\<tau>) = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) (IRVec dst elems res_\<tau>) = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof -
  note f = ir_state_equiv_facts[OF wfl eq_st]
  let ?\<eta>1 = "lift_ir_env ssa slots"
  let ?\<eta>2 = "sem_sym_env (lift_sym_ir ssa_s slots_s)"
  let ?\<Sigma>2 = "table_of_laws L laws"
  from op_ok obtain \<alpha>s ss where
    fr: "fresh_ssa ssa_s slots_s dst" and ne: "elems \<noteq> []" and
    lk: "sym_lookup_scalars ssa_s elems = Some (\<alpha>s, ss)" and tau_eq: "res_\<tau> = TVec \<alpha>s" and
    out: "ssa_s' = ssa_s(dst \<mapsto> (res_\<tau>, SymVec ss))" "slots_s' = slots_s" "laws' = laws"
    by (auto simp: sym_eval_ir_op_def split: if_splits option.splits prod.splits)
  from sym_lookup_scalars_sound[OF _ lk, of "length laws"] f(1)
  have len_ss: "length ss = length elems"
    and l2ss: "list_all2 (sym_scalar_has_type (length laws)) ss \<alpha>s"
    and lk2: "lookup_scalars (sem_sym_env ssa_s) elems = Some (map sem_sym_scalar ss)"
    by (auto simp: wf_ir_sym_state_def)
  from len_ss ne have ness: "ss \<noteq> []" by auto
  let ?stmt = "SAssign (ssa_vname dst) (EVec (map (\<lambda>e. EVar (ssa_vname e)) elems))"
  have map_eq: "(\<lambda>k. ?\<eta>2 (ssa_vname k)) = sem_sym_env ssa_s"
    by (intro ext) (simp add: sem_sym_env_def)
  have lk2': "lookup_scalars (\<lambda>k. ?\<eta>2 (ssa_vname k)) elems = Some (map sem_sym_scalar ss)"
    unfolding map_eq using lk2 .
  from ne lk2' have ds2: "denote_s ?\<eta>2 ?\<Sigma>2 ?stmt = Some (?\<eta>2(ssa_vname dst \<mapsto> VVec (map sem_sym_scalar ss)), ?\<Sigma>2)"
    by (simp add: denote_e_list_vars)
  from A4_stmt_abstraction(1)[OF f(3,4,5), of ?stmt] ds2
  obtain \<eta>1' \<Sigma>1' where ds1: "denote_s ?\<eta>1 \<Sigma> ?stmt = Some (\<eta>1', \<Sigma>1')" by auto
  from ds1 ne obtain as where lk1: "lookup_scalars ssa elems = Some as"
    and e1': "\<eta>1' = ?\<eta>1(ssa_vname dst \<mapsto> VVec as)" and s1': "\<Sigma>1' = \<Sigma>"
    by (auto simp: denote_e_list_vars split: if_splits option.splits prod.splits)
  from A4_stmt_abstraction(2)[OF f(3,4,5) ds1 ds2] e1' s1'
  have eq': "(?\<eta>1(ssa_vname dst \<mapsto> VVec as), \<Sigma>) \<approx> (?\<eta>2(ssa_vname dst \<mapsto> VVec (map sem_sym_scalar ss)), ?\<Sigma>2)"
    and wf1': "wf_state (?\<eta>1(ssa_vname dst \<mapsto> VVec as)) \<Sigma>"
    and wf2': "wf_state (?\<eta>2(ssa_vname dst \<mapsto> VVec (map sem_sym_scalar ss))) ?\<Sigma>2" by blast+
  have t_vec: "sym_val_has_type (length laws) (SymVec ss) res_\<tau>" using tau_eq ness l2ss by simp
  have vt1: "val_has_type \<Sigma> (VVec as) res_\<tau>"
    using obs_equiv_val_has_type[OF wf1' wf2' eq', of "ssa_vname dst" "VVec as" "VVec (map sem_sym_scalar ss)" res_\<tau>]
          sym_val_has_type_val_has_type[OF t_vec] by simp
  from f(1) t_vec out have wfs': "wf_ir_sym_state (length laws') ssa_s' slots_s'"
    unfolding wf_ir_sym_state_def by auto
  from fr f(6,7) ne lk1 vt1 out wfs' f(2) wf1' eq'
  show ?thesis
    by (intro exI[of _ "ssa(dst \<mapsto> VVec as)"] exI[of _ slots] exI[of _ \<Sigma>])
       (simp add: denote_ir_op_def fresh_ssa_def ir_state_equiv_def)
qed

lemma sym_eval_ir_extract_sound:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) (IRExtract dst v_ssa idx res_\<tau>) = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) (IRExtract dst v_ssa idx res_\<tau>) = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof -
  note f = ir_state_equiv_facts[OF wfl eq_st]
  let ?\<eta>1 = "lift_ir_env ssa slots"
  let ?\<eta>2 = "sem_sym_env (lift_sym_ir ssa_s slots_s)"
  let ?\<Sigma>2 = "table_of_laws L laws"
  from op_ok obtain \<alpha>s ss where
    fr: "fresh_ssa ssa_s slots_s dst" and
    hv_s: "ssa_s v_ssa = Some (TVec \<alpha>s, SymVec ss)" and idx_lt: "idx < length ss" and
    tau_eq: "res_\<tau> = TScalar (\<alpha>s ! idx)" and
    out: "ssa_s' = ssa_s(dst \<mapsto> (res_\<tau>, SymScalar (ss ! idx)))" "slots_s' = slots_s" "laws' = laws"
    by (auto simp: sym_eval_ir_op_def Let_def simp del: sym_fresh_scalar_inst.simps
             split: if_splits option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
  from hv_s f(6) obtain vv where hv_1: "ssa v_ssa = Some vv" by (auto simp: domIff)
  from f(1) hv_s have t_vec: "sym_val_has_type (length laws) (SymVec ss) (TVec \<alpha>s)"
    unfolding wf_ir_sym_state_def by blast
  have h1v: "?\<eta>1 (ssa_vname v_ssa) = Some vv"
    and h2v: "?\<eta>2 (ssa_vname v_ssa) = Some (VVec (map sem_sym_scalar ss))"
    using hv_1 hv_s by (simp_all add: sem_sym_env_def)
  from obs_equiv_val_has_type[OF f(3,4,5) h1v h2v, of "TVec \<alpha>s"] sym_val_has_type_val_has_type[OF t_vec, of L]
  obtain vs where vv_eq: "vv = VVec vs" by (cases vv) auto
  from f(5) have sh_eq: "shape_env ?\<eta>1 (ssa_vname v_ssa) = shape_env ?\<eta>2 (ssa_vname v_ssa)"
    by (simp add: obs_equiv_def obs_def)
  with h1v h2v vv_eq idx_lt have idx_vs: "idx < length vs"
    by (simp add: shape_env_def) (metis length_map map_eq_imp_length_eq)
  from fr f(6) have nmem': "ssa_vname dst \<notin> dom ?\<eta>1" by (simp add: fresh_ssa_def)
  from obs_equiv_extract_vec[OF f(3,4,5) h1v[unfolded vv_eq] h2v idx_vs nmem'] idx_lt
  have eq': "(?\<eta>1(ssa_vname dst \<mapsto> VScalar (vs ! idx)), \<Sigma>) \<approx>
             (?\<eta>2(ssa_vname dst \<mapsto> VScalar (sem_sym_scalar (ss ! idx))), ?\<Sigma>2)"
    and wf1': "wf_state (?\<eta>1(ssa_vname dst \<mapsto> VScalar (vs ! idx))) \<Sigma>"
    and wf2': "wf_state (?\<eta>2(ssa_vname dst \<mapsto> VScalar (sem_sym_scalar (ss ! idx)))) ?\<Sigma>2" by simp_all
  from t_vec idx_lt tau_eq have t_el: "sym_val_has_type (length laws) (SymScalar (ss ! idx)) res_\<tau>"
    by (auto simp: list_all2_conv_all_nth)
  have vt1: "val_has_type \<Sigma> (VScalar (vs ! idx)) res_\<tau>"
    using obs_equiv_val_has_type[OF wf1' wf2' eq', of "ssa_vname dst" "VScalar (vs ! idx)" "VScalar (sem_sym_scalar (ss ! idx))" res_\<tau>]
          sym_val_has_type_val_has_type[OF t_el] by simp
  from f(1) t_el out have wfs': "wf_ir_sym_state (length laws') ssa_s' slots_s'"
    unfolding wf_ir_sym_state_def by auto
  from fr f(6,7) hv_1 vv_eq idx_vs vt1 out wfs' f(2) wf1' eq'
  show ?thesis
    by (intro exI[of _ "ssa(dst \<mapsto> VScalar (vs ! idx))"] exI[of _ slots] exI[of _ \<Sigma>])
       (simp add: denote_ir_op_def fresh_ssa_def ir_state_equiv_def)
qed

lemma sym_eval_ir_instance_sound:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) (IRInstance dst src) = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) (IRInstance dst src) = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof -
  note f = ir_state_equiv_facts[OF wfl eq_st]
  let ?\<eta>1 = "lift_ir_env ssa slots"
  let ?\<eta>2 = "sem_sym_env (lift_sym_ir ssa_s slots_s)"
  let ?\<Sigma>2 = "table_of_laws L laws"
  from op_ok obtain s s' where
    fr: "fresh_ssa ssa_s slots_s dst" and
    hs_s: "ssa_s src = Some (TScalar TDist, SymScalar s)" and
    srep: "sym_fresh_scalar_inst s laws = (s', laws')" and
    out: "ssa_s' = ssa_s(dst \<mapsto> (TScalar TDist, SymScalar s'))" "slots_s' = slots_s"
    by (auto simp: sym_eval_ir_op_def Let_def simp del: sym_fresh_scalar_inst.simps
             split: if_splits option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
  from hs_s f(6) obtain v where hs_1: "ssa src = Some v" by (auto simp: domIff)
  from f(1) hs_s have t_s: "sym_scalar_has_type (length laws) s TDist"
    unfolding wf_ir_sym_state_def by force
  have h1s: "?\<eta>1 (ssa_vname src) = Some v"
    and h2s: "?\<eta>2 (ssa_vname src) = Some (VScalar (sem_sym_scalar s))"
    using hs_1 hs_s by (simp_all add: sem_sym_env_def)
  have vt_s: "val_has_type ?\<Sigma>2 (VScalar (sem_sym_scalar s)) (TScalar TDist)"
    using sym_val_has_type_val_has_type[of laws "SymScalar s" "TScalar TDist" L] t_s by simp
  from obs_equiv_val_has_type[OF f(3,4,5) h1s h2s vt_s]
  obtain a where v_eq: "v = VScalar a" and st_a: "scalar_has_type \<Sigma> a TDist" by (cases v) auto
  from st_a obtain X1 where a_eq: "a = SRV X1" by (cases a) auto
  from t_s have hl_s: "sym_has_leaf s" by simp
  from hl_s have sem_s: "sem_sym_scalar s = SRV (eval_sym_err s)" by (simp add: sem_sym_scalar_def)
  obtain a' \<Sigma>' where rep1: "fresh_scalar_inst \<Sigma> a = (a', \<Sigma>')" by (cases "fresh_scalar_inst \<Sigma> a") auto
  obtain a2 \<Sigma>2' where rep2: "fresh_scalar_inst ?\<Sigma>2 (sem_sym_scalar s) = (a2, \<Sigma>2')"
    by (cases "fresh_scalar_inst ?\<Sigma>2 (sem_sym_scalar s)") auto
  from a_eq rep1 have a'_eq: "a' = SRV (proj_inst (fresh_inst \<Sigma>))"
    and sig'_eq: "\<Sigma>' = \<Sigma>(fresh_inst \<Sigma> \<mapsto> out_law \<Sigma> (SRV X1))" by (auto simp: Let_def)
  from sem_s rep2 have a2_eq: "a2 = SRV (proj_inst (fresh_inst ?\<Sigma>2))"
    and sig2'_eq: "\<Sigma>2' = ?\<Sigma>2(fresh_inst ?\<Sigma>2 \<mapsto> out_law ?\<Sigma>2 (SRV (eval_sym_err s)))" by (auto simp: Let_def)
  from fr f(6) have nmem': "ssa_vname dst \<notin> dom ?\<eta>1" by (simp add: fresh_ssa_def)
  from A3_dist_indep_step[OF f(3,4,5) h1s[unfolded v_eq a_eq] h2s[unfolded sem_s] nmem' refl sig'_eq refl sig2'_eq]
       a'_eq a2_eq
  have eq12: "(?\<eta>1(ssa_vname dst \<mapsto> VScalar a'), \<Sigma>') \<approx> (?\<eta>2(ssa_vname dst \<mapsto> VScalar a2), \<Sigma>2')"
    and wf1': "wf_state (?\<eta>1(ssa_vname dst \<mapsto> VScalar a')) \<Sigma>'" by blast+
  from t_s have sub_s: "sym_leaves s \<subseteq> {..<length laws}" by (auto simp: sym_has_leaf_iff)
  from sym_fresh_scalar_inst_sound[OF wfl f(4) sub_s srep rep2, of "ssa_vname dst"]
  have eq23: "(?\<eta>2(ssa_vname dst \<mapsto> VScalar (sem_sym_scalar s')), table_of_laws L laws') \<approx>
              (?\<eta>2(ssa_vname dst \<mapsto> VScalar a2), \<Sigma>2')" by blast
  from eq12 eq23 have eq': "(?\<eta>1(ssa_vname dst \<mapsto> VScalar a'), \<Sigma>') \<approx>
                           (?\<eta>2(ssa_vname dst \<mapsto> VScalar (sem_sym_scalar s')), table_of_laws L laws')"
    by (auto simp: obs_equiv_def)
  from sym_fresh_scalar_inst_type[OF t_s srep]
  have ll: "length laws \<le> length laws'" and ts': "sym_scalar_has_type (length laws') s' TDist" by blast+
  from wf_ir_sym_state_mono[OF f(1) ll] ts' out
  have wfs': "wf_ir_sym_state (length laws') ssa_s' slots_s'" unfolding wf_ir_sym_state_def by auto
  from fr f(6,7) hs_1 v_eq st_a rep1 out wfs' f(2) wf1' eq'
  show ?thesis
    by (intro exI[of _ "ssa(dst \<mapsto> VScalar a')"] exI[of _ slots] exI[of _ \<Sigma>'])
       (simp add: denote_ir_op_def fresh_ssa_def ir_state_equiv_def Let_def)
qed

section \<open>IR Program Soundness\<close>

lemma sym_eval_ir_op_sound:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) op = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) op = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
  using op_ok
proof (cases op)
  case (IRAlloca slot \<tau>)
  with sym_eval_ir_alloca_sound[OF eq_st] op_ok show ?thesis by simp
next
  case (IRStore v_ssa slot)
  with sym_eval_ir_store_sound[OF wfl eq_st] op_ok show ?thesis by simp
next
  case (IRLoad dst slot \<tau>)
  with sym_eval_ir_load_sound[OF wfl eq_st] op_ok show ?thesis by simp
next
  case (IRConst dst r)
  with sym_eval_ir_const_sound[OF wfl eq_st] op_ok show ?thesis by simp
next
  case (IRDist dst k)
  with sym_eval_ir_dist_sound[OF wfl eq_st] op_ok show ?thesis by simp
next
  case (IROp dst bop lhs rhs res_\<tau>)
  with sym_eval_ir_binop_sound[OF wfl eq_st] op_ok show ?thesis by simp
next
  case (IRDot dst lhs rhs res_\<tau>)
  with sym_eval_ir_dot_sound[OF wfl eq_st] op_ok show ?thesis by simp
next
  case (IRVec dst elems res_\<tau>)
  with sym_eval_ir_vec_sound[OF wfl eq_st] op_ok show ?thesis by simp
next
  case (IRExtract dst v_ssa idx res_\<tau>)
  with sym_eval_ir_extract_sound[OF wfl eq_st] op_ok show ?thesis by simp
next
  case (IRInstance dst src)
  with sym_eval_ir_instance_sound[OF wfl eq_st] op_ok show ?thesis by simp
qed

lemma sym_eval_ir_ops_sound:
  assumes wfl: "wf_law_env L"
  shows "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws) \<Longrightarrow>
         sym_eval_ir_ops (ssa_s, slots_s, laws) ops = Some (ssa_s', slots_s', laws') \<Longrightarrow>
         \<exists>ssa' slots' \<Sigma>'.
           denote_ir_ops L (ssa, slots, \<Sigma>) ops = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof (induction ops arbitrary: ssa slots \<Sigma> ssa_s slots_s laws)
  case Nil
  then show ?case by simp
next
  case (Cons op ops)
  from Cons.prems(2) obtain ssa_s1 slots_s1 laws1 where
    op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) op = Some (ssa_s1, slots_s1, laws1)" and
    rest: "sym_eval_ir_ops (ssa_s1, slots_s1, laws1) ops = Some (ssa_s', slots_s', laws')"
    by (auto split: option.splits prod.splits)
  from sym_eval_ir_op_sound[OF wfl Cons.prems(1) op_ok] obtain ssa1 slots1 \<Sigma>1 where
    dop: "denote_ir_op L (ssa, slots, \<Sigma>) op = Some (ssa1, slots1, \<Sigma>1)" and
    eq1: "ir_state_equiv L (ssa1, slots1, \<Sigma>1) (ssa_s1, slots_s1, laws1)"
    by blast
  from Cons.IH[OF eq1 rest] dop show ?case by simp
qed

theorem sym_eval_ir_sound:
  assumes wfl: "wf_law_env L"
    and ir_ok: "sym_eval_ir ir = Some (s, laws)"
  shows "sym_leaves s \<subseteq> {..<length laws} \<and>
         denote_ir L ir = Some (out_law (table_of_laws L laws) (sem_sym_scalar s))"
proof -
  obtain ops ret_ssa ret_\<tau> where ir_eq: "ir = IRProg ops ret_ssa ret_\<tau>" by (cases ir) auto
  with ir_ok obtain ssa_s slots_s \<tau> where
    ops_ok: "sym_eval_ir_ops (Map.empty, Map.empty, []) ops = Some (ssa_s, slots_s, laws)" and
    ret_lookup: "ssa_s ret_ssa = Some (\<tau>, SymScalar s)" and
    ret_ty: "is_scalar_ty ret_\<tau>" "\<tau> = ret_\<tau>"
    by (auto simp: sym_eval_ir_def split: option.splits prod.splits ty.splits sym_val.splits if_splits)
  have l_emp: "lift_ir_env Map.empty Map.empty = Map.empty"
    and ls_emp: "sem_sym_env (lift_sym_ir Map.empty Map.empty) = Map.empty"
    and t_emp: "table_of_laws L [] = Map.empty"
    by (intro ext; auto simp: lift_ir_env_def lift_sym_ir_def sem_sym_env_def table_of_laws_def split: list.splits if_splits)+
  have eq0: "ir_state_equiv L (Map.empty, Map.empty, Map.empty) (Map.empty, Map.empty, [])"
    using l_emp ls_emp t_emp
    by (simp add: ir_state_equiv_def wf_ir_sym_state_def slots_compat_def obs_equiv_def)
  from sym_eval_ir_ops_sound[OF wfl eq0 ops_ok] obtain ssa slots \<Sigma> where
    dops: "denote_ir_ops L (Map.empty, Map.empty, Map.empty) ops = Some (ssa, slots, \<Sigma>)" and
    eq_end: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    by blast
  note f = ir_state_equiv_facts[OF wfl eq_end]
  from f(6) ret_lookup obtain v where
    ret1: "ssa ret_ssa = Some v" by (auto simp: domIff)
  from ret_ty obtain \<alpha> where a_eq: "ret_\<tau> = TScalar \<alpha>" by (cases ret_\<tau>) auto
  from f(1) ret_lookup a_eq ret_ty(2)
  have ts: "sym_scalar_has_type (length laws) s \<alpha>" unfolding wf_ir_sym_state_def by force
  from ts have sub_s: "sym_leaves s \<subseteq> {..<length laws}"
    by (cases \<alpha>) (auto simp: sym_has_leaf_iff)
  have h1r: "(lift_ir_env ssa slots) (ssa_vname ret_ssa) = Some v"
    and h2r: "(sem_sym_env (lift_sym_ir ssa_s slots_s)) (ssa_vname ret_ssa) = Some (VScalar (sem_sym_scalar s))"
    using ret1 ret_lookup by (simp_all add: sem_sym_env_def)
  have vt_r: "val_has_type (table_of_laws L laws) (VScalar (sem_sym_scalar s)) ret_\<tau>"
    using sym_val_has_type_val_has_type[of laws "SymScalar s" "TScalar \<alpha>" L] ts a_eq by simp
  from obs_equiv_val_has_type[OF f(3,4,5) h1r h2r vt_r] a_eq
  obtain a where v_eq: "v = VScalar a" and vt_a: "val_has_type \<Sigma> (VScalar a) ret_\<tau>"
    by (cases v) auto
  have out_eq: "out_law \<Sigma> a = out_law (table_of_laws L laws) (sem_sym_scalar s)"
  proof (cases a)
    case (SReal r)
    from f(5) have "shape_env (lift_ir_env ssa slots) (ssa_vname ret_ssa) =
                    shape_env (sem_sym_env (lift_sym_ir ssa_s slots_s)) (ssa_vname ret_ssa)"
      by (simp add: obs_equiv_def obs_def)
    with h1r h2r v_eq SReal have "sem_sym_scalar s = SReal r"
      by (cases "sem_sym_scalar s") (simp_all add: shape_env_def)
    with SReal show ?thesis by simp
  next
    case (SRV X)
    from f(5) have "shape_env (lift_ir_env ssa slots) (ssa_vname ret_ssa) =
                    shape_env (sem_sym_env (lift_sym_ir ssa_s slots_s)) (ssa_vname ret_ssa)"
      by (simp add: obs_equiv_def obs_def)
    with h1r h2r v_eq SRV obtain Y where s_eq: "sem_sym_scalar s = SRV Y"
      by (cases "sem_sym_scalar s") (simp_all add: shape_env_def)
    from out_law_eq_of_obs_equiv[OF f(3,4,5) h1r[unfolded v_eq SRV] h2r[unfolded s_eq]] s_eq SRV
    show ?thesis by simp
  qed
  from ir_eq dops ret1 v_eq ret_ty(1) vt_a out_eq sub_s
  show ?thesis by (simp add: denote_ir_def)
qed

end
