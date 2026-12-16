theory SymEvalAST
  imports SymTerm
begin

section \<open>Symbolic Surface-AST Evaluator and Soundness\<close>

text \<open>
  Symbolic evaluator for surface AST expressions, statements, and programs
  (\<open>sym_eval_ast_expr\<close>, \<open>sym_eval_ast_stmt\<close>, \<open>sym_eval_ast_stmts\<close>, \<open>sym_eval_ast\<close>)
  over \<open>sym_env\<close>, together with observational-equivalence soundness
  (\<open>sym_eval_ast_sound\<close>) via \<open>ObsEquiv\<close> and \<open>Abstraction\<close>.
\<close>

type_synonym sym_env = "vname \<Rightarrow> (ty \<times> sym_val) option"

fun sym_eval_ast_expr :: "sym_env \<Rightarrow> string list \<Rightarrow> ast_expr \<Rightarrow> (ty \<times> sym_val \<times> string list) option"
  and sym_eval_ast_list :: "sym_env \<Rightarrow> string list \<Rightarrow> ast_expr list \<Rightarrow> (scalar_ty list \<times> sym_scalar list \<times> string list) option" where
  "sym_eval_ast_expr _ laws (AEReal r) = Some (TScalar TReal, SymScalar (SymRat r), laws)"
| "sym_eval_ast_expr vm laws (AEVar x) = map_option (\<lambda>(\<tau>, sv). (\<tau>, sv, laws)) (vm x)"
| "sym_eval_ast_expr _ laws (AEDist k) = Some (TScalar TDist, SymScalar (SymLeaf (length laws)), laws @ [k])"
| "sym_eval_ast_expr vm laws (AEDistIndep e) =
    (case sym_eval_ast_expr vm laws e of
       Some (TScalar TDist, SymScalar s, laws1) \<Rightarrow>
         let (s', laws') = sym_fresh_scalar_inst s laws1 in
         Some (TScalar TDist, SymScalar s', laws')
     | _ \<Rightarrow> None)"
| "sym_eval_ast_expr vm laws (AEOp bop e1 e2) =
    (case sym_eval_ast_expr vm laws e1 of
       None \<Rightarrow> None
     | Some (\<tau>1, sv1, laws1) \<Rightarrow>
         (case sym_eval_ast_expr vm laws1 e2 of
            None \<Rightarrow> None
          | Some (\<tau>2, sv2, laws2) \<Rightarrow>
              map_option (\<lambda>(\<tau>, sv). (\<tau>, sv, laws2)) (sym_op_val \<tau>1 sv1 bop \<tau>2 sv2)))"
| "sym_eval_ast_expr vm laws (AEVec es) =
    (if es = [] then None
     else map_option (\<lambda>(\<alpha>s, ss, laws'). (TVec \<alpha>s, SymVec ss, laws')) (sym_eval_ast_list vm laws es))"
| "sym_eval_ast_list _ laws [] = Some ([], [], laws)"
| "sym_eval_ast_list vm laws (e # es) =
    (case sym_eval_ast_expr vm laws e of
       Some (TScalar \<alpha>, SymScalar s, laws1) \<Rightarrow>
         (case sym_eval_ast_list vm laws1 es of
            Some (\<alpha>s, ss, laws2) \<Rightarrow> Some (\<alpha> # \<alpha>s, s # ss, laws2)
          | None \<Rightarrow> None)
     | _ \<Rightarrow> None)"

fun sym_eval_ast_stmt :: "sym_env \<Rightarrow> string list \<Rightarrow> ast_stmt \<Rightarrow> (sym_env \<times> string list) option" where
  "sym_eval_ast_stmt vm laws (ASAssign x e) =
    map_option (\<lambda>(\<tau>, sv, laws1). (vm(x \<mapsto> (\<tau>, sv)), laws1)) (sym_eval_ast_expr vm laws e)"
| "sym_eval_ast_stmt vm laws (ASUpdate x bop e) =
    (case vm x of
       None \<Rightarrow> None
     | Some (\<tau>x, svx) \<Rightarrow>
         (case sym_eval_ast_expr vm laws e of
            None \<Rightarrow> None
          | Some (\<tau>e, sve, laws1) \<Rightarrow>
              if (bop = Mul \<or> bop = Div) \<and> \<not> is_scalar_ty \<tau>e then None
              else map_option (\<lambda>(\<tau>', sv'). (vm(x \<mapsto> (\<tau>', sv')), laws1))
                              (sym_op_val \<tau>x svx bop \<tau>e sve)))"
| "sym_eval_ast_stmt vm laws (ASExpr e) =
    map_option (\<lambda>(_, _, laws1). (vm, laws1)) (sym_eval_ast_expr vm laws e)"

fun sym_eval_ast_stmts :: "sym_env \<Rightarrow> string list \<Rightarrow> ast_stmt list \<Rightarrow> (sym_env \<times> string list) option" where
  "sym_eval_ast_stmts vm laws [] = Some (vm, laws)"
| "sym_eval_ast_stmts vm laws (s # ss) =
    (case sym_eval_ast_stmt vm laws s of
       None \<Rightarrow> None
     | Some (vm1, laws1) \<Rightarrow> sym_eval_ast_stmts vm1 laws1 ss)"

definition sym_eval_ast :: "ast_prog \<Rightarrow> (sym_scalar \<times> string list) option" where
  "sym_eval_ast p = (case p of AProg ss ret \<Rightarrow>
    (case sym_eval_ast_stmts Map.empty [] ss of
       None \<Rightarrow> None
     | Some (vm, laws) \<Rightarrow>
         (case sym_eval_ast_expr vm laws ret of
            Some (TScalar _, SymScalar s, laws') \<Rightarrow> Some (s, laws')
          | _ \<Rightarrow> None)))"

section \<open>Symbolic Environments and Fresh-Variable Observational Equivalence\<close>

definition wf_sym_env :: "nat \<Rightarrow> sym_env \<Rightarrow> bool" where
  "wf_sym_env n vm \<longleftrightarrow> finite (dom vm) \<and> (\<forall>x \<tau> sv. vm x = Some (\<tau>, sv) \<longrightarrow> sym_val_has_type n sv \<tau>)"

lemma wf_sym_env_mono:
  assumes "wf_sym_env n vm" "n \<le> m"
  shows "wf_sym_env m vm"
  using assms sym_val_has_type_mono[OF _ assms(2)] unfolding wf_sym_env_def by blast

definition sem_sym_env :: "sym_env \<Rightarrow> val_env" where
  "sem_sym_env vm x = map_option (\<lambda>(_, sv). sem_sym_val sv) (vm x)"

lemma dom_sem_sym_env[simp]: "dom (sem_sym_env vm) = dom vm"
  by (auto simp: sem_sym_env_def dom_def)

lemma sem_sym_env_upd[simp]:
  "sem_sym_env (vm(x \<mapsto> (\<tau>, sv))) = (sem_sym_env vm)(x \<mapsto> sem_sym_val sv)"
  by (intro ext) (auto simp: sem_sym_env_def fun_upd_def)

lemma wf_state_sem_sym_env:
  assumes "wf_law_env L" "wf_sym_env (length laws) vm"
  shows "wf_state (sem_sym_env vm) (table_of_laws L laws)"
proof -
  from assms(2) have fin: "finite (dom vm)" and wt: "\<forall>x \<tau> sv. vm x = Some (\<tau>, sv) \<longrightarrow> sym_val_has_type (length laws) sv \<tau>"
    unfolding wf_sym_env_def by simp_all
  have "\<forall>x v. sem_sym_env vm x = Some v \<longrightarrow> wf_val v \<and> reads_only_val (dom (table_of_laws L laws)) v"
  proof (intro allI impI)
    fix x v assume "sem_sym_env vm x = Some v"
    then obtain \<tau> sv where "vm x = Some (\<tau>, sv)" and veq: "v = sem_sym_val sv"
      by (auto simp: sem_sym_env_def)
    with wt have "sym_val_has_type (length laws) sv \<tau>" by blast
    from val_has_type_imp_wf[OF sym_val_has_type_val_has_type[OF this]] veq
    show "wf_val v \<and> reads_only_val (dom (table_of_laws L laws)) v" by simp
  qed
  with assms(1) fin show ?thesis unfolding wf_state_def by simp
qed

lemma sym_eval_ast_names:
  "sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws') \<Longrightarrow> expr_names (interp_expr L e) \<subseteq> dom vm"
proof (induction e arbitrary: laws \<tau> sv laws')
  case (AEVar x)
  then show ?case by auto
next
  case (AEDistIndep e)
  then show ?case by (auto simp: Let_def split: option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
next
  case (AEOp bop e1 e2)
  then show ?case by (auto split: option.splits prod.splits)
next
  case (AEVec es)
  from AEVec.prems obtain \<alpha>s ss where
    rl: "sym_eval_ast_list vm laws es = Some (\<alpha>s, ss, laws')"
    by (auto split: if_splits option.splits prod.splits)
  have "(\<Union>e \<in> set es. expr_names (interp_expr L e)) \<subseteq> dom vm"
    using AEVec.IH rl
  proof (induction es arbitrary: laws \<alpha>s ss laws')
    case Nil
    then show ?case by simp
  next
    case (Cons e es')
    from Cons.prems(2) obtain \<alpha> s laws1 \<alpha>s' ss' where
      re: "sym_eval_ast_expr vm laws e = Some (TScalar \<alpha>, SymScalar s, laws1)" and
      rest: "sym_eval_ast_list vm laws1 es' = Some (\<alpha>s', ss', laws')"
      by (auto split: option.splits prod.splits ty.splits sym_val.splits)
    from Cons.prems(1)[of e, OF _ re] Cons.IH[OF _ rest] Cons.prems(1)
    show ?case by auto
  qed
  then show ?case by simp
qed simp_all

lemma sym_eval_ast_list_names:
  assumes "sym_eval_ast_list vm laws es = Some (\<alpha>s, ss, laws')"
  shows "(\<Union>e \<in> set es. expr_names (interp_expr L e)) \<subseteq> dom vm"
  using assms
proof (induction es arbitrary: laws \<alpha>s ss laws')
  case Nil
  then show ?case by simp
next
  case (Cons e es')
  from Cons.prems obtain \<alpha> s laws1 \<alpha>s' ss' where
    re: "sym_eval_ast_expr vm laws e = Some (TScalar \<alpha>, SymScalar s, laws1)" and
    rest: "sym_eval_ast_list vm laws1 es' = Some (\<alpha>s', ss', laws')"
    by (auto split: option.splits prod.splits ty.splits sym_val.splits)
  from sym_eval_ast_names[OF re] Cons.IH[OF rest]
  show ?case by auto
qed

lemma sym_eval_ast_expr_upd_fresh:
  "sym_eval_ast_expr vm laws e = Some res \<Longrightarrow> x \<notin> dom vm \<Longrightarrow>
     sym_eval_ast_expr (vm(x \<mapsto> v)) laws e = Some res"
proof (induction e arbitrary: laws res)
  case (AEVar y)
  then show ?case by (auto split: if_splits)
next
  case (AEDistIndep e)
  then show ?case
    by (auto simp: Let_def simp del: sym_fresh_scalar_inst.simps
             split: option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
next
  case (AEOp bop e1 e2)
  then show ?case by (auto split: option.splits prod.splits)
next
  case (AEVec es)
  from AEVec.prems(1) obtain \<alpha>s ss laws' where ne: "es \<noteq> []"
    and rl: "sym_eval_ast_list vm laws es = Some (\<alpha>s, ss, laws')"
    and res_eq: "res = (TVec \<alpha>s, SymVec ss, laws')"
    by (auto split: if_splits option.splits prod.splits)
  have list_ok: "sym_eval_ast_list (vm(x \<mapsto> v)) laws es = Some (\<alpha>s, ss, laws')"
    using AEVec.IH rl
  proof (induction es arbitrary: laws \<alpha>s ss laws')
    case Nil
    then show ?case by simp
  next
    case (Cons e es')
    from Cons.prems(2) obtain \<alpha> s laws1 \<alpha>s' ss' where
      re: "sym_eval_ast_expr vm laws e = Some (TScalar \<alpha>, SymScalar s, laws1)" and
      rest: "sym_eval_ast_list vm laws1 es' = Some (\<alpha>s', ss', laws')" and
      eqs: "\<alpha>s = \<alpha> # \<alpha>s'" "ss = s # ss'"
      by (auto split: option.splits prod.splits ty.splits sym_val.splits)
    from Cons.prems(1)[of e, OF _ re AEVec.prems(2)] Cons.IH[OF _ rest] Cons.prems(1) eqs
    show ?case by (auto simp: fun_upd_def)
  qed
  with ne res_eq show ?case by (simp add: fun_upd_def)
qed simp_all

lemma sym_eval_ast_list_upd_fresh:
  assumes "sym_eval_ast_list vm laws es = Some lres" "x \<notin> dom vm"
  shows "sym_eval_ast_list (vm(x \<mapsto> v)) laws es = Some lres"
  using assms(1)
proof (induction es arbitrary: laws lres)
  case Nil
  then show ?case by simp
next
  case (Cons e es')
  from Cons.prems obtain \<alpha> s laws1 \<alpha>s' ss' laws' where
    re: "sym_eval_ast_expr vm laws e = Some (TScalar \<alpha>, SymScalar s, laws1)" and
    rest: "sym_eval_ast_list vm laws1 es' = Some (\<alpha>s', ss', laws')" and
    eqs: "lres = (\<alpha> # \<alpha>s', s # ss', laws')"
    by (auto split: option.splits prod.splits ty.splits sym_val.splits)
  from sym_eval_ast_expr_upd_fresh[OF re assms(2), of v] Cons.IH[OF rest] eqs
  show ?case by (auto simp: fun_upd_def)
qed

definition fresh_val_equiv :: "val_env \<Rightarrow> val \<Rightarrow> law_table \<Rightarrow> val \<Rightarrow> law_table \<Rightarrow> bool" where
  "fresh_val_equiv \<eta> v1 \<Sigma>1 v2 \<Sigma>2 \<longleftrightarrow>
     (\<forall>\<zeta>. \<zeta> \<notin> dom \<eta> \<longrightarrow>
        (\<eta>(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>(\<zeta> \<mapsto> v2), \<Sigma>2) \<and>
        wf_state (\<eta>(\<zeta> \<mapsto> v1)) \<Sigma>1 \<and> wf_state (\<eta>(\<zeta> \<mapsto> v2)) \<Sigma>2)"

lemma fresh_val_equiv_witness:
  assumes "finite (dom \<eta>)" "fresh_val_equiv \<eta> v1 \<Sigma>1 v2 \<Sigma>2"
  shows "\<exists>\<zeta>. \<zeta> \<notin> dom \<eta> \<and>
              (\<eta>(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>(\<zeta> \<mapsto> v2), \<Sigma>2) \<and>
              wf_state (\<eta>(\<zeta> \<mapsto> v1)) \<Sigma>1 \<and> wf_state (\<eta>(\<zeta> \<mapsto> v2)) \<Sigma>2"
  using assms ex_fresh_vname[OF assms(1)] unfolding fresh_val_equiv_def by blast

lemma fresh_val_equiv_wf_table:
  assumes "finite (dom \<eta>)" "fresh_val_equiv \<eta> v1 \<Sigma>1 v2 \<Sigma>2"
  shows "wf_table \<Sigma>1 \<and> wf_table \<Sigma>2"
  using fresh_val_equiv_witness[OF assms] unfolding wf_state_def by blast

lemma fresh_val_equiv_shape:
  assumes "finite (dom \<eta>)" "fresh_val_equiv \<eta> v1 \<Sigma>1 v2 \<Sigma>2"
  shows "shape_val v1 = shape_val v2"
proof -
  from fresh_val_equiv_witness[OF assms] obtain \<zeta> where
    eq: "(\<eta>(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>(\<zeta> \<mapsto> v2), \<Sigma>2)" by blast
  from eq have "shape_env (\<eta>(\<zeta> \<mapsto> v1)) \<zeta> = shape_env (\<eta>(\<zeta> \<mapsto> v2)) \<zeta>"
    by (simp add: obs_equiv_def obs_def)
  then show ?thesis by (simp add: shape_env_def)
qed

lemma obs_equiv_fresh_to_x:
  assumes fin: "finite (dom \<eta>)"
    and fve: "fresh_val_equiv \<eta> v1 \<Sigma>1 v2 \<Sigma>2"
    and nev: "v1 \<noteq> VVec []"
  shows "(\<eta>(x \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>(x \<mapsto> v2), \<Sigma>2) \<and>
         wf_state (\<eta>(x \<mapsto> v1)) \<Sigma>1 \<and> wf_state (\<eta>(x \<mapsto> v2)) \<Sigma>2"
proof (cases "x \<in> dom \<eta>")
  case False
  with fve show ?thesis unfolding fresh_val_equiv_def by blast
next
  case True
  from ex_fresh_vname[OF fin] obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>" by blast
  from fve[unfolded fresh_val_equiv_def, rule_format, OF zn]
  have eqz: "(\<eta>(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>(\<zeta> \<mapsto> v2), \<Sigma>2)"
    and wf1z: "wf_state (\<eta>(\<zeta> \<mapsto> v1)) \<Sigma>1"
    and wf2z: "wf_state (\<eta>(\<zeta> \<mapsto> v2)) \<Sigma>2"
    by blast+
  have zne: "\<zeta> \<noteq> x" using zn True by auto
  have u1: "(\<eta>(\<zeta> \<mapsto> v1))(x := None) = (\<eta>(x := None))(\<zeta> \<mapsto> v1)"
    and u2: "(\<eta>(\<zeta> \<mapsto> v2))(x := None) = (\<eta>(x := None))(\<zeta> \<mapsto> v2)"
    using zne by (intro ext; auto simp: fun_upd_def)+
  from obs_equiv_forgetting[OF wf1z wf2z eqz, of x, unfolded u1 u2]
  have eq_fx: "((\<eta>(x := None))(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> ((\<eta>(x := None))(\<zeta> \<mapsto> v2), \<Sigma>2)"
    and wf1_fx: "wf_state ((\<eta>(x := None))(\<zeta> \<mapsto> v1)) \<Sigma>1"
    and wf2_fx: "wf_state ((\<eta>(x := None))(\<zeta> \<mapsto> v2)) \<Sigma>2"
    by blast+
  have zn_fx: "\<zeta> \<notin> dom (\<eta>(x := None))" using zn by simp
  from obs_equiv_forget_fresh[OF wf1_fx wf2_fx eq_fx zn_fx zn_fx]
  have wf1_base: "wf_state (\<eta>(x := None)) \<Sigma>1"
    and wf2_base: "wf_state (\<eta>(x := None)) \<Sigma>2" by blast+
  have rep_x: "\<And>v. (\<eta>(x := None))(x \<mapsto> v) = \<eta>(x \<mapsto> v)"
    by (intro ext) (auto simp: fun_upd_def)
  from obs_equiv_replace_var[OF wf1_base wf2_base eq_fx wf1_fx wf2_fx zn_fx zn_fx zne nev, unfolded rep_x]
  show ?thesis .
qed

section \<open>Expression Soundness Helpers\<close>

definition sym_eval_expr_rel ::
  "law_env \<Rightarrow> sym_env \<Rightarrow> string list \<Rightarrow> ast_expr \<Rightarrow> ty \<Rightarrow> sym_val \<Rightarrow> string list \<Rightarrow> bool" where
  "sym_eval_expr_rel L vm laws e \<tau> sv laws' \<longleftrightarrow>
     length laws \<le> length laws' \<and>
     sym_val_has_type (length laws') sv \<tau> \<and>
     (\<exists>v \<Sigma>'. denote_e (sem_sym_env vm) (table_of_laws L laws) (interp_expr L e) = Some (v, \<Sigma>') \<and>
              wf_table \<Sigma>' \<and>
              fresh_val_equiv (sem_sym_env vm) v \<Sigma>' (sem_sym_val sv) (table_of_laws L laws'))"

definition sym_eval_vec_rel ::
  "law_env \<Rightarrow> sym_env \<Rightarrow> string list \<Rightarrow> ast_expr list \<Rightarrow> scalar_ty list \<Rightarrow> sym_scalar list \<Rightarrow> string list \<Rightarrow> bool" where
  "sym_eval_vec_rel L vm laws es \<alpha>s ss laws' \<longleftrightarrow>
     length laws \<le> length laws' \<and>
     ss \<noteq> [] \<and> list_all2 (sym_scalar_has_type (length laws')) ss \<alpha>s \<and>
     (\<exists>as \<Sigma>'. denote_e_list (sem_sym_env vm) (table_of_laws L laws) (map (interp_expr L) es) = Some (as, \<Sigma>') \<and>
              wf_table \<Sigma>' \<and>
              fresh_val_equiv (sem_sym_env vm) (VVec as) \<Sigma>' (VVec (map sem_sym_scalar ss)) (table_of_laws L laws'))"

lemma sym_eval_ast_dist_indep_sound:
  assumes wfl: "wf_law_env L"
    and wfv: "wf_sym_env (length laws) vm"
    and rel_e: "sym_eval_expr_rel L vm laws e (TScalar TDist) (SymScalar s) laws1"
    and srep: "sym_fresh_scalar_inst s laws1 = (s', laws')"
  shows "sym_eval_expr_rel L vm laws (AEDistIndep e) (TScalar TDist) (SymScalar s') laws'"
proof -
  from rel_e obtain v1 \<Sigma>1 where
    l1: "length laws \<le> length laws1" and
    t1: "sym_val_has_type (length laws1) (SymScalar s) (TScalar TDist)" and
    de1: "denote_e (sem_sym_env vm) (table_of_laws L laws) (interp_expr L e) = Some (v1, \<Sigma>1)" and
    fve1: "fresh_val_equiv (sem_sym_env vm) v1 \<Sigma>1 (sem_sym_val (SymScalar s)) (table_of_laws L laws1)"
    unfolding sym_eval_expr_rel_def by blast
  from t1 have ts: "sym_scalar_has_type (length laws1) s TDist" by simp
  from ts have hl: "sym_has_leaf s" and sub_s: "sym_leaves s \<subseteq> {..<length laws1}" by simp_all
  from hl have sem_s: "sem_sym_scalar s = SRV (eval_sym_err s)" by (simp add: sem_sym_scalar_def)
  from sym_fresh_scalar_inst_type[OF ts srep]
  have l2: "length laws1 \<le> length laws'" and ts': "sym_scalar_has_type (length laws') s' TDist" by blast+
  from wfv have fin_vm: "finite (dom vm)" unfolding wf_sym_env_def by simp
  from fresh_val_equiv_shape[OF _ fve1] fin_vm sem_s
  have "shape_val v1 = shape_val (VScalar (SRV (eval_sym_err s)))" by simp
  then obtain a1 where v1_eq_a: "v1 = VScalar a1" and sha1: "shape_scalar a1 = ShRV"
    by (cases v1) auto
  from sha1 obtain X1 where a1_eq: "a1 = SRV X1" by (cases a1) simp_all
  from v1_eq_a a1_eq have v1_eq: "v1 = VScalar (SRV X1)" by simp
  let ?s1 = "fresh_inst \<Sigma>1"
  let ?\<Sigma>1' = "\<Sigma>1(?s1 \<mapsto> out_law \<Sigma>1 (SRV X1))"
  let ?v = "VScalar (SRV (proj_inst ?s1))"
  from de1 v1_eq
  have de_indep: "denote_e (sem_sym_env vm) (table_of_laws L laws) (interp_expr L (AEDistIndep e)) = Some (?v, ?\<Sigma>1')"
    by (simp add: Let_def)
  have wf_st1: "wf_state (sem_sym_env vm) (table_of_laws L laws1)"
    by (rule wf_state_sem_sym_env[OF wfl wf_sym_env_mono[OF wfv l1]])
  let ?s2 = "fresh_inst (table_of_laws L laws1)"
  let ?\<Sigma>2' = "(table_of_laws L laws1)(?s2 \<mapsto> out_law (table_of_laws L laws1) (SRV (eval_sym_err s)))"
  let ?a2 = "SRV (proj_inst ?s2)"
  have rep2: "fresh_scalar_inst (table_of_laws L laws1) (sem_sym_scalar s) = (?a2, ?\<Sigma>2')"
    by (simp add: sem_s Let_def)
  have fve': "fresh_val_equiv (sem_sym_env vm) ?v ?\<Sigma>1' (sem_sym_val (SymScalar s')) (table_of_laws L laws')"
    unfolding fresh_val_equiv_def
  proof (intro allI impI)
    fix \<zeta> assume zn: "\<zeta> \<notin> dom (sem_sym_env vm)"
    from fin_vm have "finite (insert \<zeta> (dom vm))" by simp
    from ex_fresh_vname[OF this] obtain \<zeta>a where zan: "\<zeta>a \<notin> dom (sem_sym_env vm)" and zaz: "\<zeta>a \<noteq> \<zeta>" by auto
    from fve1[unfolded fresh_val_equiv_def, rule_format, OF zan]
    have eq_a: "((sem_sym_env vm)(\<zeta>a \<mapsto> v1), \<Sigma>1) \<approx> ((sem_sym_env vm)(\<zeta>a \<mapsto> sem_sym_val (SymScalar s)), table_of_laws L laws1)"
      and wf1_a: "wf_state ((sem_sym_env vm)(\<zeta>a \<mapsto> v1)) \<Sigma>1"
      and wf2_a: "wf_state ((sem_sym_env vm)(\<zeta>a \<mapsto> sem_sym_val (SymScalar s))) (table_of_laws L laws1)"
      by blast+
    have h1a: "((sem_sym_env vm)(\<zeta>a \<mapsto> v1)) \<zeta>a = Some (VScalar (SRV X1))" using v1_eq by simp
    have h2a: "((sem_sym_env vm)(\<zeta>a \<mapsto> sem_sym_val (SymScalar s))) \<zeta>a = Some (VScalar (SRV (eval_sym_err s)))"
      using sem_s by simp
    from zn zaz have zn_a: "\<zeta> \<notin> dom ((sem_sym_env vm)(\<zeta>a \<mapsto> v1))" by simp
    from A3_dist_indep_step[OF wf1_a wf2_a eq_a h1a h2a zn_a refl refl refl refl]
    have eq_step: "((sem_sym_env vm)(\<zeta>a \<mapsto> v1, \<zeta> \<mapsto> ?v), ?\<Sigma>1') \<approx>
                   ((sem_sym_env vm)(\<zeta>a \<mapsto> sem_sym_val (SymScalar s), \<zeta> \<mapsto> VScalar ?a2), ?\<Sigma>2')"
      and wf1_s: "wf_state ((sem_sym_env vm)(\<zeta>a \<mapsto> v1, \<zeta> \<mapsto> ?v)) ?\<Sigma>1'"
      and wf2_s: "wf_state ((sem_sym_env vm)(\<zeta>a \<mapsto> sem_sym_val (SymScalar s), \<zeta> \<mapsto> VScalar ?a2)) ?\<Sigma>2'"
      by blast+
    from obs_equiv_forget_fresh_upd[OF wf1_s wf2_s eq_step zan zan zaz]
    have eq12: "((sem_sym_env vm)(\<zeta> \<mapsto> ?v), ?\<Sigma>1') \<approx> ((sem_sym_env vm)(\<zeta> \<mapsto> VScalar ?a2), ?\<Sigma>2')"
      and wf1_f: "wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> ?v)) ?\<Sigma>1'" by blast+
    from sym_fresh_scalar_inst_sound[OF wfl wf_st1 sub_s srep rep2, of \<zeta>]
    have eq23: "((sem_sym_env vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar s')), table_of_laws L laws') \<approx>
                ((sem_sym_env vm)(\<zeta> \<mapsto> VScalar ?a2), ?\<Sigma>2')"
      and wf2_f: "wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar s'))) (table_of_laws L laws')"
      by blast+
    from eq12 eq23 wf1_f wf2_f show "((sem_sym_env vm)(\<zeta> \<mapsto> ?v), ?\<Sigma>1') \<approx>
         ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val (SymScalar s')), table_of_laws L laws') \<and>
         wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> ?v)) ?\<Sigma>1' \<and>
         wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val (SymScalar s'))) (table_of_laws L laws')"
      by (simp add: obs_equiv_def)
  qed
  from fresh_val_equiv_wf_table[OF _ fve'] fin_vm have wft': "wf_table ?\<Sigma>1'" by simp
  from l1 l2 ts' de_indep wft' fve'
  show ?thesis unfolding sym_eval_expr_rel_def by (intro conjI exI[of _ ?v] exI[of _ ?\<Sigma>1']) simp_all
qed

lemma sym_eval_ast_op_sound:
  assumes wfl: "wf_law_env L"
    and wfv: "wf_sym_env (length laws) vm"
    and rel_e1: "sym_eval_expr_rel L vm laws e1 \<tau>1 sv1 laws1"
    and r2: "sym_eval_ast_expr vm laws1 e2 = Some (\<tau>2, sv2, laws')"
    and ih_e2: "\<And>vm' laws' \<tau>' sv' laws''. wf_sym_env (length laws') vm' \<Longrightarrow>
                  sym_eval_ast_expr vm' laws' e2 = Some (\<tau>', sv', laws'') \<Longrightarrow>
                  sym_eval_expr_rel L vm' laws' e2 \<tau>' sv' laws''"
    and rop: "sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 = Some (\<tau>, sv)"
  shows "sym_eval_expr_rel L vm laws (AEOp bop e1 e2) \<tau> sv laws'"
proof -
  from rel_e1 obtain v1 \<Sigma>1 where
    l1: "length laws \<le> length laws1" and t1: "sym_val_has_type (length laws1) sv1 \<tau>1" and
    de1: "denote_e (sem_sym_env vm) (table_of_laws L laws) (interp_expr L e1) = Some (v1, \<Sigma>1)" and
    fve1: "fresh_val_equiv (sem_sym_env vm) v1 \<Sigma>1 (sem_sym_val sv1) (table_of_laws L laws1)"
    unfolding sym_eval_expr_rel_def by blast
  from wf_sym_env_mono[OF wfv l1] have vm1: "wf_sym_env (length laws1) vm" .
  from wfv have fin_vm: "finite (dom vm)" unfolding wf_sym_env_def by simp
  have step_e2:
    "\<exists>v2 \<Sigma>2 v.
       denote_e (sem_sym_env vm) \<Sigma>1 (interp_expr L e2) = Some (v2, \<Sigma>2) \<and>
       op_val v1 bop v2 = Some v \<and>
       wf_table \<Sigma>2 \<and>
       length laws1 \<le> length laws' \<and> sym_val_has_type (length laws') sv2 \<tau>2 \<and>
       (\<forall>\<zeta>. \<zeta> \<notin> {\<zeta>1, \<zeta>2} \<union> dom vm \<longrightarrow>
            ((sem_sym_env vm)(\<zeta> \<mapsto> v), \<Sigma>2) \<approx>
            ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv), table_of_laws L laws') \<and>
            wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> v)) \<Sigma>2 \<and>
            wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv)) (table_of_laws L laws'))"
    if z1n: "\<zeta>1 \<notin> dom vm" and z2n: "\<zeta>2 \<notin> insert \<zeta>1 (dom vm)" for \<zeta>1 \<zeta>2
  proof -
    let ?vm1 = "vm(\<zeta>1 \<mapsto> (\<tau>1, sv1))"
    from vm1 t1 fin_vm have wfv1: "wf_sym_env (length laws1) ?vm1"
      unfolding wf_sym_env_def by auto
    from sym_eval_ast_expr_upd_fresh[OF r2 z1n]
    have r2_1: "sym_eval_ast_expr ?vm1 laws1 e2 = Some (\<tau>2, sv2, laws')" .
    from ih_e2[OF wfv1 r2_1] obtain v2_sym \<Sigma>2_sym where
      l2: "length laws1 \<le> length laws'" and t2: "sym_val_has_type (length laws') sv2 \<tau>2" and
      de2_sym: "denote_e (sem_sym_env ?vm1) (table_of_laws L laws1) (interp_expr L e2) = Some (v2_sym, \<Sigma>2_sym)" and
      fve2: "fresh_val_equiv (sem_sym_env ?vm1) v2_sym \<Sigma>2_sym (sem_sym_val sv2) (table_of_laws L laws')"
      unfolding sym_eval_expr_rel_def by blast
    have z1n_sem: "\<zeta>1 \<notin> dom (sem_sym_env vm)" using z1n by simp
    from fve1[unfolded fresh_val_equiv_def, rule_format, OF z1n_sem]
    have eq_1: "((sem_sym_env vm)(\<zeta>1 \<mapsto> v1), \<Sigma>1) \<approx> (sem_sym_env ?vm1, table_of_laws L laws1)"
      and wf_1a: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> v1)) \<Sigma>1"
      and wf_1b: "wf_state (sem_sym_env ?vm1) (table_of_laws L laws1)" by simp_all
    from A3_expr_abstraction(1)[OF wf_1a wf_1b eq_1, of "interp_expr L e2"] de2_sym
    obtain v2 \<Sigma>2 where de2_upd: "denote_e ((sem_sym_env vm)(\<zeta>1 \<mapsto> v1)) \<Sigma>1 (interp_expr L e2) = Some (v2, \<Sigma>2)"
      by auto
    from sym_eval_ast_names[OF r2, of L] z1n
    have agree: "\<forall>y \<in> expr_names (interp_expr L e2). ((sem_sym_env vm)(\<zeta>1 \<mapsto> v1)) y = sem_sym_env vm y"
      by auto
    from denote_e_names_agree[OF agree, of \<Sigma>1] de2_upd
    have de2: "denote_e (sem_sym_env vm) \<Sigma>1 (interp_expr L e2) = Some (v2, \<Sigma>2)"
      by (simp add: fun_upd_def)
    have z2_n1: "\<zeta>2 \<notin> dom (sem_sym_env ?vm1)" and z2_na: "\<zeta>2 \<notin> dom ((sem_sym_env vm)(\<zeta>1 \<mapsto> v1))"
      using z2n by simp_all
    from A3_expr_abstraction(2)[OF wf_1a wf_1b eq_1 de2_upd de2_sym z2_na]
    have eq_2a: "((sem_sym_env vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2), \<Sigma>2) \<approx> ((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> v2_sym), \<Sigma>2_sym)"
      and wf_2a: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2)) \<Sigma>2" by blast+
    from fve2[unfolded fresh_val_equiv_def, rule_format, OF z2_n1]
    have eq_2b: "((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> v2_sym), \<Sigma>2_sym) \<approx>
                 ((sem_sym_env vm)(\<zeta>1 \<mapsto> sem_sym_val sv1, \<zeta>2 \<mapsto> sem_sym_val sv2), table_of_laws L laws')"
      and wf_2b: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> sem_sym_val sv1, \<zeta>2 \<mapsto> sem_sym_val sv2)) (table_of_laws L laws')"
      by simp_all
    from eq_2a eq_2b
    have eq_comb: "((sem_sym_env vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2), \<Sigma>2) \<approx>
                   ((sem_sym_env vm)(\<zeta>1 \<mapsto> sem_sym_val sv1, \<zeta>2 \<mapsto> sem_sym_val sv2), table_of_laws L laws')"
      by (simp add: obs_equiv_def)
    from sym_op_val_sound[OF rop sym_val_has_type_mono[OF t1 l2] t2]
    have opv2: "op_val (sem_sym_val sv1) bop (sem_sym_val sv2) = Some (sem_sym_val sv)" by blast
    have z12_ne: "\<zeta>1 \<noteq> \<zeta>2" using z2n by auto
    have h11: "((sem_sym_env vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2)) \<zeta>1 = Some v1"
      and h12: "((sem_sym_env vm)(\<zeta>1 \<mapsto> sem_sym_val sv1, \<zeta>2 \<mapsto> sem_sym_val sv2)) \<zeta>1 = Some (sem_sym_val sv1)"
      and h21: "((sem_sym_env vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2)) \<zeta>2 = Some v2"
      and h22: "((sem_sym_env vm)(\<zeta>1 \<mapsto> sem_sym_val sv1, \<zeta>2 \<mapsto> sem_sym_val sv2)) \<zeta>2 = Some (sem_sym_val sv2)"
      using z12_ne by simp_all
    from fin_vm have "finite ({\<zeta>1, \<zeta>2} \<union> dom vm)" by simp
    from ex_fresh_vname[OF this] obtain \<zeta>3 where z3n: "\<zeta>3 \<notin> dom ((sem_sym_env vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2))" by auto
    from A3_op_val_computing(1)[OF wf_2a wf_2b eq_comb h11 h12 h21 h22 z3n, of bop] opv2
    obtain v where opv1: "op_val v1 bop v2 = Some v" by auto
    have wft2: "wf_table \<Sigma>2" using wf_2a unfolding wf_state_def by simp
    have all_sub: "((sem_sym_env vm)(\<zeta> \<mapsto> v), \<Sigma>2) \<approx>
                   ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv), table_of_laws L laws') \<and>
                   wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> v)) \<Sigma>2 \<and>
                   wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv)) (table_of_laws L laws')"
      if zn: "\<zeta> \<notin> {\<zeta>1, \<zeta>2} \<union> dom vm" for \<zeta>
    proof -
      from zn have zn': "\<zeta> \<notin> dom ((sem_sym_env vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2))" by simp
      from A3_op_val_computing(2)[OF wf_2a wf_2b eq_comb h11 h12 h21 h22 zn' opv1 opv2]
      have eq_c: "((sem_sym_env vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2, \<zeta> \<mapsto> v), \<Sigma>2) \<approx>
                  ((sem_sym_env vm)(\<zeta>1 \<mapsto> sem_sym_val sv1, \<zeta>2 \<mapsto> sem_sym_val sv2, \<zeta> \<mapsto> sem_sym_val sv), table_of_laws L laws')"
        and wf1_c: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2, \<zeta> \<mapsto> v)) \<Sigma>2"
        and wf2_c: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> sem_sym_val sv1, \<zeta>2 \<mapsto> sem_sym_val sv2, \<zeta> \<mapsto> sem_sym_val sv)) (table_of_laws L laws')"
        by blast+
      have z2_n': "\<zeta>2 \<notin> dom ((sem_sym_env vm)(\<zeta>1 \<mapsto> v1))"
        and z2_n'2: "\<zeta>2 \<notin> dom ((sem_sym_env vm)(\<zeta>1 \<mapsto> sem_sym_val sv1))"
        and z2_ne: "\<zeta>2 \<noteq> \<zeta>" and z1_ne: "\<zeta>1 \<noteq> \<zeta>"
        using z2n zn by auto
      from obs_equiv_forget_fresh_upd[OF wf1_c wf2_c eq_c z2_n' z2_n'2 z2_ne]
      have eq_f1: "((sem_sym_env vm)(\<zeta>1 \<mapsto> v1, \<zeta> \<mapsto> v), \<Sigma>2) \<approx>
                   ((sem_sym_env vm)(\<zeta>1 \<mapsto> sem_sym_val sv1, \<zeta> \<mapsto> sem_sym_val sv), table_of_laws L laws')"
        and wf1_f1: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> v1, \<zeta> \<mapsto> v)) \<Sigma>2"
        and wf2_f1: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> sem_sym_val sv1, \<zeta> \<mapsto> sem_sym_val sv)) (table_of_laws L laws')"
        by blast+
      from obs_equiv_forget_fresh_upd[OF wf1_f1 wf2_f1 eq_f1 z1n_sem z1n_sem z1_ne]
      show ?thesis .
    qed
    have all_sub': "\<forall>\<zeta>. \<zeta> \<notin> {\<zeta>1, \<zeta>2} \<union> dom vm \<longrightarrow>
                ((sem_sym_env vm)(\<zeta> \<mapsto> v), \<Sigma>2) \<approx>
                ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv), table_of_laws L laws') \<and>
                wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> v)) \<Sigma>2 \<and>
                wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv)) (table_of_laws L laws')"
      using all_sub by blast
    from de2 opv1 wft2 l2 t2 all_sub'
    show ?thesis by (intro conjI exI[of _ v2] exI[of _ \<Sigma>2] exI[of _ v])
  qed
  from ex_fresh_vname[OF fin_vm] obtain \<zeta>1_0 where z1_0: "\<zeta>1_0 \<notin> dom vm" by blast
  from fin_vm have "finite (insert \<zeta>1_0 (dom vm))" by simp
  from ex_fresh_vname[OF this] obtain \<zeta>2_0 where z2_0: "\<zeta>2_0 \<notin> insert \<zeta>1_0 (dom vm)" by blast
  from step_e2[OF z1_0 z2_0] obtain v2 \<Sigma>2 v where
    de2: "denote_e (sem_sym_env vm) \<Sigma>1 (interp_expr L e2) = Some (v2, \<Sigma>2)" and
    opv: "op_val v1 bop v2 = Some v" and
    wft2: "wf_table \<Sigma>2" and
    l2: "length laws1 \<le> length laws'" and
    t2: "sym_val_has_type (length laws') sv2 \<tau>2"
    by blast
  have fve': "fresh_val_equiv (sem_sym_env vm) v \<Sigma>2 (sem_sym_val sv) (table_of_laws L laws')"
    unfolding fresh_val_equiv_def
  proof (intro allI impI)
    fix \<zeta> assume zn: "\<zeta> \<notin> dom (sem_sym_env vm)"
    from fin_vm have "finite (insert \<zeta> (dom vm))" by simp
    from ex_fresh_vname[OF this] obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom vm" and z1z: "\<zeta>1 \<noteq> \<zeta>" by auto
    from fin_vm have "finite (insert \<zeta> (insert \<zeta>1 (dom vm)))" by simp
    from ex_fresh_vname[OF this] obtain \<zeta>2 where z2n: "\<zeta>2 \<notin> insert \<zeta>1 (dom vm)" and z2z: "\<zeta>2 \<noteq> \<zeta>" by auto
    from step_e2[OF z1n z2n] obtain v2' \<Sigma>2' v' where
      de2': "denote_e (sem_sym_env vm) \<Sigma>1 (interp_expr L e2) = Some (v2', \<Sigma>2')" and
      opv': "op_val v1 bop v2' = Some v'" and
      all_sub: "\<forall>\<zeta>. \<zeta> \<notin> {\<zeta>1, \<zeta>2} \<union> dom vm \<longrightarrow>
                  ((sem_sym_env vm)(\<zeta> \<mapsto> v'), \<Sigma>2') \<approx>
                  ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv), table_of_laws L laws') \<and>
                  wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> v')) \<Sigma>2' \<and>
                  wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv)) (table_of_laws L laws')"
      by blast
    from de2 de2' opv opv' have "v2' = v2" "\<Sigma>2' = \<Sigma>2" "v' = v" by simp_all
    with all_sub[rule_format, of \<zeta>] zn z1z z2z show
      "((sem_sym_env vm)(\<zeta> \<mapsto> v), \<Sigma>2) \<approx>
       ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv), table_of_laws L laws') \<and>
       wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> v)) \<Sigma>2 \<and>
       wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv)) (table_of_laws L laws')" by simp
  qed
  from sym_op_val_sound[OF rop sym_val_has_type_mono[OF t1 l2] t2]
  have t': "sym_val_has_type (length laws') sv \<tau>" by blast
  from de1 de2 opv have de_full: "denote_e (sem_sym_env vm) (table_of_laws L laws) (interp_expr L (AEOp bop e1 e2)) = Some (v, \<Sigma>2)"
    by simp
  from l1 l2 t' de_full wft2 fve'
  show ?thesis unfolding sym_eval_expr_rel_def by (intro conjI exI[of _ v] exI[of _ \<Sigma>2]) simp_all
qed

lemma sym_eval_ast_list_sound:
  assumes wfl: "wf_law_env L"
    and ih: "\<forall>e \<in> set es. \<forall>vm laws \<tau> sv laws'.
               wf_sym_env (length laws) vm \<longrightarrow>
               sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws') \<longrightarrow>
               sym_eval_expr_rel L vm laws e \<tau> sv laws'"
    and ne: "es \<noteq> []"
    and wfv: "wf_sym_env (length laws) vm"
    and rl: "sym_eval_ast_list vm laws es = Some (\<alpha>s, ss, laws')"
  shows "sym_eval_vec_rel L vm laws es \<alpha>s ss laws'"
  using ih ne wfv rl
proof (induction es arbitrary: vm laws \<alpha>s ss laws')
  case Nil
  then show ?case by simp
next
  case (Cons e es')
  from Cons.prems(4) obtain \<alpha> s laws1 \<alpha>s' ss' where
    r1: "sym_eval_ast_expr vm laws e = Some (TScalar \<alpha>, SymScalar s, laws1)" and
    r2: "sym_eval_ast_list vm laws1 es' = Some (\<alpha>s', ss', laws')" and
    eqs: "\<alpha>s = \<alpha> # \<alpha>s'" "ss = s # ss'"
    by (auto split: option.splits prod.splits ty.splits sym_val.splits)
  from Cons.prems(1)[rule_format, OF _ Cons.prems(3) r1]
  obtain v1 \<Sigma>1 where
    l1: "length laws \<le> length laws1" and t1_v: "sym_val_has_type (length laws1) (SymScalar s) (TScalar \<alpha>)" and
    de1: "denote_e (sem_sym_env vm) (table_of_laws L laws) (interp_expr L e) = Some (v1, \<Sigma>1)" and
    wft1: "wf_table \<Sigma>1" and
    fve1: "fresh_val_equiv (sem_sym_env vm) v1 \<Sigma>1 (VScalar (sem_sym_scalar s)) (table_of_laws L laws1)"
    unfolding sym_eval_expr_rel_def by auto
  from t1_v have ts: "sym_scalar_has_type (length laws1) s \<alpha>" by simp
  from Cons.prems(3) have fin_vm: "finite (dom vm)" unfolding wf_sym_env_def by simp
  from wf_sym_env_mono[OF Cons.prems(3) l1] have vm1: "wf_sym_env (length laws1) vm" .
  from fresh_val_equiv_shape[OF _ fve1] fin_vm
  have "shape_val v1 = shape_val (VScalar (sem_sym_scalar s))" by simp
  then obtain a1 where v1_eq: "v1 = VScalar a1" by (cases v1) auto
  show ?case
  proof (cases "es' = []")
    case True
    with r2 eqs have l'_eq: "laws' = laws1" and \<alpha>s'_eq: "\<alpha>s' = []" and ss'_eq: "ss' = []" by simp_all
    from de1 v1_eq True
    have dl: "denote_e_list (sem_sym_env vm) (table_of_laws L laws) (map (interp_expr L) (e # es')) = Some ([a1], \<Sigma>1)"
      by simp
    have fve': "fresh_val_equiv (sem_sym_env vm) (VVec [a1]) \<Sigma>1 (VVec (map sem_sym_scalar ss)) (table_of_laws L laws')"
      unfolding fresh_val_equiv_def
    proof (intro allI impI)
      fix \<zeta> assume zn: "\<zeta> \<notin> dom (sem_sym_env vm)"
      from fin_vm have "finite (insert \<zeta> (dom vm))" by simp
      from ex_fresh_vname[OF this] obtain \<zeta>0 where z0n: "\<zeta>0 \<notin> dom (sem_sym_env vm)" and z0ne: "\<zeta>0 \<noteq> \<zeta>" by auto
      from fve1[unfolded fresh_val_equiv_def, rule_format, OF z0n] v1_eq
      have eq0: "((sem_sym_env vm)(\<zeta>0 \<mapsto> VScalar a1), \<Sigma>1) \<approx>
                 ((sem_sym_env vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar s)), table_of_laws L laws1)"
        and wf10: "wf_state ((sem_sym_env vm)(\<zeta>0 \<mapsto> VScalar a1)) \<Sigma>1"
        and wf20: "wf_state ((sem_sym_env vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar s))) (table_of_laws L laws1)"
        by blast+
      have zn': "\<zeta> \<notin> dom ((sem_sym_env vm)(\<zeta>0 \<mapsto> VScalar a1))" using zn z0ne by simp
      have h10: "((sem_sym_env vm)(\<zeta>0 \<mapsto> VScalar a1)) \<zeta>0 = Some (VScalar a1)"
        and h20: "((sem_sym_env vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar s))) \<zeta>0 = Some (VScalar (sem_sym_scalar s))"
        by simp_all
      from obs_equiv_singleton_vec[OF wf10 wf20 eq0 h10 h20 zn']
      have eq1: "((sem_sym_env vm)(\<zeta>0 \<mapsto> VScalar a1, \<zeta> \<mapsto> VVec [a1]), \<Sigma>1) \<approx>
                 ((sem_sym_env vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar s), \<zeta> \<mapsto> VVec [sem_sym_scalar s]), table_of_laws L laws1)"
        and wf11: "wf_state ((sem_sym_env vm)(\<zeta>0 \<mapsto> VScalar a1, \<zeta> \<mapsto> VVec [a1])) \<Sigma>1"
        and wf21: "wf_state ((sem_sym_env vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar s), \<zeta> \<mapsto> VVec [sem_sym_scalar s])) (table_of_laws L laws1)"
        by blast+
      from obs_equiv_forget_fresh_upd[OF wf11 wf21 eq1 z0n z0n z0ne] eqs ss'_eq l'_eq
      show "((sem_sym_env vm)(\<zeta> \<mapsto> VVec [a1]), \<Sigma>1) \<approx>
            ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (map sem_sym_scalar ss)), table_of_laws L laws') \<and>
            wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec [a1])) \<Sigma>1 \<and>
            wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (map sem_sym_scalar ss))) (table_of_laws L laws')"
        by simp
    qed
    from l1 l'_eq eqs \<alpha>s'_eq ss'_eq ts dl wft1 fve'
    show ?thesis unfolding sym_eval_vec_rel_def by (intro conjI exI[of _ "[a1]"] exI[of _ \<Sigma>1]) simp_all
  next
    case False
    have step_for:
      "\<exists>as'' \<Sigma>''.
         denote_e_list (sem_sym_env vm) \<Sigma>1 (map (interp_expr L) es') = Some (as'', \<Sigma>'') \<and>
         wf_table \<Sigma>'' \<and>
         (\<forall>\<zeta>. \<zeta> \<notin> insert \<zeta>1 (dom vm) \<longrightarrow>
              ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (a1 # as'')), \<Sigma>'') \<approx>
              ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss')), table_of_laws L laws') \<and>
              wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (a1 # as''))) \<Sigma>'' \<and>
              wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss'))) (table_of_laws L laws')) \<and>
         length laws1 \<le> length laws' \<and> ss' \<noteq> [] \<and> list_all2 (sym_scalar_has_type (length laws')) ss' \<alpha>s'"
      if z1n: "\<zeta>1 \<notin> dom vm" for \<zeta>1
    proof -
      let ?vm1 = "vm(\<zeta>1 \<mapsto> (TScalar \<alpha>, SymScalar s))"
      from vm1 ts fin_vm have wfv1: "wf_sym_env (length laws1) ?vm1"
        unfolding wf_sym_env_def by auto
      from sym_eval_ast_list_upd_fresh[OF r2 z1n]
      have r2_1: "sym_eval_ast_list ?vm1 laws1 es' = Some (\<alpha>s', ss', laws')" .
      have ih_pre: "\<forall>e0 \<in> set es'. \<forall>vm laws \<tau> sv laws'. wf_sym_env (length laws) vm \<longrightarrow>
            sym_eval_ast_expr vm laws e0 = Some (\<tau>, sv, laws') \<longrightarrow>
            sym_eval_expr_rel L vm laws e0 \<tau> sv laws'"
        using Cons.prems(1) by simp
      from Cons.IH[OF ih_pre False wfv1 r2_1]
      obtain as' \<Sigma>2' where
        l2: "length laws1 \<le> length laws'" and ne_ss': "ss' \<noteq> []" and
        l2_ss': "list_all2 (sym_scalar_has_type (length laws')) ss' \<alpha>s'" and
        dl1: "denote_e_list (sem_sym_env ?vm1) (table_of_laws L laws1) (map (interp_expr L) es') = Some (as', \<Sigma>2')" and
        fve_rest: "fresh_val_equiv (sem_sym_env ?vm1) (VVec as') \<Sigma>2' (VVec (map sem_sym_scalar ss')) (table_of_laws L laws')"
        unfolding sym_eval_vec_rel_def by blast
      have z1n_sem: "\<zeta>1 \<notin> dom (sem_sym_env vm)" using z1n by simp
      from fve1[unfolded fresh_val_equiv_def, rule_format, OF z1n_sem] v1_eq
      have eq_h: "((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1), \<Sigma>1) \<approx> (sem_sym_env ?vm1, table_of_laws L laws1)"
        and wf_h1: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1"
        and wf_h2: "wf_state (sem_sym_env ?vm1) (table_of_laws L laws1)"
        by simp_all
      let ?vec_es = "EVec (map (interp_expr L) es')"
      from False dl1 have de_vec1: "denote_e (sem_sym_env ?vm1) (table_of_laws L laws1) ?vec_es = Some (VVec as', \<Sigma>2')"
        by simp
      from A3_expr_abstraction(1)[OF wf_h1 wf_h2 eq_h, of ?vec_es] de_vec1
      obtain v_vec \<Sigma>'' where de_vec0: "denote_e ((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1 ?vec_es = Some (v_vec, \<Sigma>'')"
        by auto
      from False de_vec0 obtain as'' where
        v_vec_eq: "v_vec = VVec as''"
        by (auto split: option.splits prod.splits)
      from sym_eval_ast_list_names[OF r2, of L] z1n
      have agree: "\<forall>y \<in> expr_names ?vec_es. ((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1)) y = sem_sym_env vm y"
        by auto
      from denote_e_names_agree[OF agree, of \<Sigma>1] de_vec0 v_vec_eq False
      have dl_base: "denote_e_list (sem_sym_env vm) \<Sigma>1 (map (interp_expr L) es') = Some (as'', \<Sigma>'')"
        by (cases "denote_e_list (sem_sym_env vm) \<Sigma>1 (map (interp_expr L) es')") (auto simp: fun_upd_def)
      have wft_full: "wf_table \<Sigma>''"
      proof -
        from fin_vm have "finite (insert \<zeta>1 (dom vm))" by simp
        from ex_fresh_vname[OF this] obtain \<zeta>2 where z2n: "\<zeta>2 \<notin> dom ?vm1" by auto
        have z2n_a': "\<zeta>2 \<notin> dom ((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1))" using z2n by simp
        from A3_expr_abstraction(2)[OF wf_h1 wf_h2 eq_h de_vec0 de_vec1 z2n_a']
        show ?thesis unfolding wf_state_def by blast
      qed
      have all_sub: "((sem_sym_env vm)(\<zeta> \<mapsto> VVec (a1 # as'')), \<Sigma>'') \<approx>
                     ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss')), table_of_laws L laws') \<and>
                     wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (a1 # as''))) \<Sigma>'' \<and>
                     wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss'))) (table_of_laws L laws')"
        if zn: "\<zeta> \<notin> insert \<zeta>1 (dom vm)" for \<zeta>
      proof -
        from fin_vm have "finite (insert \<zeta> (insert \<zeta>1 (dom vm)))" by simp
        from ex_fresh_vname[OF this] obtain \<zeta>2 where
          z2n: "\<zeta>2 \<notin> dom (sem_sym_env ?vm1)" and z2z: "\<zeta>2 \<noteq> \<zeta>" and z21: "\<zeta>2 \<noteq> \<zeta>1" by auto
        have z2n_a': "\<zeta>2 \<notin> dom ((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1))" using z2n by simp
        from A3_expr_abstraction(2)[OF wf_h1 wf_h2 eq_h de_vec0 de_vec1 z2n_a'] v_vec_eq
        have eq_step1: "((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as''), \<Sigma>'') \<approx>
                        ((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> VVec as'), \<Sigma>2')"
          and wf1_s1: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'')) \<Sigma>''"
          and wf2_s1: "wf_state ((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> VVec as')) \<Sigma>2'" by blast+
        from fve_rest[unfolded fresh_val_equiv_def, rule_format, OF z2n]
        have eq_step2: "((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> VVec as'), \<Sigma>2') \<approx>
                        ((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> VVec (map sem_sym_scalar ss')), table_of_laws L laws')"
          and wf2_s2: "wf_state ((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> VVec (map sem_sym_scalar ss'))) (table_of_laws L laws')"
          by blast+
        from eq_step1 eq_step2
        have eq_comb: "((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as''), \<Sigma>'') \<approx>
                       ((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> VVec (map sem_sym_scalar ss')), table_of_laws L laws')"
          by (simp add: obs_equiv_def)
        from zn z2z have z_dom: "\<zeta> \<notin> dom ((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as''))"
          by simp
        have h1a: "((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'')) \<zeta>1 = Some (VScalar a1)"
          and h2a: "((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> VVec (map sem_sym_scalar ss'))) \<zeta>1 = Some (VScalar (sem_sym_scalar s))"
          and h1b: "((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'')) \<zeta>2 = Some (VVec as'')"
          and h2b: "((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> VVec (map sem_sym_scalar ss'))) \<zeta>2 = Some (VVec (map sem_sym_scalar ss'))"
          using z21 by simp_all
        from obs_equiv_cons_vec[OF wf1_s1 wf2_s2 eq_comb h1a h2a h1b h2b z_dom]
        have eq_c: "((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'', \<zeta> \<mapsto> VVec (a1 # as'')), \<Sigma>'') \<approx>
                    ((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> VVec (map sem_sym_scalar ss'), \<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss')), table_of_laws L laws')"
          and wf1_c: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'', \<zeta> \<mapsto> VVec (a1 # as''))) \<Sigma>''"
          and wf2_c: "wf_state ((sem_sym_env ?vm1)(\<zeta>2 \<mapsto> VVec (map sem_sym_scalar ss'), \<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss'))) (table_of_laws L laws')"
          by blast+
        from obs_equiv_forget_fresh_upd[OF wf1_c wf2_c eq_c z2n_a' z2n z2z]
        have eq_f1: "((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta> \<mapsto> VVec (a1 # as'')), \<Sigma>'') \<approx>
                     ((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar (sem_sym_scalar s), \<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss')), table_of_laws L laws')"
          and wf1_f1: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta> \<mapsto> VVec (a1 # as''))) \<Sigma>''"
          and wf2_f1: "wf_state ((sem_sym_env vm)(\<zeta>1 \<mapsto> VScalar (sem_sym_scalar s), \<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss'))) (table_of_laws L laws')"
          by simp_all
        from zn have z1z: "\<zeta>1 \<noteq> \<zeta>" by auto
        from obs_equiv_forget_fresh_upd[OF wf1_f1 wf2_f1 eq_f1 z1n_sem z1n_sem z1z]
        show ?thesis .
      qed
      have all_sub': "\<forall>\<zeta>. \<zeta> \<notin> insert \<zeta>1 (dom vm) \<longrightarrow>
                  ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (a1 # as'')), \<Sigma>'') \<approx>
                  ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss')), table_of_laws L laws') \<and>
                  wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (a1 # as''))) \<Sigma>'' \<and>
                  wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss'))) (table_of_laws L laws')"
        using all_sub by blast
      from dl_base wft_full all_sub' l2 ne_ss' l2_ss'
      show ?thesis by (intro conjI exI[of _ as''] exI[of _ \<Sigma>''])
    qed
    from ex_fresh_vname[OF fin_vm] obtain \<zeta>0 where z0n: "\<zeta>0 \<notin> dom vm" by blast
    from step_for[OF z0n] obtain as_r \<Sigma>_r where
      dl_base: "denote_e_list (sem_sym_env vm) \<Sigma>1 (map (interp_expr L) es') = Some (as_r, \<Sigma>_r)"
      and wft_r: "wf_table \<Sigma>_r" and l2: "length laws1 \<le> length laws'"
      and ne_ss': "ss' \<noteq> []" and l2_ss': "list_all2 (sym_scalar_has_type (length laws')) ss' \<alpha>s'"
      by blast
    from de1 v1_eq dl_base
    have dl_full: "denote_e_list (sem_sym_env vm) (table_of_laws L laws) (map (interp_expr L) (e # es')) = Some (a1 # as_r, \<Sigma>_r)"
      by simp
    have fve': "fresh_val_equiv (sem_sym_env vm) (VVec (a1 # as_r)) \<Sigma>_r (VVec (map sem_sym_scalar ss)) (table_of_laws L laws')"
      unfolding fresh_val_equiv_def
    proof (intro allI impI)
      fix \<zeta> assume zn: "\<zeta> \<notin> dom (sem_sym_env vm)"
      from fin_vm have "finite (insert \<zeta> (dom vm))" by simp
      from ex_fresh_vname[OF this] obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom vm" and z1z: "\<zeta>1 \<noteq> \<zeta>" by auto
      from step_for[OF z1n] obtain as'' \<Sigma>'' where
        dl1: "denote_e_list (sem_sym_env vm) \<Sigma>1 (map (interp_expr L) es') = Some (as'', \<Sigma>'')"
        and all_sub: "\<forall>\<zeta>. \<zeta> \<notin> insert \<zeta>1 (dom vm) \<longrightarrow>
              ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (a1 # as'')), \<Sigma>'') \<approx>
              ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss')), table_of_laws L laws') \<and>
              wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (a1 # as''))) \<Sigma>'' \<and>
              wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar s # map sem_sym_scalar ss'))) (table_of_laws L laws')"
        by blast
      from dl1 dl_base have "as'' = as_r" "\<Sigma>'' = \<Sigma>_r" by simp_all
      with all_sub[rule_format, of \<zeta>] zn z1z eqs show
        "((sem_sym_env vm)(\<zeta> \<mapsto> VVec (a1 # as_r)), \<Sigma>_r) \<approx>
         ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (map sem_sym_scalar ss)), table_of_laws L laws') \<and>
         wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (a1 # as_r))) \<Sigma>_r \<and>
         wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VVec (map sem_sym_scalar ss))) (table_of_laws L laws')" by simp
    qed
    from l1 l2 sym_scalar_has_type_mono[OF ts l2] l2_ss' eqs ne_ss' dl_full wft_r fve'
    show ?thesis unfolding sym_eval_vec_rel_def
      by (intro conjI exI[of _ "a1 # as_r"] exI[of _ \<Sigma>_r]) simp_all
  qed
qed

lemma sym_eval_ast_expr_sound:
  assumes wfl: "wf_law_env L"
  shows "wf_sym_env (length laws) vm \<Longrightarrow>
         sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws') \<Longrightarrow>
         sym_eval_expr_rel L vm laws e \<tau> sv laws'"
proof (induction e arbitrary: vm laws \<tau> sv laws')
  case (AEReal r)
  then have l_eq: "laws' = laws" and t_eq: "\<tau> = TScalar TReal" and sv_eq: "sv = SymScalar (SymRat r)"
    by simp_all
  have wf0: "wf_state (sem_sym_env vm) (table_of_laws L laws)"
    by (rule wf_state_sem_sym_env[OF wfl AEReal.prems(1)])
  let ?v = "VScalar (SReal (Some (of_rat r)))"
  have fve: "fresh_val_equiv (sem_sym_env vm) ?v (table_of_laws L laws') (sem_sym_val sv) (table_of_laws L laws')"
    using wf_state_upd[OF wf0, of ?v] l_eq sv_eq
    by (simp add: fresh_val_equiv_def obs_equiv_def sem_sym_scalar_def)
  from l_eq t_eq sv_eq wfl fve show ?case
    unfolding sym_eval_expr_rel_def by (intro conjI exI[of _ ?v] exI[of _ "table_of_laws L laws'"]) simp_all
next
  case (AEVar x)
  then obtain v_eq: "vm x = Some (\<tau>, sv)" and l_eq: "laws' = laws" by auto
  from AEVar.prems(1) v_eq have tsv: "sym_val_has_type (length laws) sv \<tau>"
    unfolding wf_sym_env_def by blast
  have wf0: "wf_state (sem_sym_env vm) (table_of_laws L laws)"
    by (rule wf_state_sem_sym_env[OF wfl AEVar.prems(1)])
  from val_has_type_imp_wf[OF sym_val_has_type_val_has_type[OF tsv]]
  have wfv0: "wf_val (sem_sym_val sv)"
    and rov0: "reads_only_val (dom (table_of_laws L laws)) (sem_sym_val sv)" by blast+
  have fve: "fresh_val_equiv (sem_sym_env vm) (sem_sym_val sv) (table_of_laws L laws') (sem_sym_val sv) (table_of_laws L laws')"
    using wf_state_upd[OF wf0 wfv0 rov0] l_eq by (simp add: fresh_val_equiv_def obs_equiv_def)
  from v_eq l_eq tsv wfl fve show ?case
    unfolding sym_eval_expr_rel_def
    by (intro conjI exI[of _ "sem_sym_val sv"] exI[of _ "table_of_laws L laws'"]) (simp_all add: sem_sym_env_def)
next
  case (AEDist k)
  then have l_eq: "laws' = laws @ [k]" and t_eq: "\<tau> = TScalar TDist"
    and sv_eq: "sv = SymScalar (SymLeaf (length laws))" by simp_all
  have wf': "wf_state (sem_sym_env vm) (table_of_laws L laws')"
    by (rule wf_state_sem_sym_env[OF wfl wf_sym_env_mono[OF AEDist.prems(1)]]) (simp add: l_eq)
  have tsv: "sym_val_has_type (length laws') (SymScalar (SymLeaf (length laws))) (TScalar TDist)"
    using l_eq by simp
  from val_has_type_imp_wf[OF sym_val_has_type_val_has_type[OF tsv]]
  have wfv0: "wf_val (sem_sym_val (SymScalar (SymLeaf (length laws))))"
    and rov0: "reads_only_val (dom (table_of_laws L laws')) (sem_sym_val (SymScalar (SymLeaf (length laws))))"
    by blast+
  from wfl have isk: "is_real_law (L k)" unfolding wf_law_env_def by simp
  let ?v = "VScalar (SRV (proj_inst (length laws)))"
  have sem_leaf: "sem_sym_val (SymScalar (SymLeaf (length laws))) = ?v"
    by (simp add: sem_sym_scalar_def fun_eq_iff proj_inst_def)
  have fve: "fresh_val_equiv (sem_sym_env vm) ?v (table_of_laws L laws') (sem_sym_val sv) (table_of_laws L laws')"
    using wf_state_upd[OF wf' wfv0 rov0] sem_leaf sv_eq by (simp add: fresh_val_equiv_def obs_equiv_def)
  from l_eq t_eq sv_eq isk tsv wfl fve show ?case
    unfolding sym_eval_expr_rel_def
    by (intro conjI exI[of _ ?v] exI[of _ "table_of_laws L laws'"]) (simp_all add: Let_def)
next
  case (AEDistIndep e)
  from AEDistIndep.prems(2) obtain s laws1 s' where
    re: "sym_eval_ast_expr vm laws e = Some (TScalar TDist, SymScalar s, laws1)" and
    srep: "sym_fresh_scalar_inst s laws1 = (s', laws')" and
    t_eq: "\<tau> = TScalar TDist" and sv_eq: "sv = SymScalar s'"
    by (auto simp: Let_def simp del: sym_fresh_scalar_inst.simps
             split: option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
  from sym_eval_ast_dist_indep_sound[OF wfl AEDistIndep.prems(1) AEDistIndep.IH[OF AEDistIndep.prems(1) re] srep]
       t_eq sv_eq
  show ?case by simp
next
  case (AEOp bop e1 e2)
  from AEOp.prems(2) obtain \<tau>1 sv1 laws1 \<tau>2 sv2 where
    r1: "sym_eval_ast_expr vm laws e1 = Some (\<tau>1, sv1, laws1)" and
    r2: "sym_eval_ast_expr vm laws1 e2 = Some (\<tau>2, sv2, laws')" and
    rop: "sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 = Some (\<tau>, sv)"
    by (auto split: option.splits prod.splits)
  from sym_eval_ast_op_sound[OF wfl AEOp.prems(1) AEOp.IH(1)[OF AEOp.prems(1) r1] r2 AEOp.IH(2) rop]
  show ?case .
next
  case (AEVec es)
  from AEVec.prems(2) obtain \<alpha>s ss where
    ne: "es \<noteq> []" and
    rl: "sym_eval_ast_list vm laws es = Some (\<alpha>s, ss, laws')" and
    out: "\<tau> = TVec \<alpha>s" "sv = SymVec ss"
    by (auto split: if_splits option.splits prod.splits)
  from sym_eval_ast_list_sound[OF wfl _ ne AEVec.prems(1) rl] AEVec.IH
  show ?case using ne out unfolding sym_eval_vec_rel_def sym_eval_expr_rel_def by auto
qed

section \<open>Statement and Program Soundness\<close>

lemma sym_eval_ast_stmt_sound:
  assumes wfl: "wf_law_env L"
    and wfv: "wf_sym_env (length laws) vm"
    and wf_conc: "wf_state \<eta> \<Sigma>"
    and eq_st: "(\<eta>, \<Sigma>) \<approx> (sem_sym_env vm, table_of_laws L laws)"
    and st_ok: "sym_eval_ast_stmt vm laws st = Some (vm', laws')"
  shows "length laws \<le> length laws' \<and>
         wf_sym_env (length laws') vm' \<and>
         (\<exists>\<eta>' \<Sigma>'. denote_s \<eta> \<Sigma> (interp_stmt L st) = Some (\<eta>', \<Sigma>') \<and>
                  wf_state \<eta>' \<Sigma>' \<and>
                  (\<eta>', \<Sigma>') \<approx> (sem_sym_env vm', table_of_laws L laws'))"
proof -
  from wfv have fin_vm: "finite (dom vm)" unfolding wf_sym_env_def by simp
  have wf_sym: "wf_state (sem_sym_env vm) (table_of_laws L laws)"
    by (rule wf_state_sem_sym_env[OF wfl wfv])
  have lift_stmt:
    "\<And>vm' laws' \<eta>1' \<Sigma>1'.
       length laws \<le> length laws' \<Longrightarrow> wf_sym_env (length laws') vm' \<Longrightarrow>
       denote_s (sem_sym_env vm) (table_of_laws L laws) (interp_stmt L st) = Some (\<eta>1', \<Sigma>1') \<Longrightarrow>
       wf_state \<eta>1' \<Sigma>1' \<and> (\<eta>1', \<Sigma>1') \<approx> (sem_sym_env vm', table_of_laws L laws') \<Longrightarrow>
       length laws \<le> length laws' \<and> wf_sym_env (length laws') vm' \<and>
       (\<exists>\<eta>' \<Sigma>'. denote_s \<eta> \<Sigma> (interp_stmt L st) = Some (\<eta>', \<Sigma>') \<and>
                wf_state \<eta>' \<Sigma>' \<and> (\<eta>', \<Sigma>') \<approx> (sem_sym_env vm', table_of_laws L laws'))"
  proof -
    fix vm' laws' \<eta>1' \<Sigma>1'
    assume ll: "length laws \<le> length laws'" and wfv': "wf_sym_env (length laws') vm'"
      and ds1: "denote_s (sem_sym_env vm) (table_of_laws L laws) (interp_stmt L st) = Some (\<eta>1', \<Sigma>1')"
      and eq1': "wf_state \<eta>1' \<Sigma>1' \<and> (\<eta>1', \<Sigma>1') \<approx> (sem_sym_env vm', table_of_laws L laws')"
    from A4_stmt_abstraction(1)[OF wf_conc wf_sym eq_st, of "interp_stmt L st"] ds1
    obtain \<eta>' \<Sigma>' where ds: "denote_s \<eta> \<Sigma> (interp_stmt L st) = Some (\<eta>', \<Sigma>')" by auto
    from A4_stmt_abstraction(2)[OF wf_conc wf_sym eq_st ds ds1] eq1'
    have "wf_state \<eta>' \<Sigma>'" and "(\<eta>', \<Sigma>') \<approx> (sem_sym_env vm', table_of_laws L laws')"
      by (auto simp: obs_equiv_def)
    with ll wfv' ds show
      "length laws \<le> length laws' \<and> wf_sym_env (length laws') vm' \<and>
       (\<exists>\<eta>' \<Sigma>'. denote_s \<eta> \<Sigma> (interp_stmt L st) = Some (\<eta>', \<Sigma>') \<and>
                wf_state \<eta>' \<Sigma>' \<and> (\<eta>', \<Sigma>') \<approx> (sem_sym_env vm', table_of_laws L laws'))"
      by blast
  qed
  show ?thesis
  proof (cases st)
    case (ASAssign x e)
    with st_ok obtain \<tau> sv where
      re: "sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws')" and
      vm'_eq: "vm' = vm(x \<mapsto> (\<tau>, sv))"
      by (auto split: option.splits prod.splits)
    from sym_eval_ast_expr_sound[OF wfl wfv re] obtain v \<Sigma>1' where
      ll: "length laws \<le> length laws'" and
      tsv: "sym_val_has_type (length laws') sv \<tau>" and
      de: "denote_e (sem_sym_env vm) (table_of_laws L laws) (interp_expr L e) = Some (v, \<Sigma>1')" and
      fve: "fresh_val_equiv (sem_sym_env vm) v \<Sigma>1' (sem_sym_val sv) (table_of_laws L laws')"
      unfolding sym_eval_expr_rel_def by blast
    from vm'_eq fin_vm wfv ll tsv
    have wfv': "wf_sym_env (length laws') vm'"
      by (auto simp: wf_sym_env_def intro: sym_val_has_type_mono[OF _ ll])
    from ASAssign de
    have ds1: "denote_s (sem_sym_env vm) (table_of_laws L laws) (interp_stmt L st) =
               Some ((sem_sym_env vm)(x \<mapsto> v), \<Sigma>1')" by simp
    have nev: "v \<noteq> VVec []"
    proof -
      from fresh_val_equiv_witness[OF _ fve] fin_vm obtain \<zeta> where
        "wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> v)) \<Sigma>1'" by auto
      then show ?thesis by (auto simp: wf_state_def dest!: spec[where x=\<zeta>])
    qed
    from obs_equiv_fresh_to_x[OF _ fve nev, of x] fin_vm vm'_eq
    have eq1': "wf_state ((sem_sym_env vm)(x \<mapsto> v)) \<Sigma>1' \<and>
                ((sem_sym_env vm)(x \<mapsto> v), \<Sigma>1') \<approx> (sem_sym_env vm', table_of_laws L laws')"
      by simp
    from lift_stmt[OF ll wfv' ds1 eq1'] show ?thesis .
  next
    case (ASUpdate x bop e)
    with st_ok obtain \<tau>x svx \<tau>e sve laws1 \<tau>' sv' where
      vx: "vm x = Some (\<tau>x, svx)" and
      re: "sym_eval_ast_expr vm laws e = Some (\<tau>e, sve, laws1)" and
      sop: "sym_op_val \<tau>x svx bop \<tau>e sve = Some (\<tau>', sv')" and
      vm'_eq: "vm' = vm(x \<mapsto> (\<tau>', sv'))" and l1_eq: "laws' = laws1"
      by (auto split: option.splits prod.splits if_splits)
    from vx wfv have tsx: "sym_val_has_type (length laws) svx \<tau>x" unfolding wf_sym_env_def by blast
    from sym_eval_ast_expr_sound[OF wfl wfv re] l1_eq obtain ve \<Sigma>1' where
      ll: "length laws \<le> length laws'" and tse: "sym_val_has_type (length laws') sve \<tau>e" and
      de: "denote_e (sem_sym_env vm) (table_of_laws L laws) (interp_expr L e) = Some (ve, \<Sigma>1')" and
      fve: "fresh_val_equiv (sem_sym_env vm) ve \<Sigma>1' (sem_sym_val sve) (table_of_laws L laws')"
      unfolding sym_eval_expr_rel_def by blast
    from sym_op_val_sound[OF sop sym_val_has_type_mono[OF tsx ll] tse]
    have ts': "sym_val_has_type (length laws') sv' \<tau>'"
      and opv2: "op_val (sem_sym_val svx) bop (sem_sym_val sve) = Some (sem_sym_val sv')"
      by blast+
    from vm'_eq fin_vm wfv ll ts'
    have wfv': "wf_sym_env (length laws') vm'"
      by (auto simp: wf_sym_env_def intro: sym_val_has_type_mono[OF _ ll])
    have step_upd:
      "\<exists>u. op_val (sem_sym_val svx) bop ve = Some u \<and>
           (\<forall>\<zeta>'. \<zeta>' \<notin> insert \<zeta> (dom vm) \<longrightarrow>
                 ((sem_sym_env vm)(\<zeta>' \<mapsto> u), \<Sigma>1') \<approx>
                 ((sem_sym_env vm)(\<zeta>' \<mapsto> sem_sym_val sv'), table_of_laws L laws') \<and>
                 wf_state ((sem_sym_env vm)(\<zeta>' \<mapsto> u)) \<Sigma>1' \<and>
                 wf_state ((sem_sym_env vm)(\<zeta>' \<mapsto> sem_sym_val sv')) (table_of_laws L laws'))"
      if zn: "\<zeta> \<notin> dom vm" and zx: "\<zeta> \<noteq> x" for \<zeta>
    proof -
      from zn have zn_sem: "\<zeta> \<notin> dom (sem_sym_env vm)" by simp
      from fve[unfolded fresh_val_equiv_def, rule_format, OF zn_sem]
      have eq_e: "((sem_sym_env vm)(\<zeta> \<mapsto> ve), \<Sigma>1') \<approx>
                  ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sve), table_of_laws L laws')"
        and wfa1: "wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> ve)) \<Sigma>1'"
        and wfa2: "wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sve)) (table_of_laws L laws')"
        by blast+
      have h1x: "((sem_sym_env vm)(\<zeta> \<mapsto> ve)) x = Some (sem_sym_val svx)"
        and h2x: "((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sve)) x = Some (sem_sym_val svx)"
        using vx zx by (simp_all add: sem_sym_env_def)
      have h1z: "((sem_sym_env vm)(\<zeta> \<mapsto> ve)) \<zeta> = Some ve"
        and h2z: "((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sve)) \<zeta> = Some (sem_sym_val sve)"
        by simp_all
      from fin_vm have "finite (insert \<zeta> (dom vm))" by simp
      from ex_fresh_vname[OF this] obtain \<zeta>0 where z0n: "\<zeta>0 \<notin> dom ((sem_sym_env vm)(\<zeta> \<mapsto> ve))" by auto
      from A3_op_val_computing(1)[OF wfa1 wfa2 eq_e h1x h2x h1z h2z z0n, of bop] opv2
      obtain u where opv1: "op_val (sem_sym_val svx) bop ve = Some u" by auto
      have all_sub: "((sem_sym_env vm)(\<zeta>' \<mapsto> u), \<Sigma>1') \<approx>
                     ((sem_sym_env vm)(\<zeta>' \<mapsto> sem_sym_val sv'), table_of_laws L laws') \<and>
                     wf_state ((sem_sym_env vm)(\<zeta>' \<mapsto> u)) \<Sigma>1' \<and>
                     wf_state ((sem_sym_env vm)(\<zeta>' \<mapsto> sem_sym_val sv')) (table_of_laws L laws')"
        if z'n: "\<zeta>' \<notin> insert \<zeta> (dom vm)" for \<zeta>'
      proof -
        from z'n have z'n1: "\<zeta>' \<notin> dom ((sem_sym_env vm)(\<zeta> \<mapsto> ve))" by simp
        from A3_op_val_computing(2)[OF wfa1 wfa2 eq_e h1x h2x h1z h2z z'n1 opv1 opv2]
        have eq_c: "((sem_sym_env vm)(\<zeta> \<mapsto> ve, \<zeta>' \<mapsto> u), \<Sigma>1') \<approx>
                    ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sve, \<zeta>' \<mapsto> sem_sym_val sv'), table_of_laws L laws')"
          and wf1_c: "wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> ve, \<zeta>' \<mapsto> u)) \<Sigma>1'"
          and wf2_c: "wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sve, \<zeta>' \<mapsto> sem_sym_val sv')) (table_of_laws L laws')"
          by blast+
        from z'n have zne': "\<zeta> \<noteq> \<zeta>'" by auto
        from obs_equiv_forget_fresh_upd[OF wf1_c wf2_c eq_c zn_sem zn_sem zne']
        show ?thesis .
      qed
      from opv1 all_sub show ?thesis by blast
    qed
    from fin_vm have "finite (insert x (dom vm))" by simp
    from ex_fresh_vname[OF this] obtain \<zeta>0 where z0n: "\<zeta>0 \<notin> dom vm" and z0x: "\<zeta>0 \<noteq> x" by auto
    from step_upd[OF z0n z0x] obtain u where
      opv1: "op_val (sem_sym_val svx) bop ve = Some u" and
      sub0: "\<forall>\<zeta>'. \<zeta>' \<notin> insert \<zeta>0 (dom vm) \<longrightarrow> wf_state ((sem_sym_env vm)(\<zeta>' \<mapsto> u)) \<Sigma>1'"
      by blast
    have fve': "fresh_val_equiv (sem_sym_env vm) u \<Sigma>1' (sem_sym_val sv') (table_of_laws L laws')"
      unfolding fresh_val_equiv_def
    proof (intro allI impI)
      fix \<zeta>' assume z'n: "\<zeta>' \<notin> dom (sem_sym_env vm)"
      from fin_vm have "finite ({x, \<zeta>'} \<union> dom vm)" by simp
      from ex_fresh_vname[OF this] obtain \<zeta> where zn: "\<zeta> \<notin> dom vm" and zx: "\<zeta> \<noteq> x" and zz': "\<zeta> \<noteq> \<zeta>'" by auto
      from step_upd[OF zn zx] obtain u' where
        opv1': "op_val (sem_sym_val svx) bop ve = Some u'" and
        all_sub: "\<forall>\<zeta>'. \<zeta>' \<notin> insert \<zeta> (dom vm) \<longrightarrow>
                    ((sem_sym_env vm)(\<zeta>' \<mapsto> u'), \<Sigma>1') \<approx>
                    ((sem_sym_env vm)(\<zeta>' \<mapsto> sem_sym_val sv'), table_of_laws L laws') \<and>
                    wf_state ((sem_sym_env vm)(\<zeta>' \<mapsto> u')) \<Sigma>1' \<and>
                    wf_state ((sem_sym_env vm)(\<zeta>' \<mapsto> sem_sym_val sv')) (table_of_laws L laws')"
        by blast
      from opv1 opv1' have "u' = u" by simp
      with all_sub[rule_format, of \<zeta>'] z'n zz' show
        "((sem_sym_env vm)(\<zeta>' \<mapsto> u), \<Sigma>1') \<approx>
         ((sem_sym_env vm)(\<zeta>' \<mapsto> sem_sym_val sv'), table_of_laws L laws') \<and>
         wf_state ((sem_sym_env vm)(\<zeta>' \<mapsto> u)) \<Sigma>1' \<and>
         wf_state ((sem_sym_env vm)(\<zeta>' \<mapsto> sem_sym_val sv')) (table_of_laws L laws')" by simp
    qed
    have nev: "u \<noteq> VVec []"
    proof -
      from fin_vm have "finite (insert \<zeta>0 (dom vm))" by simp
      from ex_fresh_vname[OF this] obtain \<zeta>' where z'n: "\<zeta>' \<notin> insert \<zeta>0 (dom vm)" by auto
      from sub0[rule_format, OF z'n]
      show ?thesis by (auto simp: wf_state_def dest!: spec[where x=\<zeta>'])
    qed
    from obs_equiv_fresh_to_x[OF _ fve' nev, of x] fin_vm vm'_eq
    have eq1': "wf_state ((sem_sym_env vm)(x \<mapsto> u)) \<Sigma>1' \<and>
                ((sem_sym_env vm)(x \<mapsto> u), \<Sigma>1') \<approx> (sem_sym_env vm', table_of_laws L laws')"
      by simp
    from ASUpdate vx de opv1
    have ds1: "denote_s (sem_sym_env vm) (table_of_laws L laws) (interp_stmt L st) =
               Some ((sem_sym_env vm)(x \<mapsto> u), \<Sigma>1')"
      by (simp add: sem_sym_env_def)
    from lift_stmt[OF ll wfv' ds1 eq1'] show ?thesis .
  next
    case (ASExpr e)
    with st_ok obtain \<tau> sv where
      re: "sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws')" and vm'_eq: "vm' = vm"
      by (cases "sym_eval_ast_expr vm laws e") auto
    from sym_eval_ast_expr_sound[OF wfl wfv re] obtain v \<Sigma>1' where
      ll: "length laws \<le> length laws'" and
      de: "denote_e (sem_sym_env vm) (table_of_laws L laws) (interp_expr L e) = Some (v, \<Sigma>1')" and
      fve: "fresh_val_equiv (sem_sym_env vm) v \<Sigma>1' (sem_sym_val sv) (table_of_laws L laws')"
      unfolding sym_eval_expr_rel_def by blast
    from wf_sym_env_mono[OF wfv ll] vm'_eq have wfv': "wf_sym_env (length laws') vm'" by simp
    from ASExpr de vm'_eq
    have ds1': "denote_s (sem_sym_env vm) (table_of_laws L laws) (interp_stmt L st) =
                Some (sem_sym_env vm', \<Sigma>1')"
      by simp
    from fresh_val_equiv_witness[OF _ fve] fin_vm obtain \<zeta> where
      zn: "\<zeta> \<notin> dom (sem_sym_env vm)" and
      eqz: "((sem_sym_env vm)(\<zeta> \<mapsto> v), \<Sigma>1') \<approx> ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv), table_of_laws L laws')" and
      wf1z: "wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> v)) \<Sigma>1'" and
      wf2z: "wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> sem_sym_val sv)) (table_of_laws L laws')"
      by auto
    from obs_equiv_forget_fresh[OF wf1z wf2z eqz zn zn] vm'_eq
    have eq1': "wf_state (sem_sym_env vm') \<Sigma>1' \<and>
                (sem_sym_env vm', \<Sigma>1') \<approx> (sem_sym_env vm', table_of_laws L laws')"
      by blast
    from lift_stmt[OF ll wfv' ds1' eq1'] show ?thesis .
  qed
qed

lemma sym_eval_ast_stmts_sound:
  assumes wfl: "wf_law_env L"
  shows "wf_sym_env (length laws) vm \<Longrightarrow>
         wf_state \<eta> \<Sigma> \<Longrightarrow>
         (\<eta>, \<Sigma>) \<approx> (sem_sym_env vm, table_of_laws L laws) \<Longrightarrow>
         sym_eval_ast_stmts vm laws ss = Some (vm', laws') \<Longrightarrow>
         sym_eval_ast_expr vm' laws' ret = Some (TScalar \<alpha>, SymScalar s, laws'') \<Longrightarrow>
         sym_leaves s \<subseteq> {..<length laws''} \<and>
         denote_p \<eta> \<Sigma> (interp_ast_stmts L ss ret) =
           Some (out_law (table_of_laws L laws'') (sem_sym_scalar s))"
proof (induction ss arbitrary: vm laws \<eta> \<Sigma>)
  case Nil
  then have vm'_eq: "vm' = vm" and l'_eq: "laws' = laws" by simp_all
  have ret_ok: "sym_eval_ast_expr vm laws ret = Some (TScalar \<alpha>, SymScalar s, laws'')"
    using Nil.prems(5) vm'_eq l'_eq by simp
  from sym_eval_ast_expr_sound[OF wfl Nil.prems(1) ret_ok] obtain v \<Sigma>1'' where
    ts_v: "sym_val_has_type (length laws'') (SymScalar s) (TScalar \<alpha>)" and
    de1: "denote_e (sem_sym_env vm) (table_of_laws L laws) (interp_expr L ret) = Some (v, \<Sigma>1'')" and
    fve: "fresh_val_equiv (sem_sym_env vm) v \<Sigma>1'' (VScalar (sem_sym_scalar s)) (table_of_laws L laws'')"
    unfolding sym_eval_expr_rel_def by auto
  from ts_v have ts: "sym_scalar_has_type (length laws'') s \<alpha>" by simp
  from ts have sub_s: "sym_leaves s \<subseteq> {..<length laws''}"
    by (cases \<alpha>) (auto simp: sym_has_leaf_iff)
  from Nil.prems(1) have fin_vm: "finite (dom vm)" unfolding wf_sym_env_def by simp
  from fresh_val_equiv_witness[OF _ fve] fin_vm obtain \<zeta> where
    zn: "\<zeta> \<notin> dom (sem_sym_env vm)" and
    eq_\<zeta>: "((sem_sym_env vm)(\<zeta> \<mapsto> v), \<Sigma>1'') \<approx>
           ((sem_sym_env vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar s)), table_of_laws L laws'')" and
    wf1_\<zeta>: "wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> v)) \<Sigma>1''" and
    wf2_\<zeta>: "wf_state ((sem_sym_env vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar s))) (table_of_laws L laws'')"
    by auto
  from fresh_val_equiv_shape[OF _ fve] fin_vm
  have "shape_val v = shape_val (VScalar (sem_sym_scalar s))" by simp
  then obtain a where v_eq: "v = VScalar a" and sha: "shape_scalar a = shape_scalar (sem_sym_scalar s)"
    by (cases v) simp_all
  have out_eq: "out_law \<Sigma>1'' a = out_law (table_of_laws L laws'') (sem_sym_scalar s)"
  proof (cases a)
    case (SReal r)
    with sha have "sem_sym_scalar s = SReal r" by (cases "sem_sym_scalar s") simp_all
    with SReal show ?thesis by simp
  next
    case (SRV X1)
    with sha obtain X2 where s2e: "sem_sym_scalar s = SRV X2" by (cases "sem_sym_scalar s") simp_all
    have h1: "((sem_sym_env vm)(\<zeta> \<mapsto> v)) \<zeta> = Some (VScalar (SRV X1))" using v_eq SRV by simp
    have h2: "((sem_sym_env vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar s))) \<zeta> = Some (VScalar (SRV X2))"
      using s2e by simp
    from out_law_eq_of_obs_equiv[OF wf1_\<zeta> wf2_\<zeta> eq_\<zeta> h1 h2] SRV s2e show ?thesis by simp
  qed
  have wf2: "wf_state (sem_sym_env vm) (table_of_laws L laws)"
    by (rule wf_state_sem_sym_env[OF wfl Nil.prems(1)])
  from de1 v_eq out_eq
  have dp1: "denote_p (sem_sym_env vm) (table_of_laws L laws) (PReturn (interp_expr L ret)) =
             Some (out_law (table_of_laws L laws'') (sem_sym_scalar s))"
    by simp
  from A4_prog_abstraction[OF Nil.prems(2) wf2 Nil.prems(3), of "PReturn (interp_expr L ret)"] dp1 sub_s
  show ?case by simp
next
  case (Cons st ss)
  from Cons.prems(4) obtain vm1 laws1 where
    st_ok: "sym_eval_ast_stmt vm laws st = Some (vm1, laws1)" and
    rest: "sym_eval_ast_stmts vm1 laws1 ss = Some (vm', laws')"
    by (auto split: option.splits prod.splits)
  from sym_eval_ast_stmt_sound[OF wfl Cons.prems(1,2,3) st_ok]
  obtain \<eta>1 \<Sigma>1 where
    wfv1: "wf_sym_env (length laws1) vm1" and
    ds: "denote_s \<eta> \<Sigma> (interp_stmt L st) = Some (\<eta>1, \<Sigma>1)" and
    wf1: "wf_state \<eta>1 \<Sigma>1" and
    eq1: "(\<eta>1, \<Sigma>1) \<approx> (sem_sym_env vm1, table_of_laws L laws1)"
    by blast
  from Cons.IH[OF wfv1 wf1 eq1 rest Cons.prems(5)] ds
  show ?case by simp
qed

theorem sym_eval_ast_sound:
  assumes wfl: "wf_law_env L"
    and ast_ok: "sym_eval_ast p = Some (s, laws)"
  shows "sym_leaves s \<subseteq> {..<length laws} \<and>
         denote_p Map.empty Map.empty (interp_prog L p) =
           Some (out_law (table_of_laws L laws) (sem_sym_scalar s))"
proof -
  obtain ss ret where p_eq: "p = AProg ss ret" by (cases p) auto
  with ast_ok obtain vm laws0 \<alpha> where
    stmts_ok: "sym_eval_ast_stmts Map.empty [] ss = Some (vm, laws0)" and
    ret_ok: "sym_eval_ast_expr vm laws0 ret = Some (TScalar \<alpha>, SymScalar s, laws)"
    by (auto simp: sym_eval_ast_def split: option.splits prod.splits ty.splits sym_val.splits)
  have wf0: "wf_sym_env (length ([]::string list)) Map.empty"
    by (simp add: wf_sym_env_def)
  have ls_emp: "sem_sym_env Map.empty = Map.empty"
    and t_emp: "table_of_laws L [] = Map.empty"
    by (intro ext; auto simp: sem_sym_env_def table_of_laws_def)+
  have eq0: "(Map.empty, Map.empty) \<approx> (sem_sym_env Map.empty, table_of_laws L [])"
    using ls_emp t_emp by (simp add: obs_equiv_def)
  from sym_eval_ast_stmts_sound[OF wfl wf0 wf_state_empty eq0 stmts_ok ret_ok] p_eq
  show ?thesis by (simp add: interp_prog_def)
qed

end
