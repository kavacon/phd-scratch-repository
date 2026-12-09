theory TypeSafety
  imports Progress
begin

section \<open>Direct Determinism\<close>

lemma eval_e_and_list_det:
  "(eval_e \<eta> \<Sigma> e v1 \<Sigma>1 \<Longrightarrow> (\<forall>v2 \<Sigma>2. eval_e \<eta> \<Sigma> e v2 \<Sigma>2 \<longrightarrow> v1 = v2 \<and> \<Sigma>1 = \<Sigma>2))"
  "(eval_e_list \<eta> \<Sigma> es as1 \<Sigma>1 \<Longrightarrow> (\<forall>as2 \<Sigma>2. eval_e_list \<eta> \<Sigma> es as2 \<Sigma>2 \<longrightarrow> as1 = as2 \<and> \<Sigma>1 = \<Sigma>2))"
proof (induction rule: eval_e_eval_e_list.inducts)
  case (E_Real \<eta> \<Sigma> n)
  show ?case
  proof (intro allI impI)
    fix v2 \<Sigma>2 assume "eval_e \<eta> \<Sigma> (EReal n) v2 \<Sigma>2"
    then show "VScalar (SReal (Some n)) = v2 \<and> \<Sigma> = \<Sigma>2"
      by (cases rule: eval_e.cases) simp_all
  qed
next
  case (E_Var \<eta> x v \<Sigma>)
  show ?case
  proof (intro allI impI)
    fix v2 \<Sigma>2 assume "eval_e \<eta> \<Sigma> (EVar x) v2 \<Sigma>2"
    then show "v = v2 \<and> \<Sigma> = \<Sigma>2"
      using E_Var.hyps by (cases rule: eval_e.cases) simp_all
  qed
next
  case (E_Dist \<nu> s \<Sigma> \<eta>)
  show ?case
  proof (intro allI impI)
    fix v2 \<Sigma>2 assume "eval_e \<eta> \<Sigma> (EDist \<nu>) v2 \<Sigma>2"
    then show "VScalar (SRV (proj_inst s)) = v2 \<and> \<Sigma>(s \<mapsto> embed_real_law \<nu>) = \<Sigma>2"
      using E_Dist.hyps by (cases rule: eval_e.cases) simp_all
  qed
next
  case (E_Op \<eta> \<Sigma> e1 v1 \<Sigma>1 e2 v2 \<Sigma>2 bop v)
  show ?case
  proof (intro allI impI)
    fix v' \<Sigma>' assume "eval_e \<eta> \<Sigma> (EOp bop e1 e2) v' \<Sigma>'"
    then obtain v1' \<Sigma>1' v2' where
      ev1': "eval_e \<eta> \<Sigma> e1 v1' \<Sigma>1'" and
      ev2': "eval_e \<eta> \<Sigma>1' e2 v2' \<Sigma>'" and
      op': "op_val v1' bop v2' = Some v'"
      by (cases rule: eval_e.cases) auto
    from E_Op.IH(1) ev1' have eq1: "v1 = v1'" "\<Sigma>1 = \<Sigma>1'" by blast+
    from E_Op.IH(2) ev2' eq1(2) have eq2: "v2 = v2'" "\<Sigma>2 = \<Sigma>'" by blast+
    from E_Op.hyps(3) op' eq1(1) eq2(1) have "v = v'" by simp
    with eq2(2) show "v = v' \<and> \<Sigma>2 = \<Sigma>'" by simp
  qed
next
  case (E_Vector es \<eta> \<Sigma> as \<Sigma>')
  show ?case
  proof (intro allI impI)
    fix v2 \<Sigma>2 assume "eval_e \<eta> \<Sigma> (EVec es) v2 \<Sigma>2"
    then obtain as2 where "v2 = VVec as2" "eval_e_list \<eta> \<Sigma> es as2 \<Sigma>2"
      by (cases rule: eval_e.cases) auto
    with E_Vector.IH show "VVec as = v2 \<and> \<Sigma>' = \<Sigma>2" by blast
  qed
next
  case (E_Dist_Indep \<eta> \<Sigma> e X \<Sigma>1 s)
  show ?case
  proof (intro allI impI)
    fix v2 \<Sigma>2 assume "eval_e \<eta> \<Sigma> (EDistIndep e) v2 \<Sigma>2"
    then obtain X2 \<Sigma>1' s2 where
      ev': "eval_e \<eta> \<Sigma> e (VScalar (SRV X2)) \<Sigma>1'" and
      s2_eq: "s2 = fresh_inst \<Sigma>1'" and
      v2_eq: "v2 = VScalar (SRV (proj_inst s2))" and
      \<Sigma>2_eq: "\<Sigma>2 = \<Sigma>1'(s2 \<mapsto> out_law \<Sigma>1' (SRV X2))"
      by (cases rule: eval_e.cases) auto
    from E_Dist_Indep.IH ev' have "X = X2" "\<Sigma>1 = \<Sigma>1'" by auto
    with E_Dist_Indep.hyps(2) s2_eq v2_eq \<Sigma>2_eq
    show "VScalar (SRV (proj_inst s)) = v2 \<and> \<Sigma>1(s \<mapsto> out_law \<Sigma>1 (SRV X)) = \<Sigma>2" by simp
  qed
next
  case (E_List_Nil \<eta> \<Sigma>)
  show ?case
  proof (intro allI impI)
    fix as2 \<Sigma>2 assume "eval_e_list \<eta> \<Sigma> [] as2 \<Sigma>2"
    then show "[] = as2 \<and> \<Sigma> = \<Sigma>2"
      by (cases rule: eval_e_list.cases) simp_all
  qed
next
  case (E_List_Cons \<eta> \<Sigma> e a \<Sigma>1 es as \<Sigma>')
  show ?case
  proof (intro allI impI)
    fix as2 \<Sigma>2 assume "eval_e_list \<eta> \<Sigma> (e # es) as2 \<Sigma>2"
    then obtain a2 \<Sigma>1' as2' where
      as2_eq: "as2 = a2 # as2'" and
      ev_e': "eval_e \<eta> \<Sigma> e (VScalar a2) \<Sigma>1'" and
      ev_es': "eval_e_list \<eta> \<Sigma>1' es as2' \<Sigma>2"
      by (cases rule: eval_e_list.cases) auto
    from E_List_Cons.IH(1) ev_e' have eq1: "a = a2" "\<Sigma>1 = \<Sigma>1'" by auto
    from E_List_Cons.IH(2) ev_es' eq1(2) have eq2: "as = as2'" "\<Sigma>' = \<Sigma>2" by blast+
    with as2_eq eq1(1) show "a # as = as2 \<and> \<Sigma>' = \<Sigma>2" by simp
  qed
qed

lemma eval_e_det:
  assumes "eval_e \<eta> \<Sigma> e v1 \<Sigma>1" "eval_e \<eta> \<Sigma> e v2 \<Sigma>2"
  shows "v1 = v2 \<and> \<Sigma>1 = \<Sigma>2"
  using eval_e_and_list_det(1)[OF assms(1)] assms(2) by blast

lemma eval_s_det:
  assumes "eval_s \<eta> \<Sigma> s \<eta>1 \<Sigma>1" "eval_s \<eta> \<Sigma> s \<eta>2 \<Sigma>2"
  shows "\<eta>1 = \<eta>2 \<and> \<Sigma>1 = \<Sigma>2"
  using assms(1)
proof (cases rule: eval_s.cases)
  case (S_Assign e v x)
  from assms(2) \<open>s = SAssign x e\<close> have "eval_s \<eta> \<Sigma> (SAssign x e) \<eta>2 \<Sigma>2" by simp
  then show ?thesis
  proof (cases rule: eval_s.cases)
    case (S_Assign v2)
    from eval_e_det[OF \<open>eval_e \<eta> \<Sigma> e v \<Sigma>1\<close> \<open>eval_e \<eta> \<Sigma> e v2 \<Sigma>2\<close>]
      \<open>\<eta>1 = \<eta>(x \<mapsto> v)\<close> \<open>\<eta>2 = \<eta>(x \<mapsto> v2)\<close>
    show ?thesis by simp
  qed
next
  case (S_Update x a e b bop u)
  from assms(2) \<open>s = SUpdate x bop e\<close> have "eval_s \<eta> \<Sigma> (SUpdate x bop e) \<eta>2 \<Sigma>2" by simp
  then show ?thesis
  proof (cases rule: eval_s.cases)
    case (S_Update a2 b2 u2)
    from \<open>\<eta> x = Some a\<close> \<open>\<eta> x = Some a2\<close> have eq_a: "a = a2" by simp
    from eval_e_det[OF \<open>eval_e \<eta> \<Sigma> e b \<Sigma>1\<close> \<open>eval_e \<eta> \<Sigma> e b2 \<Sigma>2\<close>]
    have eq_b: "b = b2" "\<Sigma>1 = \<Sigma>2" by simp_all
    from \<open>op_val a bop b = Some u\<close> \<open>op_val a2 bop b2 = Some u2\<close> eq_a eq_b(1)
    have "u = u2" by simp
    with \<open>\<eta>1 = \<eta>(x \<mapsto> u)\<close> \<open>\<eta>2 = \<eta>(x \<mapsto> u2)\<close> eq_b(2) show ?thesis by simp
  qed
next
  case (S_Expr e v)
  from assms(2) \<open>s = SExpr e\<close> have "eval_s \<eta> \<Sigma> (SExpr e) \<eta>2 \<Sigma>2" by simp
  then show ?thesis
  proof (cases rule: eval_s.cases)
    case (S_Expr v2)
    from eval_e_det[OF \<open>eval_e \<eta> \<Sigma> e v \<Sigma>1\<close> \<open>eval_e \<eta> \<Sigma> e v2 \<Sigma>2\<close>]
      \<open>\<eta>1 = \<eta>\<close> \<open>\<eta>2 = \<eta>\<close>
    show ?thesis by simp
  qed
qed

lemma eval_p_det:
  assumes "eval_p \<eta> \<Sigma> p \<rho>1" "eval_p \<eta> \<Sigma> p \<rho>2"
  shows "\<rho>1 = \<rho>2"
  using assms
proof (induction arbitrary: \<rho>2 rule: eval_p.induct)
  case (P_Return \<eta> \<Sigma> e a \<Sigma>1)
  from P_Return.prems obtain a2 \<Sigma>2 where
    ev2: "eval_e \<eta> \<Sigma> e (VScalar a2) \<Sigma>2" and rho2: "\<rho>2 = out_law \<Sigma>2 a2"
    by (cases rule: eval_p.cases) auto
  from eval_e_det[OF P_Return.hyps ev2] rho2 show ?case by simp
next
  case (P_Seq \<eta> \<Sigma> s \<eta>1 \<Sigma>1 p \<rho>)
  from P_Seq.prems obtain \<eta>2 \<Sigma>2 where
    ev_s2: "eval_s \<eta> \<Sigma> s \<eta>2 \<Sigma>2" and ev_p2: "eval_p \<eta>2 \<Sigma>2 p \<rho>2"
    by (cases rule: eval_p.cases) auto
  from eval_s_det[OF P_Seq.hyps(1) ev_s2] have "\<eta>1 = \<eta>2" "\<Sigma>1 = \<Sigma>2" by simp_all
  with P_Seq.IH ev_p2 show ?case by simp
qed

section \<open>Type Safety\<close>

theorem type_safety:
  assumes "has_type_p \<Gamma> p" "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "\<exists>!\<rho>. eval_p \<eta> \<Sigma> p \<rho> \<and> is_err_law \<rho>"
proof -
  from P4_totality[OF assms] obtain \<rho> where ev: "eval_p \<eta> \<Sigma> p \<rho>"
    by blast
  from state_agrees_imp_wf_state[OF assms(2)] have wf: "wf_state \<eta> \<Sigma>" .
  from T7_output_law[OF wf ev] have law: "is_err_law \<rho>" .
  show ?thesis
  proof (intro ex1I[of _ \<rho>])
    show "eval_p \<eta> \<Sigma> p \<rho> \<and> is_err_law \<rho>"
      using ev law by simp
  next
    fix \<rho>' assume "eval_p \<eta> \<Sigma> p \<rho>' \<and> is_err_law \<rho>'"
    then have "eval_p \<eta> \<Sigma> p \<rho>'" by simp
    from eval_p_det[OF this ev] show "\<rho>' = \<rho>" .
  qed
qed

end
