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

lemma eval_vec_assign_det:
  assumes "eval_vec_assign \<eta> \<Sigma> es as1 \<Sigma>1" "eval_vec_assign \<eta> \<Sigma> es as2 \<Sigma>2"
  shows "as1 = as2 \<and> \<Sigma>1 = \<Sigma>2"
  using assms
proof (induction arbitrary: as2 \<Sigma>2 rule: eval_vec_assign.induct)
  case (EVA_Nil \<eta> \<Sigma>)
  from EVA_Nil.prems show ?case
    by (cases rule: eval_vec_assign.cases) simp_all
next
  case (EVA_Cons \<eta> \<Sigma> e a \<Sigma>1 a' \<Sigma>mid es as \<Sigma>')
  from EVA_Cons.prems obtain b \<Sigma>1' b' \<Sigma>mid' bs where
    as2_eq: "as2 = b' # bs" and
    ev_e': "eval_e \<eta> \<Sigma> e (VScalar b) \<Sigma>1'" and
    com': "commit_assign_scalar e \<Sigma>1' b = (b', \<Sigma>mid')" and
    ev_es': "eval_vec_assign \<eta> \<Sigma>mid' es bs \<Sigma>2"
    by (cases rule: eval_vec_assign.cases) auto
  from eval_e_det[OF EVA_Cons.hyps(1) ev_e'] have eq1: "a = b" "\<Sigma>1 = \<Sigma>1'" by simp_all
  from EVA_Cons.hyps(2) com' eq1 have eq2: "a' = b'" "\<Sigma>mid = \<Sigma>mid'" by simp_all
  from EVA_Cons.IH[of bs \<Sigma>2] ev_es' eq2(2) have "as = bs \<and> \<Sigma>' = \<Sigma>2" by simp
  with as2_eq eq2(1) show ?case by simp
qed

lemma eval_s_det:
  assumes "eval_s \<eta> \<Sigma> s \<eta>1 \<Sigma>1" "eval_s \<eta> \<Sigma> s \<eta>2 \<Sigma>2"
  shows "\<eta>1 = \<eta>2 \<and> \<Sigma>1 = \<Sigma>2"
  using assms(1)
proof (cases rule: eval_s.cases)
  case (S_Assign_Keep e v x)
  from assms(2) \<open>s = SAssign x e\<close> have "eval_s \<eta> \<Sigma> (SAssign x e) \<eta>2 \<Sigma>2" by simp
  then show ?thesis
  proof (cases rule: eval_s.cases)
    case (S_Assign_Keep v2)
    from eval_e_det[OF \<open>eval_e \<eta> \<Sigma> e v \<Sigma>1\<close> \<open>eval_e \<eta> \<Sigma> e v2 \<Sigma>2\<close>]
      \<open>\<eta>1 = \<eta>(x \<mapsto> v)\<close> \<open>\<eta>2 = \<eta>(x \<mapsto> v2)\<close>
    show ?thesis by simp
  next
    case (S_Assign_Computed_Scalar X \<Sigma>1' s')
    from eval_e_det[OF \<open>eval_e \<eta> \<Sigma> e v \<Sigma>1\<close> \<open>eval_e \<eta> \<Sigma> e (VScalar (SRV X)) \<Sigma>1'\<close>]
      \<open>is_var_or_dist e \<or> is_real_val v\<close> \<open>\<not> is_var_or_dist e\<close>
    show ?thesis by simp
  next
    case (S_Assign_Vector es as)
    from \<open>eval_e \<eta> \<Sigma> e v \<Sigma>1\<close> \<open>e = EVec es\<close> have "eval_e \<eta> \<Sigma> (EVec es) v \<Sigma>1" by simp
    then obtain vs where "v = VVec vs"
      by (cases rule: eval_e.cases) auto
    with \<open>is_var_or_dist e \<or> is_real_val v\<close> \<open>e = EVec es\<close>
    show ?thesis by simp
  next
    case (S_Assign_Computed_Vector e1 w \<Sigma>a e2 u \<Sigma>0 bop cs cs')
    have ev_vec: "eval_e \<eta> \<Sigma> (EOp bop e1 e2) (VVec cs) \<Sigma>0"
      by (rule E_Op[OF \<open>eval_e \<eta> \<Sigma> e1 w \<Sigma>a\<close> \<open>eval_e \<eta> \<Sigma>a e2 u \<Sigma>0\<close>
          vec_op_scalars_eq_op_val[OF \<open>vec_op_scalars w bop u = Some cs\<close>]])
    from \<open>eval_e \<eta> \<Sigma> e v \<Sigma>1\<close> \<open>e = EOp bop e1 e2\<close> have "eval_e \<eta> \<Sigma> (EOp bop e1 e2) v \<Sigma>1" by simp
    from eval_e_det[OF this ev_vec] \<open>is_var_or_dist e \<or> is_real_val v\<close> \<open>e = EOp bop e1 e2\<close>
    show ?thesis by simp
  qed
next
  case (S_Assign_Computed_Scalar e X \<Sigma>a sa x)
  from assms(2) \<open>s = SAssign x e\<close> have "eval_s \<eta> \<Sigma> (SAssign x e) \<eta>2 \<Sigma>2" by simp
  then show ?thesis
  proof (cases rule: eval_s.cases)
    case (S_Assign_Keep v2)
    from eval_e_det[OF \<open>eval_e \<eta> \<Sigma> e (VScalar (SRV X)) \<Sigma>a\<close> \<open>eval_e \<eta> \<Sigma> e v2 \<Sigma>2\<close>]
      \<open>\<not> is_var_or_dist e\<close> \<open>is_var_or_dist e \<or> is_real_val v2\<close>
    show ?thesis by auto
  next
    case (S_Assign_Computed_Scalar X2 \<Sigma>b sb)
    from eval_e_det[OF \<open>eval_e \<eta> \<Sigma> e (VScalar (SRV X)) \<Sigma>a\<close> \<open>eval_e \<eta> \<Sigma> e (VScalar (SRV X2)) \<Sigma>b\<close>]
    have "X = X2" "\<Sigma>a = \<Sigma>b" by simp_all
    with \<open>\<eta>1 = \<eta>(x \<mapsto> VScalar (SRV (proj_inst sa)))\<close>
      \<open>\<Sigma>1 = \<Sigma>a(sa \<mapsto> out_law \<Sigma>a (SRV X))\<close> \<open>sa = fresh_inst \<Sigma>a\<close>
      \<open>\<eta>2 = \<eta>(x \<mapsto> VScalar (SRV (proj_inst sb)))\<close>
      \<open>\<Sigma>2 = \<Sigma>b(sb \<mapsto> out_law \<Sigma>b (SRV X2))\<close> \<open>sb = fresh_inst \<Sigma>b\<close>
    show ?thesis by simp
  next
    case (S_Assign_Vector es as)
    from \<open>e = EVec es\<close> \<open>\<not> is_vec_expr e\<close> show ?thesis by simp
  next
    case (S_Assign_Computed_Vector e1 w \<Sigma>w e2 u \<Sigma>0 bop cs cs')
    have ev_vec: "eval_e \<eta> \<Sigma> (EOp bop e1 e2) (VVec cs) \<Sigma>0"
      by (rule E_Op[OF \<open>eval_e \<eta> \<Sigma> e1 w \<Sigma>w\<close> \<open>eval_e \<eta> \<Sigma>w e2 u \<Sigma>0\<close>
          vec_op_scalars_eq_op_val[OF \<open>vec_op_scalars w bop u = Some cs\<close>]])
    from \<open>eval_e \<eta> \<Sigma> e (VScalar (SRV X)) \<Sigma>a\<close> \<open>e = EOp bop e1 e2\<close>
    have "eval_e \<eta> \<Sigma> (EOp bop e1 e2) (VScalar (SRV X)) \<Sigma>a" by simp
    from eval_e_det[OF this ev_vec] show ?thesis by simp
  qed
next
  case (S_Assign_Vector es as x)
  from assms(2) \<open>s = SAssign x (EVec es)\<close> have "eval_s \<eta> \<Sigma> (SAssign x (EVec es)) \<eta>2 \<Sigma>2" by simp
  then show ?thesis
  proof (cases rule: eval_s.cases)
    case (S_Assign_Keep v2)
    from \<open>eval_e \<eta> \<Sigma> (EVec es) v2 \<Sigma>2\<close> obtain vs where "v2 = VVec vs"
      by (cases rule: eval_e.cases) auto
    with \<open>is_var_or_dist (EVec es) \<or> is_real_val v2\<close> show ?thesis by simp
  next
    case (S_Assign_Computed_Scalar X \<Sigma>b sb)
    from \<open>\<not> is_vec_expr (EVec es)\<close> show ?thesis by simp
  next
    case (S_Assign_Vector as2)
    from eval_vec_assign_det[OF \<open>eval_vec_assign \<eta> \<Sigma> es as \<Sigma>1\<close> \<open>eval_vec_assign \<eta> \<Sigma> es as2 \<Sigma>2\<close>]
      \<open>\<eta>1 = \<eta>(x \<mapsto> VVec as)\<close> \<open>\<eta>2 = \<eta>(x \<mapsto> VVec as2)\<close>
    show ?thesis by simp
  qed
next
  case (S_Assign_Computed_Vector e1 w \<Sigma>w e2 u \<Sigma>0 bop cs cs' x)
  from assms(2) \<open>s = SAssign x (EOp bop e1 e2)\<close>
  have "eval_s \<eta> \<Sigma> (SAssign x (EOp bop e1 e2)) \<eta>2 \<Sigma>2" by simp
  then show ?thesis
  proof (cases rule: eval_s.cases)
    case (S_Assign_Keep v2)
    have ev_vec: "eval_e \<eta> \<Sigma> (EOp bop e1 e2) (VVec cs) \<Sigma>0"
      by (rule E_Op[OF \<open>eval_e \<eta> \<Sigma> e1 w \<Sigma>w\<close> \<open>eval_e \<eta> \<Sigma>w e2 u \<Sigma>0\<close>
          vec_op_scalars_eq_op_val[OF \<open>vec_op_scalars w bop u = Some cs\<close>]])
    from eval_e_det[OF ev_vec \<open>eval_e \<eta> \<Sigma> (EOp bop e1 e2) v2 \<Sigma>2\<close>]
      \<open>is_var_or_dist (EOp bop e1 e2) \<or> is_real_val v2\<close>
    show ?thesis by auto
  next
    case (S_Assign_Computed_Scalar X \<Sigma>b sb)
    have ev_vec: "eval_e \<eta> \<Sigma> (EOp bop e1 e2) (VVec cs) \<Sigma>0"
      by (rule E_Op[OF \<open>eval_e \<eta> \<Sigma> e1 w \<Sigma>w\<close> \<open>eval_e \<eta> \<Sigma>w e2 u \<Sigma>0\<close>
          vec_op_scalars_eq_op_val[OF \<open>vec_op_scalars w bop u = Some cs\<close>]])
    from eval_e_det[OF ev_vec \<open>eval_e \<eta> \<Sigma> (EOp bop e1 e2) (VScalar (SRV X)) \<Sigma>b\<close>]
    show ?thesis by simp
  next
    case (S_Assign_Computed_Vector w2 \<Sigma>w2 u2 \<Sigma>02 cs2 cs2')
    from eval_e_det[OF \<open>eval_e \<eta> \<Sigma> e1 w \<Sigma>w\<close> \<open>eval_e \<eta> \<Sigma> e1 w2 \<Sigma>w2\<close>]
    have eq1: "w = w2" "\<Sigma>w = \<Sigma>w2" by simp_all
    from eval_e_det[OF \<open>eval_e \<eta> \<Sigma>w e2 u \<Sigma>0\<close>] \<open>eval_e \<eta> \<Sigma>w2 e2 u2 \<Sigma>02\<close> eq1(2)
    have eq2: "u = u2" "\<Sigma>0 = \<Sigma>02" by simp_all
    from \<open>vec_op_scalars w bop u = Some cs\<close> \<open>vec_op_scalars w2 bop u2 = Some cs2\<close> eq1(1) eq2(1)
    have eq3: "cs = cs2" by simp
    from \<open>reprep_vec \<Sigma>0 cs = (cs', \<Sigma>1)\<close> \<open>reprep_vec \<Sigma>02 cs2 = (cs2', \<Sigma>2)\<close> eq2(2) eq3
    have "cs' = cs2'" "\<Sigma>1 = \<Sigma>2" by simp_all
    with \<open>\<eta>1 = \<eta>(x \<mapsto> VVec cs')\<close> \<open>\<eta>2 = \<eta>(x \<mapsto> VVec cs2')\<close>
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
