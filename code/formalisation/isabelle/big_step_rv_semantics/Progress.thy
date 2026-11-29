theory Progress
  imports Preservation
begin

section \<open>P1: Operation Progress\<close>

lemma P1_op_progress:
  assumes "val_has_type \<Sigma> a \<tau>1" "val_has_type \<Sigma> b \<tau>2" "T_op bop \<tau>1 \<tau>2 = Some \<tau>"
  shows "\<exists>v. op_val a bop b = Some v"
  using assms
  by (cases a; cases b; cases \<tau>1; cases \<tau>2; cases bop)
     (auto dest!: list_all2_lengthD split: if_splits)

section \<open>P2: Expression Progress\<close>

lemma P2_expr_progress:
  assumes "has_type_e \<Gamma> e \<tau>" "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "\<exists>v \<Sigma>'. eval_e \<eta> \<Sigma> e v \<Sigma>'"
  using assms
proof (induction arbitrary: \<Sigma> rule: has_type_e.induct)
  case (T_Real \<Gamma> n)
  show ?case
    by (intro exI, rule E_Real)
next
  case (T_Var \<Gamma> x \<tau>)
  from T_Var.prems T_Var.hyps obtain v where "\<eta> x = Some v"
    unfolding state_agrees_def by blast
  then show ?case
    by (intro exI, rule E_Var)
next
  case (T_Dist \<nu> \<Gamma>)
  show ?case
    by (intro exI, rule E_Dist[OF T_Dist.hyps refl])
next
  case (T_Vector es \<Gamma> \<alpha>s)
  have "\<exists>as \<Sigma>'. eval_e_list \<eta> \<Sigma> es as \<Sigma>'"
    using T_Vector.IH T_Vector.prems
  proof (induction arbitrary: \<Sigma> rule: list_all2_induct)
    case Nil
    show ?case
      by (intro exI, rule E_List_Nil)
  next
    case (Cons e es \<alpha> \<alpha>s)
    from Cons.hyps(1) have ty_e: "has_type_e \<Gamma> e (TScalar \<alpha>)"
      and prog_e: "\<And>\<Sigma>. state_agrees \<eta> \<Sigma> \<Gamma> \<Longrightarrow> \<exists>v \<Sigma>'. eval_e \<eta> \<Sigma> e v \<Sigma>'"
      by simp_all
    from prog_e[OF Cons.prems] obtain v \<Sigma>1 where ev_e: "eval_e \<eta> \<Sigma> e v \<Sigma>1"
      by blast
    from T5_expr_pres[OF ty_e Cons.prems ev_e]
    have vty: "val_has_type \<Sigma>1 v (TScalar \<alpha>)" and ag1: "state_agrees \<eta> \<Sigma>1 \<Gamma>"
      by simp_all
    from vty obtain a where v_eq: "v = VScalar a"
      by (cases v) simp_all
    from ev_e v_eq have ev_e': "eval_e \<eta> \<Sigma> e (VScalar a) \<Sigma>1"
      by simp
    from Cons.IH[OF ag1] obtain as \<Sigma>' where ev_es: "eval_e_list \<eta> \<Sigma>1 es as \<Sigma>'"
      by blast
    from E_List_Cons[OF ev_e' ev_es] show ?case
      by blast
  qed
  then obtain as \<Sigma>' where "eval_e_list \<eta> \<Sigma> es as \<Sigma>'"
    by blast
  with T_Vector.hyps(1) show ?case
    by (intro exI, rule E_Vector)
next
  case (T_Op \<Gamma> e1 \<tau>1 e2 \<tau>2 bop \<tau>)
  from T_Op.IH(1)[OF T_Op.prems] obtain v1 \<Sigma>1 where ev1: "eval_e \<eta> \<Sigma> e1 v1 \<Sigma>1"
    by blast
  from T5_expr_pres[OF T_Op.hyps(1) T_Op.prems ev1]
  have v1_ty: "val_has_type \<Sigma>1 v1 \<tau>1" and ag1: "state_agrees \<eta> \<Sigma>1 \<Gamma>"
    by simp_all
  from T_Op.IH(2)[OF ag1] obtain v2 \<Sigma>2 where ev2: "eval_e \<eta> \<Sigma>1 e2 v2 \<Sigma>2"
    by blast
  from T5_expr_pres[OF T_Op.hyps(2) ag1 ev2]
  have ext12: "\<Sigma>1 \<sqsubseteq> \<Sigma>2" and v2_ty: "val_has_type \<Sigma>2 v2 \<tau>2"
    by simp_all
  from T2_val[OF ext12 v1_ty] have v1_ty2: "val_has_type \<Sigma>2 v1 \<tau>1" .
  from P1_op_progress[OF v1_ty2 v2_ty T_Op.hyps(3)]
  obtain v where op_v: "op_val v1 bop v2 = Some v"
    by blast
  from ev1 ev2 op_v show ?case
    by (intro exI, rule E_Op)
qed

section \<open>P3: Statement Progress\<close>

lemma eval_vec_assign_progress:
  assumes "list_all2 (\<lambda>e \<alpha>. has_type_e \<Gamma> e (TScalar \<alpha>)) es \<alpha>s"
    "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "\<exists>as \<Sigma>'. eval_vec_assign \<eta> \<Sigma> es as \<Sigma>'"
  using assms
proof (induction arbitrary: \<Sigma> rule: list_all2_induct)
  case Nil
  show ?case
    by (intro exI, rule EVA_Nil)
next
  case (Cons e es \<alpha> \<alpha>s)
  from P2_expr_progress[OF Cons.hyps(1) Cons.prems]
  obtain v \<Sigma>1 where ev_e: "eval_e \<eta> \<Sigma> e v \<Sigma>1"
    by blast
  from T5_expr_pres[OF Cons.hyps(1) Cons.prems ev_e]
  have vty: "val_has_type \<Sigma>1 v (TScalar \<alpha>)" and ag1: "state_agrees \<eta> \<Sigma>1 \<Gamma>"
    by simp_all
  from vty obtain a where v_eq: "v = VScalar a"
    by (cases v) simp_all
  obtain a' \<Sigma>2 where commit_eq: "commit_assign_scalar e \<Sigma>1 a = (a', \<Sigma>2)"
    by (cases "commit_assign_scalar e \<Sigma>1 a") blast
  have ag2: "state_agrees \<eta> \<Sigma>2 \<Gamma>"
  proof (cases "is_var_or_dist e")
    case True
    with commit_eq ag1 show ?thesis
      by (simp add: commit_assign_scalar_def)
  next
    case False
    with commit_eq have rep: "reprep_scalar \<Sigma>1 a = (a', \<Sigma>2)"
      by (simp add: commit_assign_scalar_def)
    from ag1 have wf1: "wf_table \<Sigma>1"
      by (simp add: state_agrees_def)
    from T4_reprep_scalar[OF wf1 _ rep] vty v_eq
    have "wf_table \<Sigma>2" and "\<Sigma>1 \<sqsubseteq> \<Sigma>2"
      by simp_all
    from T2_agrees[OF this ag1] show ?thesis .
  qed
  from Cons.IH[OF ag2] obtain as \<Sigma>' where ev_es: "eval_vec_assign \<eta> \<Sigma>2 es as \<Sigma>'"
    by blast
  from ev_e v_eq have ev_e': "eval_e \<eta> \<Sigma> e (VScalar a) \<Sigma>1"
    by simp
  from EVA_Cons[OF ev_e' commit_eq ev_es] show ?case
    by blast
qed

lemma P3_stmt_progress:
  assumes "has_type_s \<Gamma> s \<Gamma>'" "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "\<exists>\<eta>' \<Sigma>'. eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>'"
  using assms
proof (cases rule: has_type_s.cases)
  case (T_Expr e \<tau>)
  from P2_expr_progress[OF T_Expr(3) assms(2)]
  obtain v \<Sigma>1 where ev: "eval_e \<eta> \<Sigma> e v \<Sigma>1"
    by blast
  from S_Expr[OF ev] T_Expr(1) show ?thesis
    by blast
next
  case (T_Update x \<tau>x e \<sigma> bop \<tau>)
  from assms(2) T_Update(3) obtain a where eta_x: "\<eta> x = Some a" and a_ty: "val_has_type \<Sigma> a \<tau>x"
    unfolding state_agrees_def by blast
  from P2_expr_progress[OF T_Update(4) assms(2)]
  obtain b \<Sigma>1 where ev_e: "eval_e \<eta> \<Sigma> e b \<Sigma>1"
    by blast
  from T5_expr_pres[OF T_Update(4) assms(2) ev_e]
  have ext: "\<Sigma> \<sqsubseteq> \<Sigma>1" and b_ty: "val_has_type \<Sigma>1 b \<sigma>"
    by simp_all
  from T2_val[OF ext a_ty] have a_ty1: "val_has_type \<Sigma>1 a \<tau>x" .
  from P1_op_progress[OF a_ty1 b_ty T_Update(5)]
  obtain u where op_u: "op_val a bop b = Some u"
    by blast
  from S_Update[OF eta_x ev_e op_u] T_Update(1) show ?thesis
    by blast
next
  case (T_Assign e \<tau> x)
  from T_Assign(3) show ?thesis
  proof (cases rule: has_type_e.cases)
    case (T_Real n)
    have ev: "eval_e \<eta> \<Sigma> (EReal n) (VScalar (SReal (Some n))) \<Sigma>"
      by (rule E_Real)
    from S_Assign_Keep[OF ev] T_Assign(1) T_Real(1) show ?thesis
      by auto
  next
    case (T_Var y)
    from P2_expr_progress[OF T_Assign(3) assms(2)]
    obtain v \<Sigma>1 where ev: "eval_e \<eta> \<Sigma> e v \<Sigma>1"
      by blast
    from S_Assign_Keep[OF ev] T_Assign(1) T_Var(1) show ?thesis
      by auto
  next
    case (T_Dist \<nu>)
    from P2_expr_progress[OF T_Assign(3) assms(2)]
    obtain v \<Sigma>1 where ev: "eval_e \<eta> \<Sigma> e v \<Sigma>1"
      by blast
    from S_Assign_Keep[OF ev] T_Assign(1) T_Dist(1) show ?thesis
      by auto
  next
    case (T_Vector es \<alpha>s)
    from eval_vec_assign_progress[OF T_Vector(4) assms(2)]
    obtain as \<Sigma>' where ev_vec: "eval_vec_assign \<eta> \<Sigma> es as \<Sigma>'"
      by blast
    from S_Assign_Vector[OF T_Vector(3) ev_vec] T_Assign(1) T_Vector(1) show ?thesis
      by blast
  next
    case (T_Op e1 \<tau>1 e2 \<tau>2 bop)
    from P2_expr_progress[OF T_Op(2) assms(2)]
    obtain w \<Sigma>1 where ev1: "eval_e \<eta> \<Sigma> e1 w \<Sigma>1"
      by blast
    from T5_expr_pres[OF T_Op(2) assms(2) ev1]
    have w_ty: "val_has_type \<Sigma>1 w \<tau>1" and ag1: "state_agrees \<eta> \<Sigma>1 \<Gamma>"
      by simp_all
    from P2_expr_progress[OF T_Op(3) ag1]
    obtain u \<Sigma>0 where ev2: "eval_e \<eta> \<Sigma>1 e2 u \<Sigma>0"
      by blast
    from T5_expr_pres[OF T_Op(3) ag1 ev2]
    have ext10: "\<Sigma>1 \<sqsubseteq> \<Sigma>0" and u_ty: "val_has_type \<Sigma>0 u \<tau>2"
      by simp_all
    from T2_val[OF ext10 w_ty] have w_ty0: "val_has_type \<Sigma>0 w \<tau>1" .
    from P1_op_progress[OF w_ty0 u_ty T_Op(4)]
    obtain v where op_v: "op_val w bop u = Some v"
      by blast
    show ?thesis
    proof (cases v)
      case (VScalar a)
      show ?thesis
      proof (cases a)
        case (SReal r)
        from op_v VScalar SReal have op_r: "op_val w bop u = Some (VScalar (SReal r))"
          by simp
        from E_Op[OF ev1 ev2 op_r] have ev: "eval_e \<eta> \<Sigma> (EOp bop e1 e2) (VScalar (SReal r)) \<Sigma>0" .
        from S_Assign_Keep[OF ev] T_Assign(1) T_Op(1) show ?thesis
          by auto
      next
        case (SRV X)
        from op_v VScalar SRV have op_X: "op_val w bop u = Some (VScalar (SRV X))"
          by simp
        from E_Op[OF ev1 ev2 op_X] have ev: "eval_e \<eta> \<Sigma> (EOp bop e1 e2) (VScalar (SRV X)) \<Sigma>0" .
        from S_Assign_Computed_Scalar[OF _ _ ev refl] T_Assign(1) T_Op(1) show ?thesis
          by auto
      qed
    next
      case (VVec cs)
      from op_v VVec have vops: "vec_op_scalars w bop u = Some cs"
        by (simp add: op_val_VVec_iff)
      obtain cs' \<Sigma>' where rep: "reprep_vec \<Sigma>0 cs = (cs', \<Sigma>')"
        by (cases "reprep_vec \<Sigma>0 cs") blast
      from S_Assign_Computed_Vector[OF ev1 ev2 vops rep] T_Assign(1) T_Op(1) show ?thesis
        by blast
    qed
  qed
qed

section \<open>P4: Program Totality\<close>

lemma P4_totality:
  assumes "has_type_p \<Gamma> p" "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "\<exists>\<rho>. eval_p \<eta> \<Sigma> p \<rho>"
  using assms
proof (induction arbitrary: \<eta> \<Sigma> rule: has_type_p.induct)
  case (T_Return \<Gamma> e \<alpha>)
  from P2_expr_progress[OF T_Return.hyps T_Return.prems]
  obtain v \<Sigma>1 where ev: "eval_e \<eta> \<Sigma> e v \<Sigma>1"
    by blast
  from T5_expr_pres[OF T_Return.hyps T_Return.prems ev]
  have vty: "val_has_type \<Sigma>1 v (TScalar \<alpha>)"
    by simp
  from vty obtain a where "v = VScalar a"
    by (cases v) simp_all
  with ev have "eval_e \<eta> \<Sigma> e (VScalar a) \<Sigma>1"
    by simp
  from P_Return[OF this] show ?case
    by blast
next
  case (T_Sequence \<Gamma> s \<Gamma>1 p)
  from P3_stmt_progress[OF T_Sequence.hyps(1) T_Sequence.prems]
  obtain \<eta>1 \<Sigma>1 where ev_s: "eval_s \<eta> \<Sigma> s \<eta>1 \<Sigma>1"
    by blast
  from T6_stmt_pres[OF T_Sequence.hyps(1) T_Sequence.prems ev_s]
  have ag1: "state_agrees \<eta>1 \<Sigma>1 \<Gamma>1"
    by simp
  from T_Sequence.IH[OF ag1] obtain \<rho> where ev_p: "eval_p \<eta>1 \<Sigma>1 p \<rho>"
    by blast
  from ev_s ev_p show ?case
    by (intro exI, rule P_Seq)
qed

end
