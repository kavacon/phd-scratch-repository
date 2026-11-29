theory Preservation
  imports Evaluation
begin

section \<open>T1: Canonical Forms\<close>

lemma T1_real:
  assumes "val_has_type \<Sigma> v (TScalar TReal)"
  shows "\<exists>r. v = VScalar (SReal r)"
  sorry

lemma T1_dist:
  assumes "val_has_type \<Sigma> v (TScalar TDist)"
  shows "\<exists>X. v = VScalar (SRV X) \<and> is_rv X \<and> reads_only_rv (dom \<Sigma>) X"
  sorry

lemma T1_vec:
  assumes "val_has_type \<Sigma> v (TVec \<alpha>s)"
  shows "\<exists>vs. v = VVec vs \<and> vs \<noteq> [] \<and> list_all2 (scalar_has_type \<Sigma>) vs \<alpha>s"
  sorry

lemma T1_scalar_iff:
  assumes "val_has_type \<Sigma> v \<tau>"
  shows "is_scalar_ty \<tau> \<longleftrightarrow> is_scalar_val v"
  sorry

lemma T1_real_unique:
  assumes "val_has_type \<Sigma> (VScalar (SReal r)) \<tau>"
  shows "\<tau> = TScalar TReal"
  sorry

section \<open>T2: Weakening\<close>

lemma T2_val:
  assumes "\<Sigma> \<sqsubseteq> \<Sigma>'" "val_has_type \<Sigma> v \<tau>"
  shows "val_has_type \<Sigma>' v \<tau>"
  sorry

lemma T2_agrees:
  assumes "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'" "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "state_agrees \<eta> \<Sigma>' \<Gamma>"
  sorry

lemma T2_out_law:
  assumes "wf_table \<Sigma>" "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'"
    "val_has_type \<Sigma> (VScalar a) (TScalar \<alpha>)"
  shows "out_law \<Sigma>' a = out_law \<Sigma> a"
  sorry

section \<open>T3: Operation Typing\<close>

lemma T3_op_typing:
  assumes "val_has_type \<Sigma> a \<tau>1" "val_has_type \<Sigma> b \<tau>2"
    "T_op bop \<tau>1 \<tau>2 = Some \<tau>" "op_val a bop b = Some v"
  shows "val_has_type \<Sigma> v \<tau>"
  sorry

section \<open>T4: Re-preparation Keeps Types\<close>

lemma T4_reprep:
  assumes "wf_table \<Sigma>" "val_has_type \<Sigma> (VScalar (SRV X)) (TScalar TDist)"
    "s = fresh_inst \<Sigma>" "\<Sigma>' = \<Sigma>(s \<mapsto> out_law \<Sigma> (SRV X))"
  shows "wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and> val_has_type \<Sigma>' (VScalar (SRV (proj_inst s))) (TScalar TDist)"
  sorry

lemma T4_reprep_scalar:
  assumes "wf_table \<Sigma>" "val_has_type \<Sigma> (VScalar a) (TScalar \<alpha>)"
    "reprep_scalar \<Sigma> a = (a', \<Sigma>')"
  shows "wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and> val_has_type \<Sigma>' (VScalar a') (TScalar \<alpha>)"
  sorry

section \<open>T5: Expression Preservation\<close>

lemma T5_expr_pres:
  assumes "has_type_e \<Gamma> e \<tau>" "state_agrees \<eta> \<Sigma> \<Gamma>" "eval_e \<eta> \<Sigma> e v \<Sigma>'"
  shows "\<Sigma> \<sqsubseteq> \<Sigma>' \<and> val_has_type \<Sigma>' v \<tau> \<and> state_agrees \<eta> \<Sigma>' \<Gamma>"
  sorry

section \<open>T6: Statement Preservation\<close>

lemma T6_stmt_pres:
  assumes "has_type_s \<Gamma> s \<Gamma>'" "state_agrees \<eta> \<Sigma> \<Gamma>" "eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>'"
  shows "\<Sigma> \<sqsubseteq> \<Sigma>' \<and> state_agrees \<eta>' \<Sigma>' \<Gamma>'"
  sorry

section \<open>T7: Output Law\<close>

lemma T7_output_law:
  assumes "wf_state \<eta> \<Sigma>" "eval_p \<eta> \<Sigma> p \<rho>"
  shows "is_err_law \<rho>"
  sorry

end
