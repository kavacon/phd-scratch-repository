theory Progress
  imports Preservation
begin

section \<open>P1: Operation Progress\<close>

lemma P1_op_progress:
  assumes "val_has_type \<Sigma> a \<tau>1" "val_has_type \<Sigma> b \<tau>2" "T_op bop \<tau>1 \<tau>2 = Some \<tau>"
  shows "\<exists>v. op_val a bop b = Some v"
  sorry

section \<open>P2: Expression Progress\<close>

lemma P2_expr_progress:
  assumes "has_type_e \<Gamma> e \<tau>" "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "\<exists>v \<Sigma>'. eval_e \<eta> \<Sigma> e v \<Sigma>'"
  sorry

section \<open>P3: Statement Progress\<close>

lemma P3_stmt_progress:
  assumes "has_type_s \<Gamma> s \<Gamma>'" "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "\<exists>\<eta>' \<Sigma>'. eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>'"
  sorry

section \<open>P4: Program Totality\<close>

lemma P4_totality:
  assumes "has_type_p \<Gamma> p" "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "\<exists>\<rho>. eval_p \<eta> \<Sigma> p \<rho>"
  sorry

end
