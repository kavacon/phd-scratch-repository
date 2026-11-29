theory TypeSafety
  imports Progress
begin

section \<open>Direct Determinism\<close>

lemma eval_e_det:
  assumes "eval_e \<eta> \<Sigma> e v1 \<Sigma>1" "eval_e \<eta> \<Sigma> e v2 \<Sigma>2"
  shows "v1 = v2 \<and> \<Sigma>1 = \<Sigma>2"
  sorry

lemma eval_s_det:
  assumes "eval_s \<eta> \<Sigma> s \<eta>1 \<Sigma>1" "eval_s \<eta> \<Sigma> s \<eta>2 \<Sigma>2"
  shows "\<eta>1 = \<eta>2 \<and> \<Sigma>1 = \<Sigma>2"
  sorry

lemma eval_p_det:
  assumes "eval_p \<eta> \<Sigma> p \<rho>1" "eval_p \<eta> \<Sigma> p \<rho>2"
  shows "\<rho>1 = \<rho>2"
  sorry

section \<open>Type Safety\<close>

theorem type_safety:
  assumes "has_type_p \<Gamma> p" "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "\<exists>!\<rho>. eval_p \<eta> \<Sigma> p \<rho> \<and> is_err_law \<rho>"
  sorry

end
