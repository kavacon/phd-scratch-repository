theory Evaluation
  imports BigStep Foundations
begin

section \<open>E1: Tables Grow and Values Stay Readable\<close>

lemma E1_op:
  assumes "finite T" "wf_val a" "wf_val b"
    "reads_only_val T a" "reads_only_val T b"
    "op_val a bop b = Some v"
  shows "wf_val v \<and> reads_only_val T v"
  sorry

lemma E1_new_inst:
  assumes "wf_table \<Sigma>" "is_err_law \<nu>" "s = fresh_inst \<Sigma>" "\<Sigma>' = \<Sigma>(s \<mapsto> \<nu>)"
  shows "wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and>
         is_rv (proj_inst s) \<and> reads_only_rv (dom \<Sigma>') (proj_inst s) \<and>
         (\<forall>v. reads_only_val (dom \<Sigma>) v \<longrightarrow> reads_only_val (dom \<Sigma>') v)"
  sorry

lemma E1_eval_e:
  assumes "wf_state \<eta> \<Sigma>" "eval_e \<eta> \<Sigma> e v \<Sigma>'"
  shows "wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and> wf_val v \<and> reads_only_val (dom \<Sigma>') v"
  sorry

lemma E1_eval_s:
  assumes "wf_state \<eta> \<Sigma>" "eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>'"
  shows "\<Sigma> \<sqsubseteq> \<Sigma>' \<and> wf_state \<eta>' \<Sigma>'"
  sorry

section \<open>E2: Evaluation Reads Only the Names It Mentions\<close>

lemma E2_eval_e_names:
  assumes "\<forall>y \<in> expr_names e. \<eta> y = \<eta>' y"
  shows "eval_e \<eta> \<Sigma> e v \<Sigma>' \<longleftrightarrow> eval_e \<eta>' \<Sigma> e v \<Sigma>'"
  sorry

end
