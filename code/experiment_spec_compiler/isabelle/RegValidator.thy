theory RegValidator
  imports SymEvalReg Validator
begin

section \<open>Executable \<open>vreg\<close> Translation-Validation Checker and Soundness\<close>

text \<open>
  Top-level translation-validation checker (\<open>check_ir_reg_eq_result\<close>,
  \<open>check_reg_prog_eq_result\<close>, \<open>check_reg_prog_eq\<close>) and universal soundness
  theorem (\<open>check_reg_prog_eq_sound\<close>) composing \<open>Validator\<close>, \<open>SymEvalReg\<close>,
  and \<open>SymMatch\<close> over all \<open>wf_int_range_law_env\<close>.
\<close>

definition check_ir_reg_eq_result :: "ir_prog \<Rightarrow> reg_prog \<Rightarrow> string option" where
  "check_ir_reg_eq_result ir_post reg_p =
     (case sym_eval_ir ir_post of
        None \<Rightarrow> Some ''post-IR evaluation or typing failed''
      | Some (s_post, laws_post) \<Rightarrow>
          (case sym_eval_reg reg_p of
             None \<Rightarrow> Some ''vreg evaluation, bitwidth, pool, or release reversibility check failed''
           | Some (s_reg, laws_reg) \<Rightarrow>
               if \<not> match_sym_scalar laws_post (map fst laws_reg) s_post s_reg then
                 Some ''post-IR and vreg symbolic RV DAGs do not match''
               else None))"

definition check_reg_prog_eq_result ::
  "ast_prog \<Rightarrow> ir_prog \<Rightarrow> ir_prog \<Rightarrow> reg_prog \<Rightarrow> string option" where
  "check_reg_prog_eq_result ast ir_pre ir_post reg_p =
     (case check_prog_eq_result ast ir_pre ir_post of
        Some err \<Rightarrow> Some err
      | None \<Rightarrow> check_ir_reg_eq_result ir_post reg_p)"

definition check_reg_prog_eq ::
  "ast_prog \<Rightarrow> ir_prog \<Rightarrow> ir_prog \<Rightarrow> reg_prog \<Rightarrow> bool" where
  "check_reg_prog_eq ast ir_pre ir_post reg_p \<longleftrightarrow>
     (check_reg_prog_eq_result ast ir_pre ir_post reg_p = None)"

theorem check_reg_prog_eq_sound:
  assumes wf_laws: "wf_int_range_law_env L"
    and valid: "check_reg_prog_eq ast ir_pre ir_post reg_p"
  shows "\<exists>\<mu>. denote_p Map.empty Map.empty (interp_prog L ast) = Some \<mu> \<and>
             denote_ir L ir_pre = Some \<mu> \<and>
             denote_ir L ir_post = Some \<mu> \<and>
             denote_reg L reg_p = Some \<mu> \<and>
             eval_p Map.empty Map.empty (interp_prog L ast) \<mu>"
proof -
  from valid have
    base_ok: "check_prog_eq ast ir_pre ir_post" and
    reg_chk: "check_ir_reg_eq_result ir_post reg_p = None"
    by (auto simp: check_reg_prog_eq_def check_reg_prog_eq_result_def check_prog_eq_def
             split: option.splits)
  from wf_laws have wf_L: "wf_law_env L" by (rule wf_int_range_law_env_imp_wf)
  from check_prog_eq_sound[OF wf_L base_ok] obtain \<mu> where
    ast_mu: "denote_p Map.empty Map.empty (interp_prog L ast) = Some \<mu>" and
    pre_mu: "denote_ir L ir_pre = Some \<mu>" and
    post_mu: "denote_ir L ir_post = Some \<mu>" and
    eval_mu: "eval_p Map.empty Map.empty (interp_prog L ast) \<mu>"
    by blast
  from reg_chk obtain s_post laws_post s_reg laws_reg where
    post_term: "sym_eval_ir ir_post = Some (s_post, laws_post)" and
    reg_term: "sym_eval_reg reg_p = Some (s_reg, laws_reg)" and
    m_post_reg: "match_sym_scalar laws_post (map fst laws_reg) s_post s_reg"
    by (auto simp: check_ir_reg_eq_result_def split: option.splits prod.splits if_splits)
  from sym_eval_ir_sound[OF wf_L post_term]
  have post_leaves: "sym_leaves s_post \<subseteq> {..<length laws_post}"
    and post_eval: "denote_ir L ir_post =
                      Some (out_law (table_of_laws L laws_post) (sem_sym_scalar s_post))"
    by blast+
  from sym_eval_reg_sound[OF wf_laws reg_term]
  have reg_leaves: "sym_leaves s_reg \<subseteq> {..<length laws_reg}"
    and reg_eval: "denote_reg L reg_p =
                     Some (out_law (table_of_laws L (map fst laws_reg)) (sem_sym_scalar s_reg))"
    by blast+
  from reg_leaves have reg_leaves': "sym_leaves s_reg \<subseteq> {..<length (map fst laws_reg)}" by simp
  from match_sym_scalar_sound[OF wf_L post_leaves reg_leaves' m_post_reg]
  have match_eq:
    "out_law (table_of_laws L (map fst laws_reg)) (sem_sym_scalar s_reg) =
     out_law (table_of_laws L laws_post) (sem_sym_scalar s_post)" by simp
  from post_mu post_eval reg_eval match_eq
  have reg_mu: "denote_reg L reg_p = Some \<mu>" by simp
  from ast_mu pre_mu post_mu reg_mu eval_mu
  show ?thesis by (intro exI[of _ \<mu>]) blast
qed

end
