theory Validator
  imports SymEvalAST SymEvalIR SymMatch
begin

section \<open>Executable Equivalence Validator and Universal Soundness\<close>

text \<open>
  Top-level translation-validation checker (\<open>check_prog_eq_result\<close>,
  \<open>check_prog_eq\<close>) and universal soundness theorem (\<open>check_prog_eq_sound\<close>)
  composing \<open>SymEvalAST\<close>, \<open>SymEvalIR\<close>, and \<open>SymMatch\<close>.
\<close>

definition check_prog_eq_result :: "ast_prog \<Rightarrow> ir_prog \<Rightarrow> ir_prog \<Rightarrow> string option" where
  "check_prog_eq_result ast ir_pre ir_post =
     (case sym_eval_ast ast of
        None \<Rightarrow> Some ''AST evaluation or typing failed''
      | Some (s_ast, laws_ast) \<Rightarrow>
          (case sym_eval_ir ir_pre of
             None \<Rightarrow> Some ''pre-IR evaluation or typing failed''
           | Some (s_pre, laws_pre) \<Rightarrow>
               (case sym_eval_ir ir_post of
                  None \<Rightarrow> Some ''post-IR evaluation or typing failed''
                | Some (s_post, laws_post) \<Rightarrow>
                    if \<not> match_sym_scalar laws_ast laws_pre s_ast s_pre then
                      Some ''AST and pre-IR symbolic RV DAGs do not match''
                    else if \<not> match_sym_scalar laws_pre laws_post s_pre s_post then
                      Some ''pre-IR and post-IR symbolic RV DAGs do not match''
                    else None)))"

definition check_prog_eq :: "ast_prog \<Rightarrow> ir_prog \<Rightarrow> ir_prog \<Rightarrow> bool" where
  "check_prog_eq ast ir_pre ir_post \<longleftrightarrow> (check_prog_eq_result ast ir_pre ir_post = None)"

theorem check_prog_eq_sound:
  assumes wf_laws: "wf_law_env L"
    and valid: "check_prog_eq ast ir_pre ir_post"
  shows "\<exists>\<mu>. denote_p Map.empty Map.empty (interp_prog L ast) = Some \<mu> \<and>
             denote_ir L ir_pre = Some \<mu> \<and>
             denote_ir L ir_post = Some \<mu> \<and>
             eval_p Map.empty Map.empty (interp_prog L ast) \<mu>"
proof -
  from valid obtain s_ast laws_ast s_pre laws_pre s_post laws_post where
    ast_term: "sym_eval_ast ast = Some (s_ast, laws_ast)" and
    pre_term: "sym_eval_ir ir_pre = Some (s_pre, laws_pre)" and
    post_term: "sym_eval_ir ir_post = Some (s_post, laws_post)" and
    m_ast_pre: "match_sym_scalar laws_ast laws_pre s_ast s_pre" and
    m_pre_post: "match_sym_scalar laws_pre laws_post s_pre s_post"
    by (auto simp: check_prog_eq_def check_prog_eq_result_def split: option.splits prod.splits if_splits)
  from sym_eval_ast_sound[OF wf_laws ast_term]
  have ast_eval: "sym_leaves s_ast \<subseteq> {..<length laws_ast}"
    "denote_p Map.empty Map.empty (interp_prog L ast) =
       Some (out_law (table_of_laws L laws_ast) (sem_sym_scalar s_ast))" by blast+
  from sym_eval_ir_sound[OF wf_laws pre_term]
  have pre_eval: "sym_leaves s_pre \<subseteq> {..<length laws_pre}"
    "denote_ir L ir_pre =
       Some (out_law (table_of_laws L laws_pre) (sem_sym_scalar s_pre))" by blast+
  from sym_eval_ir_sound[OF wf_laws post_term]
  have post_eval: "sym_leaves s_post \<subseteq> {..<length laws_post}"
    "denote_ir L ir_post =
       Some (out_law (table_of_laws L laws_post) (sem_sym_scalar s_post))" by blast+
  from match_sym_scalar_sound[OF wf_laws ast_eval(1) pre_eval(1) m_ast_pre]
  have match_ast_pre:
    "out_law (table_of_laws L laws_pre) (sem_sym_scalar s_pre) =
     out_law (table_of_laws L laws_ast) (sem_sym_scalar s_ast)" by simp
  from match_sym_scalar_sound[OF wf_laws pre_eval(1) post_eval(1) m_pre_post]
  have match_pre_post:
    "out_law (table_of_laws L laws_post) (sem_sym_scalar s_post) =
     out_law (table_of_laws L laws_pre) (sem_sym_scalar s_pre)" by simp
  let ?\<mu> = "out_law (table_of_laws L laws_ast) (sem_sym_scalar s_ast)"
  from ast_eval(2) pre_eval(2) post_eval(2) match_ast_pre match_pre_post
  show ?thesis by (intro exI[of _ ?\<mu>]) (simp add: A1_adequacy_p)
qed

end
