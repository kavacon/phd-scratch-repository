theory Denotation
  imports TypeSafety
begin

text \<open>
  Functional denotational semantics and A1 adequacy for big-step RV programs.

  This theory provides the deterministic partial-function counterpart
  (\<open>denote_e\<close>, \<open>denote_e_list\<close>, \<open>denote_s\<close>, \<open>denote_p\<close>) to the big-step
  relational semantics (\<open>eval_e\<close>, \<open>eval_e_list\<close>, \<open>eval_s\<close>, \<open>eval_p\<close>) and
  proves bidirectional adequacy (A1) together with syntactic name-agreement
  lemmas for expression evaluation.
\<close>

section \<open>Denotational Semantics for Representations\<close>

text \<open>
  Direct recursive denotations for expressions, scalar expression lists,
  statements, and whole programs returning \<open>None\<close> on runtime/type failure.
\<close>

fun denote_e :: "val_env \<Rightarrow> law_table \<Rightarrow> expr \<Rightarrow> (val \<times> law_table) option"
  and denote_e_list :: "val_env \<Rightarrow> law_table \<Rightarrow> expr list \<Rightarrow> (scalar_val list \<times> law_table) option" where
  "denote_e \<eta> \<Sigma> (EReal n) = Some (VScalar (SReal (Some n)), \<Sigma>)"
| "denote_e \<eta> \<Sigma> (EVar x) = map_option (\<lambda>v. (v, \<Sigma>)) (\<eta> x)"
| "denote_e \<eta> \<Sigma> (EDist \<nu>) =
    (if is_real_law \<nu>
     then let s = fresh_inst \<Sigma> in Some (VScalar (SRV (proj_inst s)), \<Sigma>(s \<mapsto> embed_real_law \<nu>))
     else None)"
| "denote_e \<eta> \<Sigma> (EOp bop e1 e2) =
    (case denote_e \<eta> \<Sigma> e1 of
       None \<Rightarrow> None
     | Some (v1, \<Sigma>1) \<Rightarrow>
         (case denote_e \<eta> \<Sigma>1 e2 of
            None \<Rightarrow> None
          | Some (v2, \<Sigma>2) \<Rightarrow> map_option (\<lambda>v. (v, \<Sigma>2)) (op_val v1 bop v2)))"
| "denote_e \<eta> \<Sigma> (EVec es) =
    (if es = [] then None
     else map_option (\<lambda>(as, \<Sigma>'). (VVec as, \<Sigma>')) (denote_e_list \<eta> \<Sigma> es))"
| "denote_e \<eta> \<Sigma> (EDistIndep e) =
    (case denote_e \<eta> \<Sigma> e of
       Some (VScalar (SRV X), \<Sigma>1) \<Rightarrow>
         let s = fresh_inst \<Sigma>1 in
         Some (VScalar (SRV (proj_inst s)), \<Sigma>1(s \<mapsto> out_law \<Sigma>1 (SRV X)))
     | _ \<Rightarrow> None)"
| "denote_e_list \<eta> \<Sigma> [] = Some ([], \<Sigma>)"
| "denote_e_list \<eta> \<Sigma> (e # es) =
    (case denote_e \<eta> \<Sigma> e of
       None \<Rightarrow> None
     | Some (VScalar a, \<Sigma>1) \<Rightarrow>
         (case denote_e_list \<eta> \<Sigma>1 es of
            None \<Rightarrow> None
          | Some (as, \<Sigma>') \<Rightarrow> Some (a # as, \<Sigma>'))
     | Some (VVec _, _) \<Rightarrow> None)"

fun denote_s :: "val_env \<Rightarrow> law_table \<Rightarrow> stmt \<Rightarrow> (val_env \<times> law_table) option" where
  "denote_s \<eta> \<Sigma> (SAssign x e) =
    map_option (\<lambda>(v, \<Sigma>1). (\<eta>(x \<mapsto> v), \<Sigma>1)) (denote_e \<eta> \<Sigma> e)"
| "denote_s \<eta> \<Sigma> (SUpdate x bop e) =
    (case \<eta> x of
       None \<Rightarrow> None
     | Some a \<Rightarrow>
         (case denote_e \<eta> \<Sigma> e of
            None \<Rightarrow> None
          | Some (b, \<Sigma>1) \<Rightarrow> map_option (\<lambda>u. (\<eta>(x \<mapsto> u), \<Sigma>1)) (op_val a bop b)))"
| "denote_s \<eta> \<Sigma> (SExpr e) =
    map_option (\<lambda>(_, \<Sigma>1). (\<eta>, \<Sigma>1)) (denote_e \<eta> \<Sigma> e)"

fun denote_p :: "val_env \<Rightarrow> law_table \<Rightarrow> prog \<Rightarrow> real_err measure option" where
  "denote_p \<eta> \<Sigma> (PReturn e) =
    (case denote_e \<eta> \<Sigma> e of
       Some (VScalar a, \<Sigma>1) \<Rightarrow> Some (out_law \<Sigma>1 a)
     | _ \<Rightarrow> None)"
| "denote_p \<eta> \<Sigma> (PSeq s p) =
    (case denote_s \<eta> \<Sigma> s of
       None \<Rightarrow> None
     | Some (\<eta>1, \<Sigma>1) \<Rightarrow> denote_p \<eta>1 \<Sigma>1 p)"

section \<open>A1: Adequacy for Representations\<close>

text \<open>
  Equivalence between the big-step operational relations and the denotational
  functions, plus syntactic name-agreement properties for \<open>denote_e\<close> and
  \<open>denote_e_list\<close>.
\<close>

lemma A1_eval_e_mutual:
  shows "eval_e \<eta> \<Sigma> e v \<Sigma>' \<Longrightarrow> denote_e \<eta> \<Sigma> e = Some (v, \<Sigma>')"
    and "eval_e_list \<eta>2 \<Sigma>2 es as \<Sigma>2' \<Longrightarrow> denote_e_list \<eta>2 \<Sigma>2 es = Some (as, \<Sigma>2')"
  by (induction rule: eval_e_eval_e_list.inducts) (auto simp: Let_def)

lemma A1_denote_e_mutual:
  shows "denote_e \<eta> \<Sigma> e = Some (v, \<Sigma>') \<Longrightarrow> eval_e \<eta> \<Sigma> e v \<Sigma>'"
    and "denote_e_list \<eta>2 \<Sigma>2 es = Some (as, \<Sigma>2') \<Longrightarrow> eval_e_list \<eta>2 \<Sigma>2 es as \<Sigma>2'"
proof (induction \<eta> \<Sigma> e and \<eta>2 \<Sigma>2 es arbitrary: v \<Sigma>' and as \<Sigma>2' rule: denote_e_denote_e_list.induct)
  case (1 \<eta> \<Sigma> n)
  then show ?case by (auto intro: eval_e_eval_e_list.intros)
next
  case (2 \<eta> \<Sigma> x)
  then show ?case by (auto intro: eval_e_eval_e_list.intros)
next
  case (3 \<eta> \<Sigma> \<nu>)
  then show ?case by (auto simp: Let_def split: if_splits intro: eval_e_eval_e_list.intros)
next
  case (4 \<eta> \<Sigma> bop e1 e2)
  then obtain v1 \<Sigma>1 v2 where
    d1: "denote_e \<eta> \<Sigma> e1 = Some (v1, \<Sigma>1)" and
    d2: "denote_e \<eta> \<Sigma>1 e2 = Some (v2, \<Sigma>')" and
    op: "op_val v1 bop v2 = Some v"
    by (auto split: option.splits prod.splits)
  from 4(1)[OF d1] 4(2)[OF d1] d2 op show ?case
    by (auto intro: eval_e_eval_e_list.E_Op)
next
  case (5 \<eta> \<Sigma> es)
  then obtain as where ne: "es \<noteq> []" and ds: "denote_e_list \<eta> \<Sigma> es = Some (as, \<Sigma>')" and v: "v = VVec as"
    by (auto split: if_splits option.splits prod.splits)
  from 5(1)[OF ne ds] ne v show ?case
    by (auto intro: eval_e_eval_e_list.E_Vector)
next
  case (6 \<eta> \<Sigma> e)
  then obtain X \<Sigma>1 s where
    de: "denote_e \<eta> \<Sigma> e = Some (VScalar (SRV X), \<Sigma>1)" and
    s_eq: "s = fresh_inst \<Sigma>1" and
    v_eq: "v = VScalar (SRV (proj_inst s))" and
    sig_eq: "\<Sigma>' = \<Sigma>1(s \<mapsto> out_law \<Sigma>1 (SRV X))"
    by (auto simp: Let_def split: option.split_asm prod.split_asm val.split_asm scalar_val.split_asm)
  show ?case
    unfolding v_eq sig_eq by (rule eval_e_eval_e_list.E_Dist_Indep[OF 6(1)[OF de] s_eq])
next
  case (7 \<eta> \<Sigma>)
  then show ?case by (auto intro: eval_e_eval_e_list.E_List_Nil)
next
  case (8 \<eta> \<Sigma> e es)
  then obtain a \<Sigma>1 as' where
    d1: "denote_e \<eta> \<Sigma> e = Some (VScalar a, \<Sigma>1)" and
    d2: "denote_e_list \<eta> \<Sigma>1 es = Some (as', \<Sigma>2')" and
    as_eq: "as = a # as'"
    by (auto split: option.splits prod.splits val.splits)
  from 8(1)[OF d1] 8(2)[OF d1] d2 as_eq show ?case
    by (auto intro: eval_e_eval_e_list.E_List_Cons)
qed

lemma A1_adequacy_e:
  "eval_e \<eta> \<Sigma> e v \<Sigma>' \<longleftrightarrow> denote_e \<eta> \<Sigma> e = Some (v, \<Sigma>')"
  using A1_eval_e_mutual(1) A1_denote_e_mutual(1) by blast

lemma A1_adequacy_e_list:
  "eval_e_list \<eta> \<Sigma> es as \<Sigma>' \<longleftrightarrow> denote_e_list \<eta> \<Sigma> es = Some (as, \<Sigma>')"
  using A1_eval_e_mutual(2) A1_denote_e_mutual(2) by blast

lemma A1_adequacy_s:
  "eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>' \<longleftrightarrow> denote_s \<eta> \<Sigma> s = Some (\<eta>', \<Sigma>')"
proof
  assume "eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>'"
  then show "denote_s \<eta> \<Sigma> s = Some (\<eta>', \<Sigma>')"
    by (cases rule: eval_s.cases) (auto simp: A1_adequacy_e)
next
  assume d: "denote_s \<eta> \<Sigma> s = Some (\<eta>', \<Sigma>')"
  show "eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>'"
  proof (cases s)
    case (SAssign x e)
    from SAssign d obtain v where
      de: "denote_e \<eta> \<Sigma> e = Some (v, \<Sigma>')" and eta': "\<eta>' = \<eta>(x \<mapsto> v)"
      by (cases "denote_e \<eta> \<Sigma> e") auto
    from A1_adequacy_e[THEN iffD2, OF de] eta' SAssign
    show ?thesis by (auto intro: eval_s.S_Assign)
  next
    case (SUpdate x bop e)
    from SUpdate d obtain a b u where
      hx: "\<eta> x = Some a" and
      de: "denote_e \<eta> \<Sigma> e = Some (b, \<Sigma>')" and
      op: "op_val a bop b = Some u" and
      eta': "\<eta>' = \<eta>(x \<mapsto> u)"
      by (cases "\<eta> x"; cases "denote_e \<eta> \<Sigma> e") (auto split: option.split_asm)
    from hx A1_adequacy_e[THEN iffD2, OF de] op eta' SUpdate
    show ?thesis by (auto intro: eval_s.S_Update)
  next
    case (SExpr e)
    from SExpr d obtain v where
      de: "denote_e \<eta> \<Sigma> e = Some (v, \<Sigma>')" and eta': "\<eta>' = \<eta>"
      by (cases "denote_e \<eta> \<Sigma> e") auto
    from A1_adequacy_e[THEN iffD2, OF de] eta' SExpr
    show ?thesis by (auto intro: eval_s.S_Expr)
  qed
qed

lemma A1_adequacy_p:
  "eval_p \<eta> \<Sigma> p \<rho> \<longleftrightarrow> denote_p \<eta> \<Sigma> p = Some \<rho>"
proof
  show "eval_p \<eta> \<Sigma> p \<rho> \<Longrightarrow> denote_p \<eta> \<Sigma> p = Some \<rho>"
    by (induction rule: eval_p.induct) (auto simp: A1_adequacy_e A1_adequacy_s)
next
  show "denote_p \<eta> \<Sigma> p = Some \<rho> \<Longrightarrow> eval_p \<eta> \<Sigma> p \<rho>"
  proof (induction p arbitrary: \<eta> \<Sigma>)
    case (PReturn e)
    then obtain a \<Sigma>1 where
      de: "denote_e \<eta> \<Sigma> e = Some (VScalar a, \<Sigma>1)" and rho: "\<rho> = out_law \<Sigma>1 a"
      by (cases "denote_e \<eta> \<Sigma> e") (auto split: val.splits)
    from A1_adequacy_e[THEN iffD2, OF de] rho show ?case
      by (auto intro: eval_p.P_Return)
  next
    case (PSeq s p)
    from PSeq.prems obtain \<eta>1 \<Sigma>1 where
      ds: "denote_s \<eta> \<Sigma> s = Some (\<eta>1, \<Sigma>1)" and dp: "denote_p \<eta>1 \<Sigma>1 p = Some \<rho>"
      by (cases "denote_s \<eta> \<Sigma> s") auto
    from A1_adequacy_s[THEN iffD2, OF ds] PSeq.IH[OF dp] show ?case
      by (auto intro: eval_p.P_Seq)
  qed
qed

lemma denote_e_names_agree:
  assumes "\<forall>y \<in> expr_names e. \<eta> y = \<eta>' y"
  shows "denote_e \<eta> \<Sigma> e = denote_e \<eta>' \<Sigma> e"
proof (cases "denote_e \<eta> \<Sigma> e"; cases "denote_e \<eta>' \<Sigma> e")
  fix a b assume "denote_e \<eta> \<Sigma> e = Some a" "denote_e \<eta>' \<Sigma> e = Some b"
  with A1_adequacy_e E2_eval_e_names[OF assms] eval_e_det
  show ?thesis by (metis prod.collapse)
next
  fix a assume "denote_e \<eta> \<Sigma> e = Some a" "denote_e \<eta>' \<Sigma> e = None"
  with A1_adequacy_e E2_eval_e_names[OF assms] show ?thesis by (metis prod.collapse)
next
  fix b assume "denote_e \<eta> \<Sigma> e = None" "denote_e \<eta>' \<Sigma> e = Some b"
  with A1_adequacy_e E2_eval_e_names[OF assms] show ?thesis by (metis prod.collapse)
qed simp

lemma denote_e_list_names_agree:
  assumes "\<forall>e \<in> set es. \<forall>y \<in> expr_names e. \<eta> y = \<eta>' y"
  shows "denote_e_list \<eta> \<Sigma> es = denote_e_list \<eta>' \<Sigma> es"
  using assms
proof (induction es arbitrary: \<Sigma>)
  case Nil thus ?case by simp
next
  case (Cons e es)
  from Cons.prems have h1: "\<forall>y \<in> expr_names e. \<eta> y = \<eta>' y"
    and h2: "\<forall>e' \<in> set es. \<forall>y \<in> expr_names e'. \<eta> y = \<eta>' y" by simp_all
  show ?case
    by (cases "denote_e \<eta>' \<Sigma> e")
       (auto simp: denote_e_names_agree[OF h1] Cons.IH[OF h2] split: val.splits)
qed

lemma finite_expr_names[simp]: "finite (expr_names e)"
  by (induction e) simp_all

end
