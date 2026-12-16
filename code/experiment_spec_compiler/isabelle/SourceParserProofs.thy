theory SourceParserProofs
  imports SourceLexerProofs
begin

section \<open>Roadmap\<close>

text \<open>
  Parser inversion and full surface syntax round-trip for \<open>SourceSyntax\<close>:
  \<^item> Simplification rules for \<open>parse_fuel\<close> wrappers (\<open>parse_sum_fuel\<close>,
    \<open>parse_product_fuel\<close>, \<open>parse_atom_fuel\<close>, \<open>parse_vec_tail_fuel\<close>)
  \<^item> Operator-count bounds (\<open>sum_ops_len\<close>, \<open>prod_ops_len\<close>) and level-lifting helpers
    (\<open>lift_atom_to_prod\<close>, \<open>lift_prod_to_sum\<close>)
  \<^item> Expression parser inversion (\<open>parse_expr_toks_roundtrip\<close>, \<open>parse_expr_roundtrip\<close>)
  \<^item> Statement and program parser inversion (\<open>parse_stmt_roundtrip\<close>, \<open>parse_stmts_roundtrip\<close>)
    culminating in \<open>parse_print_src_roundtrip\<close>
\<close>

section \<open>Parser Simplification Rules\<close>

lemma parse_fuel_0[simp]: "parse_fuel 0 m ts = None"
  by (subst parse_fuel.simps) simp

lemma parse_fuel_simps_wrapped[simp]:
  "parse_sum_fuel 0 ts = None"
  "parse_sum_tail_fuel 0 acc ts = None"
  "parse_product_fuel 0 ts = None"
  "parse_prod_tail_fuel 0 acc ts = None"
  "parse_atom_fuel 0 ts = None"
  "parse_vec_tail_fuel 0 ts = None"
  by (simp_all add: parse_sum_fuel_def parse_sum_tail_fuel_def parse_product_fuel_def
                    parse_prod_tail_fuel_def parse_atom_fuel_def parse_vec_tail_fuel_def)

lemma parse_fuel_Suc_unfold:
  "parse_fuel (Suc n) m ts =
     (case m of
        ParseSum \<Rightarrow>
          (case parse_fuel n ParseProd ts of
             Some (ParsedExpr e1 ts1) \<Rightarrow> parse_fuel n (ParseSumRest e1) ts1
           | _ \<Rightarrow> None)
      | ParseSumRest acc \<Rightarrow>
          (case ts of
             TPlus # ts' \<Rightarrow>
               (case parse_fuel n ParseProd ts' of
                  Some (ParsedExpr e2 ts1) \<Rightarrow> parse_fuel n (ParseSumRest (AEOp Add acc e2)) ts1
                | _ \<Rightarrow> None)
           | TMinus # ts' \<Rightarrow>
               (case parse_fuel n ParseProd ts' of
                  Some (ParsedExpr e2 ts1) \<Rightarrow> parse_fuel n (ParseSumRest (AEOp Sub acc e2)) ts1
                | _ \<Rightarrow> None)
           | _ \<Rightarrow> Some (ParsedExpr acc ts))
      | ParseProd \<Rightarrow>
          (case parse_fuel n ParseAtom ts of
             Some (ParsedExpr e1 ts1) \<Rightarrow> parse_fuel n (ParseProdRest e1) ts1
           | _ \<Rightarrow> None)
      | ParseProdRest acc \<Rightarrow>
          (case ts of
             TMul # ts' \<Rightarrow>
               (case parse_fuel n ParseAtom ts' of
                  Some (ParsedExpr e2 ts1) \<Rightarrow> parse_fuel n (ParseProdRest (AEOp Mul acc e2)) ts1
                | _ \<Rightarrow> None)
           | TDiv # ts' \<Rightarrow>
               (case parse_fuel n ParseAtom ts' of
                  Some (ParsedExpr e2 ts1) \<Rightarrow> parse_fuel n (ParseProdRest (AEOp Div acc e2)) ts1
                | _ \<Rightarrow> None)
           | _ \<Rightarrow> Some (ParsedExpr acc ts))
      | ParseAtom \<Rightarrow>
          (case ts of
             TNumber s # ts' \<Rightarrow>
               map_option (\<lambda>r. ParsedExpr (AEReal r) ts') (parse_num_lit s)
           | TMinus # ts' \<Rightarrow>
               (case ts' of
                  TNumber s # ts'' \<Rightarrow>
                    map_option (\<lambda>r. ParsedExpr (AEReal (- r)) ts'') (parse_num_lit s)
                | _ \<Rightarrow> None)
           | TRange a b # ts' \<Rightarrow>
               (if a < b then Some (ParsedExpr (AEDist (print_int a @ ''..'' @ print_int b)) ts') else None)
           | TLAngle # ts' \<Rightarrow>
               (case parse_fuel n ParseSum ts' of
                  Some (ParsedExpr e (TRAngle # ts'')) \<Rightarrow> Some (ParsedExpr (AEDistIndep e) ts'')
                | _ \<Rightarrow> None)
           | TLBrack # ts' \<Rightarrow>
               (case parse_fuel n ParseSum ts' of
                  Some (ParsedExpr e0 ts1) \<Rightarrow>
                    (case parse_fuel n ParseVecTail ts1 of
                       Some (ParsedExprs es ts2) \<Rightarrow> Some (ParsedExpr (AEVec (e0 # es)) ts2)
                     | _ \<Rightarrow> None)
                | _ \<Rightarrow> None)
           | TIdent x # ts' \<Rightarrow> Some (ParsedExpr (AEVar x) ts')
           | TLParen # ts' \<Rightarrow>
               (case parse_fuel n ParseSum ts' of
                  Some (ParsedExpr e (TRParen # ts'')) \<Rightarrow> Some (ParsedExpr e ts'')
                | _ \<Rightarrow> None)
           | _ \<Rightarrow> None)
      | ParseVecTail \<Rightarrow>
          (case ts of
             TComma # ts' \<Rightarrow>
               (case parse_fuel n ParseSum ts' of
                  Some (ParsedExpr e ts1) \<Rightarrow>
                    (case parse_fuel n ParseVecTail ts1 of
                       Some (ParsedExprs es ts2) \<Rightarrow> Some (ParsedExprs (e # es) ts2)
                     | _ \<Rightarrow> None)
                | _ \<Rightarrow> None)
           | TRBrack # ts' \<Rightarrow> Some (ParsedExprs [] ts')
           | _ \<Rightarrow> None))"
  by (subst parse_fuel.simps) (simp add: Let_def)

lemma parse_sum_fuel_Suc[simp]:
  "parse_sum_fuel (Suc n) ts =
     (case parse_product_fuel n ts of
        None \<Rightarrow> None
      | Some (e1, ts1) \<Rightarrow> parse_sum_tail_fuel n e1 ts1)"
  by (auto simp: parse_sum_fuel_def parse_product_fuel_def parse_sum_tail_fuel_def
                 parse_fuel_Suc_unfold[where m=ParseSum]
           split: option.split expr_parse_result.split)

lemma parse_sum_tail_TPlus[simp]:
  "parse_sum_tail_fuel (Suc n) acc (TPlus # ts') =
     (case parse_product_fuel n ts' of
        None \<Rightarrow> None
      | Some (e2, ts1) \<Rightarrow> parse_sum_tail_fuel n (AEOp Add acc e2) ts1)"
  by (auto simp: parse_sum_tail_fuel_def parse_product_fuel_def
                 parse_fuel_Suc_unfold[where m="ParseSumRest acc"]
           split: option.split expr_parse_result.split)

lemma parse_sum_tail_TMinus[simp]:
  "parse_sum_tail_fuel (Suc n) acc (TMinus # ts') =
     (case parse_product_fuel n ts' of
        None \<Rightarrow> None
      | Some (e2, ts1) \<Rightarrow> parse_sum_tail_fuel n (AEOp Sub acc e2) ts1)"
  by (auto simp: parse_sum_tail_fuel_def parse_product_fuel_def
                 parse_fuel_Suc_unfold[where m="ParseSumRest acc"]
           split: option.split expr_parse_result.split)

lemma parse_sum_tail_other[simp]:
  "ts = [] \<or> (hd ts \<noteq> TPlus \<and> hd ts \<noteq> TMinus) \<Longrightarrow>
   parse_sum_tail_fuel (Suc n) acc ts = Some (acc, ts)"
  by (cases ts; cases "hd ts";
      simp add: parse_sum_tail_fuel_def parse_fuel_Suc_unfold[where m="ParseSumRest acc"])

lemma parse_product_fuel_Suc[simp]:
  "parse_product_fuel (Suc n) ts =
     (case parse_atom_fuel n ts of
        None \<Rightarrow> None
      | Some (e1, ts1) \<Rightarrow> parse_prod_tail_fuel n e1 ts1)"
  by (auto simp: parse_product_fuel_def parse_atom_fuel_def parse_prod_tail_fuel_def
                 parse_fuel_Suc_unfold[where m=ParseProd]
           split: option.split expr_parse_result.split)

lemma parse_prod_tail_TMul[simp]:
  "parse_prod_tail_fuel (Suc n) acc (TMul # ts') =
     (case parse_atom_fuel n ts' of
        None \<Rightarrow> None
      | Some (e2, ts1) \<Rightarrow> parse_prod_tail_fuel n (AEOp Mul acc e2) ts1)"
  by (auto simp: parse_prod_tail_fuel_def parse_atom_fuel_def
                 parse_fuel_Suc_unfold[where m="ParseProdRest acc"]
           split: option.split expr_parse_result.split)

lemma parse_prod_tail_TDiv[simp]:
  "parse_prod_tail_fuel (Suc n) acc (TDiv # ts') =
     (case parse_atom_fuel n ts' of
        None \<Rightarrow> None
      | Some (e2, ts1) \<Rightarrow> parse_prod_tail_fuel n (AEOp Div acc e2) ts1)"
  by (auto simp: parse_prod_tail_fuel_def parse_atom_fuel_def
                 parse_fuel_Suc_unfold[where m="ParseProdRest acc"]
           split: option.split expr_parse_result.split)

lemma parse_prod_tail_other[simp]:
  "ts = [] \<or> (hd ts \<noteq> TMul \<and> hd ts \<noteq> TDiv) \<Longrightarrow>
   parse_prod_tail_fuel (Suc n) acc ts = Some (acc, ts)"
  by (cases ts; cases "hd ts";
      simp add: parse_prod_tail_fuel_def parse_fuel_Suc_unfold[where m="ParseProdRest acc"])

lemma parse_atom_TNumber[simp]:
  "parse_atom_fuel (Suc n) (TNumber s # ts') =
     map_option (\<lambda>r. (AEReal r, ts')) (parse_num_lit s)"
  by (auto simp: parse_atom_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom]
           split: option.split)

lemma parse_atom_TMinus_TNumber[simp]:
  "parse_atom_fuel (Suc n) (TMinus # TNumber s # ts'') =
     map_option (\<lambda>r. (AEReal (- r), ts'')) (parse_num_lit s)"
  by (auto simp: parse_atom_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom]
           split: option.split)

lemma parse_atom_TRange[simp]:
  "parse_atom_fuel (Suc n) (TRange a b # ts') =
     (if a < b then Some (AEDist (print_int a @ ''..'' @ print_int b), ts') else None)"
  by (simp add: parse_atom_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom])

lemma parse_atom_TLAngle[simp]:
  "parse_atom_fuel (Suc n) (TLAngle # ts'') =
     (case parse_sum_fuel n ts'' of
        Some (e, TRAngle # ts''') \<Rightarrow> Some (AEDistIndep e, ts''')
      | _ \<Rightarrow> None)"
proof (cases "parse_fuel n ParseSum ts''")
  case None
  then show ?thesis
    by (simp add: parse_atom_fuel_def parse_sum_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom])
next
  case (Some pr)
  show ?thesis
  proof (cases pr)
    case (ParsedExpr e rest)
    show ?thesis
    proof (cases rest)
      case Nil
      then show ?thesis using Some ParsedExpr
        by (simp add: parse_atom_fuel_def parse_sum_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom])
    next
      case (Cons t ts3)
      then show ?thesis using Some ParsedExpr
        by (cases t; simp add: parse_atom_fuel_def parse_sum_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom])
    qed
  next
    case (ParsedExprs es rest)
    then show ?thesis using Some
      by (simp add: parse_atom_fuel_def parse_sum_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom])
  qed
qed

lemma parse_atom_TLBrack[simp]:
  "parse_atom_fuel (Suc n) (TLBrack # ts') =
     (case parse_sum_fuel n ts' of
        Some (e0, ts1) \<Rightarrow>
          (case parse_vec_tail_fuel n ts1 of
             Some (es, ts2) \<Rightarrow> Some (AEVec (e0 # es), ts2)
           | None \<Rightarrow> None)
      | None \<Rightarrow> None)"
  by (auto simp: parse_atom_fuel_def parse_sum_fuel_def parse_vec_tail_fuel_def
                 parse_fuel_Suc_unfold[where m=ParseAtom]
           split: option.split expr_parse_result.split)

lemma parse_atom_TIdent[simp]:
  "parse_atom_fuel (Suc n) (TIdent x # ts') = Some (AEVar x, ts')"
  by (simp add: parse_atom_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom])

lemma parse_atom_TLParen[simp]:
  "parse_atom_fuel (Suc n) (TLParen # ts') =
     (case parse_sum_fuel n ts' of
        Some (e, TRParen # ts'') \<Rightarrow> Some (e, ts'')
      | _ \<Rightarrow> None)"
proof (cases "parse_fuel n ParseSum ts'")
  case None
  then show ?thesis
    by (simp add: parse_atom_fuel_def parse_sum_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom])
next
  case (Some pr)
  show ?thesis
  proof (cases pr)
    case (ParsedExpr e rest)
    show ?thesis
    proof (cases rest)
      case Nil
      then show ?thesis using Some ParsedExpr
        by (simp add: parse_atom_fuel_def parse_sum_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom])
    next
      case (Cons t ts2)
      then show ?thesis using Some ParsedExpr
        by (cases t; simp add: parse_atom_fuel_def parse_sum_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom])
    qed
  next
    case (ParsedExprs es rest)
    then show ?thesis using Some
      by (simp add: parse_atom_fuel_def parse_sum_fuel_def parse_fuel_Suc_unfold[where m=ParseAtom])
  qed
qed

lemma parse_vec_tail_TComma[simp]:
  "parse_vec_tail_fuel (Suc n) (TComma # ts') =
     (case parse_sum_fuel n ts' of
        Some (e, ts1) \<Rightarrow>
          (case parse_vec_tail_fuel n ts1 of
             Some (es, ts2) \<Rightarrow> Some (e # es, ts2)
           | None \<Rightarrow> None)
      | None \<Rightarrow> None)"
  by (auto simp: parse_vec_tail_fuel_def parse_sum_fuel_def
                 parse_fuel_Suc_unfold[where m=ParseVecTail]
           split: option.split expr_parse_result.split)

lemma parse_vec_tail_TRBrack[simp]:
  "parse_vec_tail_fuel (Suc n) (TRBrack # ts') = Some ([], ts')"
  by (simp add: parse_vec_tail_fuel_def parse_fuel_Suc_unfold[where m=ParseVecTail])

section \<open>Expression Parser Inversion\<close>

fun sum_ops :: "ast_expr \<Rightarrow> nat" where
  "sum_ops (AEOp Add e1 _) = Suc (sum_ops e1)"
| "sum_ops (AEOp Sub e1 _) = Suc (sum_ops e1)"
| "sum_ops _ = 0"

fun prod_ops :: "ast_expr \<Rightarrow> nat" where
  "prod_ops (AEOp Mul e1 _) = Suc (prod_ops e1)"
| "prod_ops (AEOp Div e1 _) = Suc (prod_ops e1)"
| "prod_ops _ = 0"

lemma toks_of_expr_nonempty:
  assumes "wf_ast_expr e"
  shows "toks_of_expr p e \<noteq> []"
  using assms
proof (induction e arbitrary: p)
  case (AEDist k)
  then obtain a b where "lex_range k = RangeOk (TRange a b) []"
    unfolding wf_ast_expr.simps is_valid_range_str_def
    by (auto split: range_lex_res.split_asm src_tok.split_asm list.split_asm if_split_asm)
  then show ?case by simp
next
  case (AEOp bop e1 e2)
  from AEOp.prems have "wf_ast_expr e1" by simp
  from AEOp.IH(1)[OF this] show ?case by (cases bop; auto simp: Let_def)
qed auto

lemma sum_ops_len:
  assumes "wf_ast_expr e"
  shows "2 * sum_ops e + 1 \<le> length (toks_of_expr 0 e)"
  using assms
proof (induction e)
  case (AEDist k)
  from toks_of_expr_nonempty[OF AEDist.prems, of 0]
  show ?case by (cases "toks_of_expr 0 (AEDist k)") auto
next
  case (AEOp bop e1 e2)
  from toks_of_expr_nonempty[of e2 1] AEOp.prems have "length (toks_of_expr 1 e2) \<ge> 1"
    by (cases "toks_of_expr 1 e2") auto
  with AEOp show ?case by (cases bop) auto
qed (auto simp: Suc_le_eq)

lemma prod_ops_len:
  assumes "wf_ast_expr e"
  shows "2 * prod_ops e + 1 \<le> length (toks_of_expr 1 e)"
  using assms
proof (induction e)
  case (AEDist k)
  from toks_of_expr_nonempty[OF AEDist.prems, of 1]
  show ?case by (cases "toks_of_expr 1 (AEDist k)") auto
next
  case (AEOp bop e1 e2)
  from toks_of_expr_nonempty[of e2 2] AEOp.prems have "length (toks_of_expr 2 e2) \<ge> 1"
    by (cases "toks_of_expr 2 e2") auto
  with AEOp show ?case by (cases bop) auto
qed (auto simp: Suc_le_eq)

lemma lift_atom_to_prod:
  assumes atom_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 2 e) + 1 \<longrightarrow>
                      parse_atom_fuel n (toks_of_expr 2 e @ rest) = Some (e, rest)"
    and toks_eq: "toks_of_expr 1 e = toks_of_expr 2 e"
    and po_zero: "prod_ops e = 0"
  shows "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 1 e) + 2 \<longrightarrow>
           parse_product_fuel n (toks_of_expr 1 e @ rest) =
             parse_prod_tail_fuel (n - prod_ops e - 1) e rest"
proof (intro allI impI)
  fix n :: nat and rest :: "src_tok list"
  assume fuel_n: "n \<ge> 4 * length (toks_of_expr 1 e) + 2"
  then obtain n' where n_suc: "n = Suc n'" by (cases n) auto
  have fuel_atom: "n' \<ge> 4 * length (toks_of_expr 2 e) + 1" using fuel_n n_suc toks_eq by simp
  from atom_ok[rule_format, OF fuel_atom, of rest] n_suc toks_eq po_zero
  show "parse_product_fuel n (toks_of_expr 1 e @ rest) =
          parse_prod_tail_fuel (n - prod_ops e - 1) e rest"
    by simp
qed

lemma lift_prod_to_sum:
  assumes wf_e: "wf_ast_expr e"
    and prod_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 1 e) + 2 \<longrightarrow>
                    parse_product_fuel n (toks_of_expr 1 e @ rest) =
                      parse_prod_tail_fuel (n - prod_ops e - 1) e rest"
    and toks_eq: "toks_of_expr 0 e = toks_of_expr 1 e"
    and so_zero: "sum_ops e = 0"
  shows "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 e) + 3 \<longrightarrow>
           (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
           parse_sum_fuel n (toks_of_expr 0 e @ rest) =
             parse_sum_tail_fuel (n - sum_ops e - 1) e rest"
proof (intro allI impI)
  fix n :: nat and rest :: "src_tok list"
  assume fuel_n: "n \<ge> 4 * length (toks_of_expr 0 e) + 3"
    and no_mul_div: "rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)"
  then obtain n' where n_suc: "n = Suc n'" by (cases n) auto
  have fuel_prod: "n' \<ge> 4 * length (toks_of_expr 1 e) + 2" using fuel_n n_suc toks_eq by simp
  from prod_ops_len[OF wf_e] fuel_prod have "n' - prod_ops e - 1 \<ge> 1" by arith
  then obtain m where m_suc: "n' - prod_ops e - 1 = Suc m" by (cases "n' - prod_ops e - 1") auto
  from prod_ok[rule_format, OF fuel_prod, of rest] m_suc no_mul_div n_suc toks_eq so_zero
  show "parse_sum_fuel n (toks_of_expr 0 e @ rest) =
          parse_sum_tail_fuel (n - sum_ops e - 1) e rest"
    by (cases rest) simp_all
qed

lemma parse_vec_tail_roundtrip_conj:
  assumes "list_all wf_ast_expr es"
    and ih: "list_all (\<lambda>e. \<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 e) + 3 \<longrightarrow>
                (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
                parse_sum_fuel n (toks_of_expr 0 e @ rest) =
                  parse_sum_tail_fuel (n - sum_ops e - 1) e rest) es"
    and fuel: "n \<ge> 4 * length (join_sep [TComma] (map (toks_of_expr 0) es) @ [TRBrack]) + 4"
  shows "(es = [] \<longrightarrow> parse_vec_tail_fuel n (TRBrack # rest) = Some ([], rest)) \<and>
         (es \<noteq> [] \<longrightarrow>
            parse_vec_tail_fuel n (TComma # join_sep [TComma] (map (toks_of_expr 0) es) @ [TRBrack] @ rest) =
            Some (es, rest))"
  using assms
proof (induction es arbitrary: n)
  case Nil
  from Nil.prems(3) obtain n' where "n = Suc n'" by (cases n) auto
  then show ?case by simp
next
  case (Cons e es')
  from Cons.prems(1) have we: "wf_ast_expr e" and wes: "list_all wf_ast_expr es'" by simp_all
  from Cons.prems(2) have ihe: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 e) + 3 \<longrightarrow>
              (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
              parse_sum_fuel n (toks_of_expr 0 e @ rest) =
                parse_sum_tail_fuel (n - sum_ops e - 1) e rest"
    and ihes: "list_all (\<lambda>e. \<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 e) + 3 \<longrightarrow>
              (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
              parse_sum_fuel n (toks_of_expr 0 e @ rest) =
                parse_sum_tail_fuel (n - sum_ops e - 1) e rest) es'" by simp_all
  from toks_of_expr_nonempty[OF we, of 0] have le_pos: "length (toks_of_expr 0 e) \<ge> 1"
    by (cases "toks_of_expr 0 e") auto
  from Cons.prems(3) obtain n' where n_suc: "n = Suc n'" by (cases n) auto
  let ?tail = "if es' = [] then [TRBrack] @ rest else TComma # join_sep [TComma] (map (toks_of_expr 0) es') @ [TRBrack] @ rest"
  have hd_tail: "hd ?tail = TRBrack \<or> hd ?tail = TComma" "?tail \<noteq> []" by auto
  have fuel_e: "n' \<ge> 4 * length (toks_of_expr 0 e) + 3"
    using Cons.prems(3) n_suc by (cases es') auto
  from sum_ops_len[OF we] fuel_e
  have rem_pos: "n' - sum_ops e - 1 \<ge> 1" by arith
  then obtain m where m_suc: "n' - sum_ops e - 1 = Suc m" by (cases "n' - sum_ops e - 1") auto
  from ihe[rule_format, OF fuel_e] hd_tail m_suc
  have ps_e: "parse_sum_fuel n' (toks_of_expr 0 e @ ?tail) = Some (e, ?tail)" by auto
  have fuel_es': "n' \<ge> 4 * length (join_sep [TComma] (map (toks_of_expr 0) es') @ [TRBrack]) + 4"
    using Cons.prems(3) n_suc le_pos by (cases es') auto
  from Cons.IH[OF wes ihes fuel_es']
  have vt_es': "parse_vec_tail_fuel n' ?tail = Some (es', rest)"
    by (cases "es' = []") simp_all
  show ?case using n_suc ps_e vt_es' by (cases es') simp_all
qed

lemma parse_vec_tail_roundtrip:
  assumes "list_all wf_ast_expr es"
    and "list_all (\<lambda>e. \<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 e) + 3 \<longrightarrow>
                (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
                parse_sum_fuel n (toks_of_expr 0 e @ rest) =
                  parse_sum_tail_fuel (n - sum_ops e - 1) e rest) es"
    and "n \<ge> 4 * length (join_sep [TComma] (map (toks_of_expr 0) es) @ [TRBrack]) + 4"
  shows "es = [] \<Longrightarrow> parse_vec_tail_fuel n (TRBrack # rest) = Some ([], rest)"
    and "es \<noteq> [] \<Longrightarrow>
           parse_vec_tail_fuel n (TComma # join_sep [TComma] (map (toks_of_expr 0) es) @ [TRBrack] @ rest) =
           Some (es, rest)"
  using parse_vec_tail_roundtrip_conj[OF assms] by auto

lemma parse_expr_toks_roundtrip_conj:
  assumes "wf_ast_expr e"
  shows
    "(\<forall>n rest. n \<ge> 4 * length (toks_of_expr 2 e) + 1 \<longrightarrow>
        parse_atom_fuel n (toks_of_expr 2 e @ rest) = Some (e, rest)) \<and>
     (\<forall>n rest. n \<ge> 4 * length (toks_of_expr 1 e) + 2 \<longrightarrow>
        parse_product_fuel n (toks_of_expr 1 e @ rest) =
          parse_prod_tail_fuel (n - prod_ops e - 1) e rest) \<and>
     (\<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 e) + 3 \<longrightarrow>
        (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
        parse_sum_fuel n (toks_of_expr 0 e @ rest) =
          parse_sum_tail_fuel (n - sum_ops e - 1) e rest)"
  using assms
proof (induction e)
  case (AEReal r)
  from AEReal have dec: "is_decimal_rat r" by simp
  have atom_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 2 (AEReal r)) + 1 \<longrightarrow>
                   parse_atom_fuel n (toks_of_expr 2 (AEReal r) @ rest) = Some (AEReal r, rest)"
  proof (intro allI impI)
    fix n :: nat and rest :: "src_tok list"
    assume "n \<ge> 4 * length (toks_of_expr 2 (AEReal r)) + 1"
    then obtain n' where n_suc: "n = Suc n'" by (cases n) auto
    show "parse_atom_fuel n (toks_of_expr 2 (AEReal r) @ rest) = Some (AEReal r, rest)"
    proof (cases "r < 0")
      case True
      from print_src_decimal_props(2)[OF dec True]
      have "parse_num_lit (print_src_decimal (- r)) = Some (- r)" by simp
      with True n_suc show ?thesis by simp
    next
      case False
      then have ge0: "r \<ge> 0" by simp
      from print_src_decimal_props(1)[OF dec ge0]
      have "parse_num_lit (print_src_decimal r) = Some r" by simp
      with False n_suc show ?thesis by simp
    qed
  qed
  from lift_atom_to_prod[OF atom_ok] lift_prod_to_sum[OF AEReal.prems] atom_ok
  show ?case by simp
next
  case (AEVar x)
  have atom_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 2 (AEVar x)) + 1 \<longrightarrow>
                   parse_atom_fuel n (toks_of_expr 2 (AEVar x) @ rest) = Some (AEVar x, rest)"
  proof (intro allI impI)
    fix n :: nat and rest :: "src_tok list"
    assume "n \<ge> 4 * length (toks_of_expr 2 (AEVar x)) + 1"
    then obtain n' where "n = Suc n'" by (cases n) auto
    then show "parse_atom_fuel n (toks_of_expr 2 (AEVar x) @ rest) = Some (AEVar x, rest)" by simp
  qed
  from lift_atom_to_prod[OF atom_ok] lift_prod_to_sum[OF AEVar.prems] atom_ok
  show ?case by simp
next
  case (AEDist k)
  from AEDist[unfolded wf_ast_expr.simps is_valid_range_str_def]
  obtain a b where ab_raw: "lex_range k = RangeOk (TRange a b) []" "k = print_int a @ ''..'' @ print_int b"
    by (auto split: range_lex_res.split_asm src_tok.split_asm list.split_asm if_split_asm)
  from lex_range_lt[OF ab_raw(1)] ab_raw
  have ab: "lex_range k = RangeOk (TRange a b) []" "k = print_int a @ ''..'' @ print_int b" "a < b"
    by simp_all
  have atom_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 2 (AEDist k)) + 1 \<longrightarrow>
                   parse_atom_fuel n (toks_of_expr 2 (AEDist k) @ rest) = Some (AEDist k, rest)"
  proof (intro allI impI)
    fix n :: nat and rest :: "src_tok list"
    assume "n \<ge> 4 * length (toks_of_expr 2 (AEDist k)) + 1"
    then obtain n' where n_suc: "n = Suc n'" by (cases n) auto
    show "parse_atom_fuel n (toks_of_expr 2 (AEDist k) @ rest) = Some (AEDist k, rest)"
      using ab n_suc by simp
  qed
  from lift_atom_to_prod[OF atom_ok] lift_prod_to_sum[OF AEDist.prems] atom_ok
  show ?case by simp
next
  case (AEDistIndep e)
  from AEDistIndep.prems have we: "wf_ast_expr e" by simp
  from AEDistIndep.IH[OF we] have ih_sum:
    "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 e) + 3 \<longrightarrow>
       (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
       parse_sum_fuel n (toks_of_expr 0 e @ rest) =
         parse_sum_tail_fuel (n - sum_ops e - 1) e rest" by blast
  have atom_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 2 (AEDistIndep e)) + 1 \<longrightarrow>
                   parse_atom_fuel n (toks_of_expr 2 (AEDistIndep e) @ rest) = Some (AEDistIndep e, rest)"
  proof (intro allI impI)
    fix n :: nat and rest :: "src_tok list"
    assume fuel_n: "n \<ge> 4 * length (toks_of_expr 2 (AEDistIndep e)) + 1"
    then obtain n' where n_suc: "n = Suc n'" by (cases n) auto
    have fuel_inner: "n' \<ge> 4 * length (toks_of_expr 0 e) + 3" using fuel_n n_suc by simp
    from sum_ops_len[OF we] fuel_n n_suc have "n' - sum_ops e - 1 \<ge> 1" by simp
    then obtain m where m_suc: "n' - sum_ops e - 1 = Suc m" by (cases "n' - sum_ops e - 1") auto
    from ih_sum[rule_format, OF fuel_inner, of "TRAngle # rest"] m_suc n_suc
    show "parse_atom_fuel n (toks_of_expr 2 (AEDistIndep e) @ rest) = Some (AEDistIndep e, rest)"
      by simp
  qed
  from lift_atom_to_prod[OF atom_ok] lift_prod_to_sum[OF AEDistIndep.prems] atom_ok
  show ?case by simp
next
  case (AEVec es)
  from AEVec.prems have es_ne: "es \<noteq> []" and wes: "list_all wf_ast_expr es" by simp_all
  from wes obtain e0 es' where es_parts: "es = e0 # es'" by (cases es) (use es_ne in auto)
  from wes es_parts have we0: "wf_ast_expr e0" and wes': "list_all wf_ast_expr es'" by simp_all
  have ih_sum_all: "list_all (\<lambda>e. \<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 e) + 3 \<longrightarrow>
                      (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
                      parse_sum_fuel n (toks_of_expr 0 e @ rest) =
                        parse_sum_tail_fuel (n - sum_ops e - 1) e rest) es'"
    using AEVec.IH wes' es_parts by (auto simp: list_all_iff)
  from AEVec.IH[of e0] we0 es_parts have ih_sum_e0:
    "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 e0) + 3 \<longrightarrow>
       (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
       parse_sum_fuel n (toks_of_expr 0 e0 @ rest) =
         parse_sum_tail_fuel (n - sum_ops e0 - 1) e0 rest" by auto
  have atom_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 2 (AEVec es)) + 1 \<longrightarrow>
                   parse_atom_fuel n (toks_of_expr 2 (AEVec es) @ rest) = Some (AEVec es, rest)"
  proof (intro allI impI)
    fix n :: nat and rest :: "src_tok list"
    assume fuel_n: "n \<ge> 4 * length (toks_of_expr 2 (AEVec es)) + 1"
    then obtain n' where n_suc: "n = Suc n'" by (cases n) auto
    let ?tail = "if es' = [] then [TRBrack] @ rest else TComma # join_sep [TComma] (map (toks_of_expr 0) es') @ [TRBrack] @ rest"
    have hd_t: "?tail \<noteq> []" "hd ?tail = TRBrack \<or> hd ?tail = TComma" by auto
    have fuel_e0: "n' \<ge> 4 * length (toks_of_expr 0 e0) + 3"
      using fuel_n n_suc es_parts by (cases es') auto
    from sum_ops_len[OF we0] fuel_e0 have "n' - sum_ops e0 - 1 \<ge> 1" by arith
    then obtain m where m_suc: "n' - sum_ops e0 - 1 = Suc m" by (cases "n' - sum_ops e0 - 1") auto
    from ih_sum_e0[rule_format, OF fuel_e0] hd_t m_suc
    have ps0: "parse_sum_fuel n' (toks_of_expr 0 e0 @ ?tail) = Some (e0, ?tail)" by auto
    from toks_of_expr_nonempty[OF we0, of 0] have l0: "length (toks_of_expr 0 e0) \<ge> 1"
      by (cases "toks_of_expr 0 e0") auto
    have fuel_tail: "n' \<ge> 4 * length (join_sep [TComma] (map (toks_of_expr 0) es') @ [TRBrack]) + 4"
      using fuel_n n_suc es_parts l0 by (cases es') auto
    have vt: "parse_vec_tail_fuel n' ?tail = Some (es', rest)"
      using parse_vec_tail_roundtrip[OF wes' ih_sum_all fuel_tail] by (cases "es' = []") simp_all
    show "parse_atom_fuel n (toks_of_expr 2 (AEVec es) @ rest) = Some (AEVec es, rest)"
      using n_suc es_parts ps0 vt by (cases es') simp_all
  qed
  from lift_atom_to_prod[OF atom_ok] lift_prod_to_sum[OF AEVec.prems] atom_ok
  show ?case by simp
next
  case (AEOp bop e1 e2)
  from AEOp.prems have w1: "wf_ast_expr e1" and w2: "wf_ast_expr e2" by simp_all
  from AEOp.IH(1)[OF w1] have ih1_prod:
    "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 1 e1) + 2 \<longrightarrow> parse_product_fuel n (toks_of_expr 1 e1 @ rest) = parse_prod_tail_fuel (n - prod_ops e1 - 1) e1 rest"
    and ih1_sum:
    "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 e1) + 3 \<longrightarrow> (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
       parse_sum_fuel n (toks_of_expr 0 e1 @ rest) = parse_sum_tail_fuel (n - sum_ops e1 - 1) e1 rest"
    by blast+
  from AEOp.IH(2)[OF w2] have ih2_atom:
    "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 2 e2) + 1 \<longrightarrow> parse_atom_fuel n (toks_of_expr 2 e2 @ rest) = Some (e2, rest)"
    and ih2_prod:
    "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 1 e2) + 2 \<longrightarrow> parse_product_fuel n (toks_of_expr 1 e2 @ rest) = parse_prod_tail_fuel (n - prod_ops e2 - 1) e2 rest"
    by blast+
  show ?case
  proof (cases "bop = Add \<or> bop = Sub")
    case True
    let ?op_tok = "if bop = Add then TPlus else TMinus"
    have sum_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 (AEOp bop e1 e2)) + 3 \<longrightarrow>
                    (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
                    parse_sum_fuel n (toks_of_expr 0 (AEOp bop e1 e2) @ rest) =
                      parse_sum_tail_fuel (n - sum_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
    proof (intro allI impI)
      fix n :: nat and rest :: "src_tok list"
      assume fuel_n: "n \<ge> 4 * length (toks_of_expr 0 (AEOp bop e1 e2)) + 3"
        and no_mul_div: "rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)"
      have tok0: "toks_of_expr 0 (AEOp bop e1 e2) = toks_of_expr 0 e1 @ [?op_tok] @ toks_of_expr 1 e2"
        using True by auto
      have fuel_e1: "n \<ge> 4 * length (toks_of_expr 0 e1) + 3" using fuel_n tok0 by simp
      have tl_nd: "?op_tok # toks_of_expr 1 e2 @ rest = [] \<or>
                   (hd (?op_tok # toks_of_expr 1 e2 @ rest) \<noteq> TMul \<and> hd (?op_tok # toks_of_expr 1 e2 @ rest) \<noteq> TDiv)"
        by simp
      from ih1_sum[rule_format, OF fuel_e1 tl_nd] tok0
      have s1: "parse_sum_fuel n (toks_of_expr 0 (AEOp bop e1 e2) @ rest) =
                parse_sum_tail_fuel (n - sum_ops e1 - 1) e1 (?op_tok # toks_of_expr 1 e2 @ rest)"
        by simp
      from sum_ops_len[OF w1] have l1: "2 * sum_ops e1 + 1 \<le> length (toks_of_expr 0 e1)" .
      have len0: "length (toks_of_expr 0 (AEOp bop e1 e2)) = length (toks_of_expr 0 e1) + 1 + length (toks_of_expr 1 e2)"
        using tok0 by simp
      have m_pos: "n - sum_ops e1 - 1 \<ge> 1" using fuel_n len0 l1 by arith
      then obtain m where m_suc: "n - sum_ops e1 - 1 = Suc m" by (cases "n - sum_ops e1 - 1") auto
      have m_e2: "m \<ge> 4 * length (toks_of_expr 1 e2) + 2"
        using fuel_n len0 l1 m_suc by arith
      from prod_ops_len[OF w2] m_e2 have p2_pos: "m - prod_ops e2 - 1 \<ge> 1" by arith
      then obtain m2 where m2_suc: "m - prod_ops e2 - 1 = Suc m2" by (cases "m - prod_ops e2 - 1") auto
      from ih2_prod[rule_format, OF m_e2, of rest] m2_suc no_mul_div
      have p2: "parse_product_fuel m (toks_of_expr 1 e2 @ rest) = Some (e2, rest)"
        by (cases rest) simp_all
      have sum_eq: "sum_ops (AEOp bop e1 e2) = Suc (sum_ops e1)" using True by auto
      have m_eq: "m = n - sum_ops (AEOp bop e1 e2) - 1" using m_suc sum_eq by arith
      show "parse_sum_fuel n (toks_of_expr 0 (AEOp bop e1 e2) @ rest) =
              parse_sum_tail_fuel (n - sum_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
        using s1 m_suc p2 m_eq True by (cases "bop = Add") simp_all
    qed
    have atom_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 2 (AEOp bop e1 e2)) + 1 \<longrightarrow>
                     parse_atom_fuel n (toks_of_expr 2 (AEOp bop e1 e2) @ rest) = Some (AEOp bop e1 e2, rest)"
    proof (intro allI impI)
      fix n :: nat and rest :: "src_tok list"
      assume fuel_n: "n \<ge> 4 * length (toks_of_expr 2 (AEOp bop e1 e2)) + 1"
      then obtain n' where n_suc: "n = Suc n'" by (cases n) auto
      have tok2: "toks_of_expr 2 (AEOp bop e1 e2) = TLParen # toks_of_expr 0 (AEOp bop e1 e2) @ [TRParen]"
        using True by auto
      have fuel_sub: "n' \<ge> 4 * length (toks_of_expr 0 (AEOp bop e1 e2)) + 3" using fuel_n n_suc tok2 by simp
      have rp: "TRParen # rest = [] \<or> (hd (TRParen # rest) \<noteq> TMul \<and> hd (TRParen # rest) \<noteq> TDiv)" by simp
      from sum_ops_len[OF AEOp.prems] have "2 * sum_ops (AEOp bop e1 e2) + 1 \<le> length (toks_of_expr 0 (AEOp bop e1 e2))" .
      with fuel_sub have "n' - sum_ops (AEOp bop e1 e2) - 1 \<ge> 1" by arith
      then obtain m where m_suc: "n' - sum_ops (AEOp bop e1 e2) - 1 = Suc m"
        by (cases "n' - sum_ops (AEOp bop e1 e2) - 1") auto
      from sum_ok[rule_format, OF fuel_sub rp] m_suc n_suc tok2
      show "parse_atom_fuel n (toks_of_expr 2 (AEOp bop e1 e2) @ rest) = Some (AEOp bop e1 e2, rest)"
        by simp
    qed
    have toks12: "toks_of_expr 1 (AEOp bop e1 e2) = toks_of_expr 2 (AEOp bop e1 e2)" using True by auto
    have po0: "prod_ops (AEOp bop e1 e2) = 0" using True by auto
    from lift_atom_to_prod[OF atom_ok toks12 po0] atom_ok sum_ok
    show ?thesis by blast
  next
    case False
    then have mul_div: "bop = Mul \<or> bop = Div" by (cases bop) auto
    let ?op_tok = "if bop = Mul then TMul else TDiv"
    have prod_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 1 (AEOp bop e1 e2)) + 2 \<longrightarrow>
                     parse_product_fuel n (toks_of_expr 1 (AEOp bop e1 e2) @ rest) =
                       parse_prod_tail_fuel (n - prod_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
    proof (intro allI impI)
      fix n :: nat and rest :: "src_tok list"
      assume fuel_n: "n \<ge> 4 * length (toks_of_expr 1 (AEOp bop e1 e2)) + 2"
      have tok1: "toks_of_expr 1 (AEOp bop e1 e2) = toks_of_expr 1 e1 @ [?op_tok] @ toks_of_expr 2 e2"
        using mul_div by auto
      have fuel_e1: "n \<ge> 4 * length (toks_of_expr 1 e1) + 2" using fuel_n tok1 by simp
      from ih1_prod[rule_format, OF fuel_e1, of "?op_tok # toks_of_expr 2 e2 @ rest"] tok1
      have p1: "parse_product_fuel n (toks_of_expr 1 (AEOp bop e1 e2) @ rest) =
                parse_prod_tail_fuel (n - prod_ops e1 - 1) e1 (?op_tok # toks_of_expr 2 e2 @ rest)"
        by simp
      from prod_ops_len[OF w1] have l1: "2 * prod_ops e1 + 1 \<le> length (toks_of_expr 1 e1)" .
      have len1: "length (toks_of_expr 1 (AEOp bop e1 e2)) = length (toks_of_expr 1 e1) + 1 + length (toks_of_expr 2 e2)"
        using tok1 by simp
      have m_pos: "n - prod_ops e1 - 1 \<ge> 1" using fuel_n len1 l1 by arith
      then obtain m where m_suc: "n - prod_ops e1 - 1 = Suc m" by (cases "n - prod_ops e1 - 1") auto
      have m_e2: "m \<ge> 4 * length (toks_of_expr 2 e2) + 1" using fuel_n len1 l1 m_suc by arith
      from ih2_atom[rule_format, OF m_e2, of rest]
      have a2: "parse_atom_fuel m (toks_of_expr 2 e2 @ rest) = Some (e2, rest)" .
      have prod_eq: "prod_ops (AEOp bop e1 e2) = Suc (prod_ops e1)" using mul_div by auto
      have m_eq: "m = n - prod_ops (AEOp bop e1 e2) - 1" using m_suc prod_eq by arith
      show "parse_product_fuel n (toks_of_expr 1 (AEOp bop e1 e2) @ rest) =
              parse_prod_tail_fuel (n - prod_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
        using p1 m_suc a2 m_eq mul_div by (cases "bop = Mul") simp_all
    qed
    have toks01: "toks_of_expr 0 (AEOp bop e1 e2) = toks_of_expr 1 (AEOp bop e1 e2)" using mul_div by auto
    have so0: "sum_ops (AEOp bop e1 e2) = 0" using mul_div by auto
    from lift_prod_to_sum[OF AEOp.prems prod_ok toks01 so0]
    have sum_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 (AEOp bop e1 e2)) + 3 \<longrightarrow>
                    (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
                    parse_sum_fuel n (toks_of_expr 0 (AEOp bop e1 e2) @ rest) =
                      parse_sum_tail_fuel (n - sum_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest" .
    have atom_ok: "\<forall>n rest. n \<ge> 4 * length (toks_of_expr 2 (AEOp bop e1 e2)) + 1 \<longrightarrow>
                     parse_atom_fuel n (toks_of_expr 2 (AEOp bop e1 e2) @ rest) = Some (AEOp bop e1 e2, rest)"
    proof (intro allI impI)
      fix n :: nat and rest :: "src_tok list"
      assume fuel_n: "n \<ge> 4 * length (toks_of_expr 2 (AEOp bop e1 e2)) + 1"
      then obtain n' where n_suc: "n = Suc n'" by (cases n) auto
      have tok2: "toks_of_expr 2 (AEOp bop e1 e2) = TLParen # toks_of_expr 0 (AEOp bop e1 e2) @ [TRParen]"
        using mul_div by auto
      have fuel_sub: "n' \<ge> 4 * length (toks_of_expr 0 (AEOp bop e1 e2)) + 3" using fuel_n n_suc tok2 by simp
      have rp: "TRParen # rest = [] \<or> (hd (TRParen # rest) \<noteq> TMul \<and> hd (TRParen # rest) \<noteq> TDiv)" by simp
      from sum_ops_len[OF AEOp.prems] have "2 * sum_ops (AEOp bop e1 e2) + 1 \<le> length (toks_of_expr 0 (AEOp bop e1 e2))" .
      with fuel_sub have "n' - sum_ops (AEOp bop e1 e2) - 1 \<ge> 1" by arith
      then obtain m where m_suc: "n' - sum_ops (AEOp bop e1 e2) - 1 = Suc m"
        by (cases "n' - sum_ops (AEOp bop e1 e2) - 1") auto
      from sum_ok[rule_format, OF fuel_sub rp] m_suc n_suc tok2
      show "parse_atom_fuel n (toks_of_expr 2 (AEOp bop e1 e2) @ rest) = Some (AEOp bop e1 e2, rest)"
        by simp
    qed
    from atom_ok prod_ok sum_ok show ?thesis by blast
  qed
qed

lemma parse_expr_toks_roundtrip:
  assumes "wf_ast_expr e"
  shows
    "(\<forall>n rest. n \<ge> 4 * length (toks_of_expr 2 e) + 1 \<longrightarrow>
        parse_atom_fuel n (toks_of_expr 2 e @ rest) = Some (e, rest))"
    and
    "(\<forall>n rest. n \<ge> 4 * length (toks_of_expr 1 e) + 2 \<longrightarrow>
        parse_product_fuel n (toks_of_expr 1 e @ rest) =
          parse_prod_tail_fuel (n - prod_ops e - 1) e rest)"
    and
    "(\<forall>n rest. n \<ge> 4 * length (toks_of_expr 0 e) + 3 \<longrightarrow>
        (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
        parse_sum_fuel n (toks_of_expr 0 e @ rest) =
          parse_sum_tail_fuel (n - sum_ops e - 1) e rest)"
  using parse_expr_toks_roundtrip_conj[OF assms] by blast+

lemma parse_expr_roundtrip:
  assumes "wf_ast_expr e"
    and hr: "rest = [] \<or> (hd rest \<noteq> TPlus \<and> hd rest \<noteq> TMinus \<and> hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)"
  shows "parse_expr (toks_of_expr 0 e @ rest) = Some (e, rest)"
proof -
  let ?ts = "toks_of_expr 0 e @ rest"
  have fuel_sum: "4 * length ?ts + 4 \<ge> 4 * length (toks_of_expr 0 e) + 3" by simp
  from sum_ops_len[OF assms(1)] fuel_sum have "4 * length ?ts + 4 - sum_ops e - 1 \<ge> 1" by arith
  then obtain m where m_suc: "4 * length ?ts + 4 - sum_ops e - 1 = Suc m"
    by (cases "4 * length ?ts + 4 - sum_ops e - 1") auto
  have hr': "rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)" using hr by auto
  from parse_expr_toks_roundtrip(3)[OF assms(1), rule_format, OF fuel_sum hr'] hr m_suc
  show ?thesis unfolding parse_expr_def by (cases rest) simp_all
qed

section \<open>Statement and Program Round-Trip Theorem\<close>

lemma toks_of_expr_second_not_assign:
  assumes "wf_ast_expr e"
  shows "\<not> (\<exists>x op ts'. toks_of_expr p e @ TSemi # rest = TIdent x # op # ts' \<and>
            op \<in> {TEq, TPlusEq, TMinusEq, TMulEq, TDivEq})"
  using assms
proof (induction e arbitrary: p)
  case (AEDist k)
  then obtain a b where "lex_range k = RangeOk (TRange a b) []"
    unfolding wf_ast_expr.simps is_valid_range_str_def
    by (auto split: range_lex_res.split_asm src_tok.split_asm list.split_asm if_split_asm)
  then show ?case by simp
next
  case (AEOp bop e1 e2)
  from AEOp.prems have w1: "wf_ast_expr e1" by simp
  have hd_not_assign:
    "\<not> (\<exists>x op ts'. (toks_of_expr q e1 @ xs) @ TSemi # rest = TIdent x # op # ts' \<and>
                    op \<in> {TEq, TPlusEq, TMinusEq, TMulEq, TDivEq})"
    if xn: "xs \<noteq> []" and hxs: "hd xs \<in> {TPlus, TMinus, TMul, TDiv}" for xs q
  proof (cases "length (toks_of_expr q e1) \<ge> 2")
    case True
    then obtain a b cs where abc: "toks_of_expr q e1 = a # b # cs"
      by (cases "toks_of_expr q e1"; cases "tl (toks_of_expr q e1)") auto
    from AEOp.IH(1)[OF w1, of q] abc show ?thesis by auto
  next
    case False
    with toks_of_expr_nonempty[OF w1, of q] obtain a where "toks_of_expr q e1 = [a]"
      by (cases "toks_of_expr q e1") (auto simp: Suc_le_eq)
    with xn hxs show ?thesis by (cases xs) auto
  qed
  from AEOp.prems show ?case
    using hd_not_assign[of "[TPlus] @ toks_of_expr 1 e2" 0]
          hd_not_assign[of "[TMinus] @ toks_of_expr 1 e2" 0]
          hd_not_assign[of "[TMul] @ toks_of_expr 2 e2" 1]
          hd_not_assign[of "[TDiv] @ toks_of_expr 2 e2" 1]
    by (cases bop; simp add: Let_def)
qed auto

lemma toks_of_expr_head_not_return:
  assumes "wf_ast_expr e"
  shows "hd (toks_of_expr p e) \<noteq> TKwReturn"
  using assms
proof (induction e arbitrary: p)
  case (AEDist k)
  then obtain a b where "lex_range k = RangeOk (TRange a b) []"
    unfolding wf_ast_expr.simps is_valid_range_str_def
    by (auto split: range_lex_res.split_asm src_tok.split_asm list.split_asm if_split_asm)
  then show ?case by simp
next
  case (AEOp bop e1 e2)
  from AEOp.prems have w1: "wf_ast_expr e1" by simp
  from toks_of_expr_nonempty[OF w1] AEOp.IH(1)[OF w1]
  show ?case by (cases bop; auto simp: Let_def hd_append)
qed auto

lemma parse_stmt_roundtrip:
  assumes "wf_ast_stmt s"
  shows "parse_stmt (toks_of_stmt s @ rest) = Some (s, rest)"
proof (cases s)
  case (ASAssign x e)
  with assms have we: "wf_ast_expr e" by simp
  from parse_expr_roundtrip[OF we, of "TSemi # rest"] ASAssign
  show ?thesis by (simp add: parse_stmt_def)
next
  case (ASUpdate x bop e)
  with assms have we: "wf_ast_expr e" by simp
  from parse_expr_roundtrip[OF we, of "TSemi # rest"] ASUpdate
  show ?thesis by (cases bop; simp add: parse_stmt_def parse_assign_op_def)
next
  case (ASExpr e)
  with assms have we: "wf_ast_expr e" by simp
  from toks_of_expr_second_not_assign[OF we, of 0 rest]
  have na: "\<not> (\<exists>x op ts'. toks_of_expr 0 e @ TSemi # rest = TIdent x # op # ts' \<and>
              op \<in> {TEq, TPlusEq, TMinusEq, TMulEq, TDivEq})" .
  from parse_expr_roundtrip[OF we, of "TSemi # rest"] na ASExpr
  show ?thesis
    by (cases "toks_of_expr 0 e @ TSemi # rest"; simp add: parse_stmt_def;
        cases "tl (toks_of_expr 0 e @ TSemi # rest)";
        auto simp: parse_stmt_def parse_assign_op_def split: src_tok.split)
qed

lemma parse_stmts_Cons:
  "t \<noteq> TKwReturn \<Longrightarrow>
   parse_stmts (t # ts) =
     (case parse_stmt (t # ts) of
        None \<Rightarrow> None
      | Some (s, ts') \<Rightarrow>
          (case parse_stmts ts' of
             None \<Rightarrow> None
           | Some (ss, ts'') \<Rightarrow> Some (s # ss, ts'')))"
  by (subst parse_stmts.simps) (cases t; simp)

lemma parse_stmts_roundtrip:
  assumes "list_all wf_ast_stmt ss"
  shows "parse_stmts (concat (map toks_of_stmt ss) @ TKwReturn # rest) = Some (ss, TKwReturn # rest)"
  using assms
proof (induction ss)
  case Nil
  show ?case by (subst parse_stmts.simps) simp
next
  case (Cons s ss')
  from Cons.prems have ws: "wf_ast_stmt s" and wss: "list_all wf_ast_stmt ss'" by simp_all
  have hd_nr: "toks_of_stmt s \<noteq> []" "hd (toks_of_stmt s) \<noteq> TKwReturn"
  proof -
    show "toks_of_stmt s \<noteq> []"
      by (cases s) (use ws toks_of_expr_nonempty[of _ 0] in auto)
    show "hd (toks_of_stmt s) \<noteq> TKwReturn"
    proof (cases s)
      case (ASAssign x e)
      then show ?thesis by simp
    next
      case (ASUpdate x bop e)
      then show ?thesis by (cases bop) simp_all
    next
      case (ASExpr e)
      with ws have we: "wf_ast_expr e" by simp
      from toks_of_expr_nonempty[OF we, of 0] toks_of_expr_head_not_return[OF we, of 0] ASExpr
      show ?thesis by (simp add: hd_append)
    qed
  qed
  from hd_nr(1) obtain t0 ts0 where tok_parts: "toks_of_stmt s = t0 # ts0" by (cases "toks_of_stmt s") auto
  from hd_nr(2) tok_parts have t0_nr: "t0 \<noteq> TKwReturn" by simp
  from parse_stmt_roundtrip[OF ws, of "concat (map toks_of_stmt ss') @ TKwReturn # rest"]
       Cons.IH[OF wss] parse_stmts_Cons[OF t0_nr] tok_parts
  show ?case by simp
qed

theorem parse_print_src_roundtrip:
  assumes "wf_ast_syntax a"
  shows "parse_src (print_src a) = Some a"
proof (cases a)
  case (AProg ss e)
  with assms have wss: "list_all wf_ast_stmt ss" and we: "wf_ast_expr e" by simp_all
  from lex_src_print_src[OF assms] AProg
  have lx: "lex_src (print_src a) = Some (concat (map toks_of_stmt ss) @ TKwReturn # toks_of_expr 0 e @ [TSemi])"
    by simp
  from parse_stmts_roundtrip[OF wss, of "toks_of_expr 0 e @ [TSemi]"]
       parse_expr_roundtrip[OF we, of "[TSemi]"]
       lx AProg
  show ?thesis by (simp add: parse_src_def parse_tokens_def)
qed

end
