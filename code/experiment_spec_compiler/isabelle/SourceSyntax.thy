theory SourceSyntax
  imports DistIR SyntaxCommon
begin

section \<open>Roadmap & Surface Grammar\<close>

text \<open>
  Single source of truth for the \<open>v3\<close> surface syntax (narrowed to \<open>Syntax.thy\<close>):
  \<^item> \<open>start       ::= stmt* return_stmt\<close>
  \<^item> \<open>stmt        ::= ident "=" expr ";" | ident ("+="|"-="|"*="|"/=") expr ";" | expr ";"\<close>
  \<^item> \<open>return_stmt ::= "return" expr ";"\<close>
  \<^item> \<open>expr        ::= sum\<close>
  \<^item> \<open>sum         ::= product (("+" | "-") product)*\<close>
  \<^item> \<open>product     ::= atom (("*" | "/") atom)*\<close>
  \<^item> \<open>atom        ::= number | range | "<" expr ">" | "[" expr ("," expr)* "]" | ident | "(" expr ")"\<close>
  \<^item> \<open>number      ::= ["-"] literal\<close>

  Theory layout:
  1. Identifier predicates and token datatype (\<open>src_tok\<close>)
  2. Exact base-10 rational literal converter (\<open>parse_num_lit\<close>)
  3. Well-founded lexer (\<open>skip_ws_comments\<close>, \<open>lex_one\<close>, \<open>lex_src\<close>)
  4. Recursive-descent LL(2) parser (\<open>parse_fuel\<close>, \<open>parse_stmt\<close>, \<open>parse_stmts\<close>, \<open>parse_src\<close>)
  5. Canonical printer (\<open>print_src_decimal\<close>, \<open>print_src\<close>) and syntactic well-formedness (\<open>wf_ast_syntax\<close>)
\<close>

definition is_ident_cont :: "char \<Rightarrow> bool" where
  "is_ident_cont c \<longleftrightarrow> is_ident_start c \<or> is_digit_char c"

datatype src_tok =
  TIdent string
| TKwReturn
| TLAngle
| TRAngle
| TRange int int
| TNumber string
| TEq
| TPlusEq
| TMinusEq
| TMulEq
| TDivEq
| TPlus
| TMinus
| TMul
| TDiv
| TLParen
| TRParen
| TLBrack
| TRBrack
| TComma
| TSemi

section \<open>Exact Rational Literal Converter\<close>

definition parse_exp_part :: "string \<Rightarrow> int option" where
  "parse_exp_part s =
    (case s of
       [] \<Rightarrow> Some 0
     | e # cs \<Rightarrow>
         if e = CHR ''e'' \<or> e = CHR ''E'' then
           (case cs of
              sg # ds \<Rightarrow>
                if sg = CHR ''+'' then
                  (if ds \<noteq> [] \<and> list_all is_digit_char ds then Some (int (nat_of_digits ds)) else None)
                else if sg = CHR ''-'' then
                  (if ds \<noteq> [] \<and> list_all is_digit_char ds then Some (- int (nat_of_digits ds)) else None)
                else
                  (if list_all is_digit_char cs then Some (int (nat_of_digits cs)) else None)
            | [] \<Rightarrow> None)
         else None)"

definition scale_pow10 :: "nat \<Rightarrow> int \<Rightarrow> rat" where
  "scale_pow10 m k =
     (if k \<ge> 0 then Rat.Fract (int m * 10 ^ nat k) 1
      else Rat.Fract (int m) (10 ^ nat (- k)))"

definition parse_num_lit :: "string \<Rightarrow> rat option" where
  "parse_num_lit s =
    (let i_part = takeWhile is_digit_char s;
         r1 = dropWhile is_digit_char s
     in case r1 of
          c # r1' \<Rightarrow>
            if c = CHR ''.'' then
              let f_part = takeWhile is_digit_char r1';
                  r2 = dropWhile is_digit_char r1'
              in if i_part \<noteq> [] \<or> f_part \<noteq> [] then
                   map_option (\<lambda>E. scale_pow10 (nat_of_digits (i_part @ f_part)) (E - int (length f_part)))
                     (parse_exp_part r2)
                 else None
            else if i_part \<noteq> [] then
              map_option (\<lambda>E. scale_pow10 (nat_of_digits i_part) E) (parse_exp_part r1)
            else None
        | [] \<Rightarrow>
            if i_part \<noteq> [] then Some (scale_pow10 (nat_of_digits i_part) 0)
            else None)"

section \<open>Total Surface Lexer\<close>

function skip_ws_comments :: "string \<Rightarrow> string" where
  "skip_ws_comments s =
     (case s of
        [] \<Rightarrow> []
      | [c] \<Rightarrow> (if is_ws_char c then [] else [c])
      | c1 # c2 # cs \<Rightarrow>
          (if is_ws_char c1 then skip_ws_comments (c2 # cs)
           else if c1 = CHR ''/'' \<and> c2 = CHR ''/'' then
             skip_ws_comments (dropWhile (\<lambda>c. c \<noteq> nl_ch) cs)
           else c1 # c2 # cs))"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure length")
     (auto simp: le_imp_less_Suc le_less_trans[OF length_dropWhile_le])

declare skip_ws_comments.simps[simp del]

lemma skip_ws_comments_len: "length (skip_ws_comments s) \<le> length s"
proof (induction s rule: length_induct)
  case (1 s)
  show ?case
  proof (cases s)
    case Nil
    then show ?thesis by (subst skip_ws_comments.simps) simp
  next
    case (Cons c1 cs1)
    show ?thesis
    proof (cases cs1)
      case Nil
      then show ?thesis unfolding Cons \<open>s = c1 # cs1\<close> by (subst skip_ws_comments.simps) simp
    next
      case (Cons c2 cs2)
      have lt1: "length (c2 # cs2) < length s" using \<open>s = c1 # cs1\<close> Cons by simp
      have h1: "length (skip_ws_comments (c2 # cs2)) \<le> length (c2 # cs2)"
        using "1.IH"[rule_format, OF lt1] by simp
      have dw_le: "length (dropWhile (\<lambda>c. c \<noteq> nl_ch) cs2) \<le> length cs2"
        by (rule length_dropWhile_le)
      have lt2: "length (dropWhile (\<lambda>c. c \<noteq> nl_ch) cs2) < length s"
        using dw_le \<open>s = c1 # cs1\<close> Cons by simp
      have h2: "length (skip_ws_comments (dropWhile (\<lambda>c. c \<noteq> nl_ch) cs2)) \<le> length (dropWhile (\<lambda>c. c \<noteq> nl_ch) cs2)"
        using "1.IH"[rule_format, OF lt2] by simp
      show ?thesis
        unfolding \<open>s = c1 # cs1\<close> Cons
        using h1 dw_le h2
        by (subst skip_ws_comments.simps) auto
    qed
  qed
qed

definition lex_signed_int :: "string \<Rightarrow> (int \<times> string) option" where
  "lex_signed_int s =
    (case s of
       c # cs \<Rightarrow>
         if c = CHR ''-'' then
           let ds = takeWhile is_digit_char cs;
               rem = dropWhile is_digit_char cs
           in if ds = [] then None else Some (- int (nat_of_digits ds), rem)
         else
           let ds = takeWhile is_digit_char s;
               rem = dropWhile is_digit_char s
           in if ds = [] then None else Some (int (nat_of_digits ds), rem)
     | [] \<Rightarrow> None)"

datatype range_lex_res =
  RangeOk src_tok string
| RangeInvalid
| RangeNoMatch

definition lex_range :: "string \<Rightarrow> range_lex_res" where
  "lex_range s =
    (case lex_signed_int s of
       None \<Rightarrow> RangeNoMatch
     | Some (start, r1) \<Rightarrow>
         let r2 = dropWhile is_ws_char r1
         in (case r2 of
               c1 # c2 # r3 \<Rightarrow>
                 if c1 = CHR ''.'' \<and> c2 = CHR ''.'' then
                   let r4 = dropWhile is_ws_char r3
                   in (case lex_signed_int r4 of
                         None \<Rightarrow> RangeInvalid
                       | Some (stop, r5) \<Rightarrow>
                           (case r5 of
                              c # _ \<Rightarrow>
                                if c = CHR ''.'' \<or> c = CHR ''e'' \<or> c = CHR ''E''
                                then RangeInvalid
                                else if start < stop then RangeOk (TRange start stop) r5
                                else RangeInvalid
                            | [] \<Rightarrow>
                                if start < stop then RangeOk (TRange start stop) []
                                else RangeInvalid))
                 else RangeNoMatch
             | _ \<Rightarrow> RangeNoMatch))"

definition lex_exp_tail :: "string \<Rightarrow> string \<Rightarrow> string \<times> string" where
  "lex_exp_tail mant r2 =
    (case r2 of
       e # r2' \<Rightarrow>
         if e = CHR ''e'' \<or> e = CHR ''E'' then
           (case r2' of
              sg # r2'' \<Rightarrow>
                if sg = CHR ''+'' \<or> sg = CHR ''-'' then
                  let exp_ds = takeWhile is_digit_char r2'';
                      r3 = dropWhile is_digit_char r2''
                  in if exp_ds \<noteq> [] then (mant @ [e, sg] @ exp_ds, r3) else (mant, r2)
                else
                  let exp_ds = takeWhile is_digit_char r2';
                      r3 = dropWhile is_digit_char r2'
                  in if exp_ds \<noteq> [] then (mant @ [e] @ exp_ds, r3) else (mant, r2)
            | [] \<Rightarrow> (mant, r2))
         else (mant, r2)
     | [] \<Rightarrow> (mant, []))"

definition lex_number_str :: "string \<Rightarrow> (string \<times> string) option" where
  "lex_number_str s =
    (let mant_opt =
       (case s of
          [] \<Rightarrow> None
        | c # cs \<Rightarrow>
            if is_digit_char c then
              let i_part = takeWhile is_digit_char s;
                  r1 = dropWhile is_digit_char s
              in (case r1 of
                    d # r1' \<Rightarrow>
                      if d = CHR ''.'' then
                        let f_part = takeWhile is_digit_char r1';
                            r2 = dropWhile is_digit_char r1'
                        in Some (i_part @ [CHR ''.''] @ f_part, r2)
                      else Some (i_part, r1)
                  | [] \<Rightarrow> Some (i_part, []))
            else if c = CHR ''.'' then
              (case cs of
                 d # _ \<Rightarrow>
                   if is_digit_char d then
                     let f_part = takeWhile is_digit_char cs;
                         r2 = dropWhile is_digit_char cs
                     in Some ([CHR ''.''] @ f_part, r2)
                   else None
               | [] \<Rightarrow> None)
            else None)
     in map_option (\<lambda>(mant, r2). lex_exp_tail mant r2) mant_opt)"

definition lex_ident :: "string \<Rightarrow> (src_tok \<times> string) option" where
  "lex_ident s =
    (case s of
       [] \<Rightarrow> None
     | c # cs \<Rightarrow>
         if is_ident_start c then
           let rest_id = takeWhile is_ident_cont cs;
               rem = dropWhile is_ident_cont cs;
               name = c # rest_id
           in if name = ''return'' then Some (TKwReturn, rem)
              else Some (TIdent name, rem)
         else None)"

definition lex_single_punct :: "char \<Rightarrow> src_tok option" where
  "lex_single_punct c =
    (if c = CHR ''='' then Some TEq
     else if c = CHR ''+'' then Some TPlus
     else if c = CHR ''-'' then Some TMinus
     else if c = CHR ''*'' then Some TMul
     else if c = CHR ''/'' then Some TDiv
     else if c = CHR ''('' then Some TLParen
     else if c = CHR '')'' then Some TRParen
     else if c = CHR ''['' then Some TLBrack
     else if c = CHR '']'' then Some TRBrack
     else if c = CHR ''<'' then Some TLAngle
     else if c = CHR ''>'' then Some TRAngle
     else if c = CHR '','' then Some TComma
     else if c = CHR '';'' then Some TSemi
     else None)"

definition lex_two_char_punct :: "char \<Rightarrow> char \<Rightarrow> src_tok option" where
  "lex_two_char_punct c1 c2 =
    (if c2 \<noteq> CHR ''='' then None
     else if c1 = CHR ''+'' then Some TPlusEq
     else if c1 = CHR ''-'' then Some TMinusEq
     else if c1 = CHR ''*'' then Some TMulEq
     else if c1 = CHR ''/'' then Some TDivEq
     else None)"

definition lex_punct :: "string \<Rightarrow> (src_tok \<times> string) option" where
  "lex_punct s =
    (case s of
       [] \<Rightarrow> None
     | c1 # cs \<Rightarrow>
         (case cs of
            c2 # cs2 \<Rightarrow>
              (case lex_two_char_punct c1 c2 of
                 Some tok \<Rightarrow> Some (tok, cs2)
               | None \<Rightarrow> map_option (\<lambda>tok. (tok, cs)) (lex_single_punct c1))
          | [] \<Rightarrow> map_option (\<lambda>tok. (tok, [])) (lex_single_punct c1)))"

definition lex_one :: "string \<Rightarrow> (src_tok \<times> string) option" where
  "lex_one s =
    (case lex_range s of
       RangeOk tok rem \<Rightarrow> Some (tok, rem)
     | RangeInvalid \<Rightarrow> None
     | RangeNoMatch \<Rightarrow>
         (case lex_number_str s of
            Some (num_str, rem) \<Rightarrow> Some (TNumber num_str, rem)
          | None \<Rightarrow>
              (case lex_ident s of
                 Some res \<Rightarrow> Some res
               | None \<Rightarrow> lex_punct s)))"

lemma lex_signed_int_len:
  "lex_signed_int s = Some (x, rem) \<Longrightarrow> length rem < length s"
  unfolding lex_signed_int_def
  by (cases s)
     (auto simp: Let_def length_dropWhile_le split: if_split_asm
           intro: le_less_trans[OF length_dropWhile_le])

lemma lex_range_len:
  "lex_range s = RangeOk tok rem \<Longrightarrow> length rem < length s"
proof -
  assume "lex_range s = RangeOk tok rem"
  then obtain start r1 r3 stop where
    si: "lex_signed_int s = Some (start, r1)"
    and d1: "dropWhile is_ws_char r1 = CHR ''.'' # CHR ''.'' # r3"
    and si2: "lex_signed_int (dropWhile is_ws_char r3) = Some (stop, rem)"
    unfolding lex_range_def
    by (auto split: option.split_asm list.split_asm if_split_asm)
  from lex_signed_int_len[OF si] have l1: "length r1 < length s" .
  from length_dropWhile_le[of is_ws_char r1] d1 have l2: "length r3 < length r1" by auto
  from lex_signed_int_len[OF si2] length_dropWhile_le[of is_ws_char r3]
  have "length rem < length r3" by arith
  with l1 l2 show ?thesis by arith
qed

lemma lex_exp_tail_len:
  "length (snd (lex_exp_tail mant r2)) \<le> length r2"
  unfolding lex_exp_tail_def
  by (auto simp: Let_def split: list.split if_split)
     (metis length_dropWhile_le le_SucI order_trans)+

lemma lex_number_str_len:
  "lex_number_str s = Some (num_str, rem) \<Longrightarrow> length rem < length s"
proof -
  assume H: "lex_number_str s = Some (num_str, rem)"
  show ?thesis
  proof (cases s)
    case Nil
    with H show ?thesis by (simp add: lex_number_str_def)
  next
    case (Cons c cs)
    have dw_le: "length (dropWhile P xs) \<le> length xs" for P :: "char \<Rightarrow> bool" and xs :: string
      by (rule length_dropWhile_le)
    show ?thesis
    proof (cases "is_digit_char c")
      case True
      let ?r1 = "dropWhile is_digit_char (c # cs)"
      have lr1: "length ?r1 \<le> length cs" using True dw_le[of is_digit_char cs] by simp
      show ?thesis
      proof (cases ?r1)
        case Nil
        with True have dw_cs: "dropWhile is_digit_char cs = []"
          by (auto simp: dropWhile_eq_Nil_conv)
        from H Cons True show ?thesis
          by (simp add: lex_number_str_def Let_def lex_exp_tail_def dw_cs)
      next
        case (Cons d r1')
        show ?thesis
        proof (cases "d = CHR ''.''")
          case d_eq: True
          from H Cons True \<open>?r1 = d # r1'\<close> d_eq
          have "snd (lex_exp_tail (c # takeWhile is_digit_char cs @ CHR ''.'' # takeWhile is_digit_char r1')
                                  (dropWhile is_digit_char r1')) = rem"
            unfolding \<open>s = c # cs\<close> lex_number_str_def Let_def by simp
          from lex_exp_tail_len[of "c # takeWhile is_digit_char cs @ CHR ''.'' # takeWhile is_digit_char r1'"
                                   "dropWhile is_digit_char r1'"]
               dw_le[of is_digit_char r1'] lr1 \<open>?r1 = d # r1'\<close> Cons this
          show ?thesis unfolding \<open>s = c # cs\<close> by auto
        next
          case d_ne: False
          from H Cons True \<open>?r1 = d # r1'\<close> d_ne
          have "snd (lex_exp_tail (c # takeWhile is_digit_char cs) (d # r1')) = rem"
            unfolding \<open>s = c # cs\<close> lex_number_str_def Let_def by simp
          from lex_exp_tail_len[of "c # takeWhile is_digit_char cs" "d # r1'"] lr1 \<open>?r1 = d # r1'\<close> Cons this
          show ?thesis unfolding \<open>s = c # cs\<close> by auto
        qed
      qed
    next
      case False
      with H Cons obtain d ds where
        dd: "c = CHR ''.''" "cs = d # ds" "is_digit_char d"
        by (auto simp: lex_number_str_def Let_def split: if_split_asm list.split_asm)
      from H Cons False dd
      have "snd (lex_exp_tail (CHR ''.'' # d # takeWhile is_digit_char ds)
                              (dropWhile is_digit_char ds)) = rem"
        unfolding \<open>s = c # cs\<close> lex_number_str_def Let_def by simp
      from lex_exp_tail_len[of "CHR ''.'' # d # takeWhile is_digit_char ds" "dropWhile is_digit_char ds"]
           dw_le[of is_digit_char ds] dd Cons this
      show ?thesis unfolding \<open>s = c # cs\<close> by auto
    qed
  qed
qed

lemma lex_ident_len:
  "lex_ident s = Some (tok, rem) \<Longrightarrow> length rem < length s"
  unfolding lex_ident_def
  by (cases s)
     (auto simp: Let_def split: if_split_asm intro: le_less_trans[OF length_dropWhile_le])

lemma lex_punct_len:
  "lex_punct s = Some (tok, rem) \<Longrightarrow> length rem < length s"
  unfolding lex_punct_def
  by (cases s) (auto split: list.split_asm option.split_asm)

lemma lex_one_len:
  "lex_one s = Some (tok, rem) \<Longrightarrow> length rem < length s"
  unfolding lex_one_def
  by (auto dest: lex_range_len lex_number_str_len lex_ident_len lex_punct_len
      split: range_lex_res.split_asm option.split_asm)

function lex_src :: "string \<Rightarrow> src_tok list option" where
  "lex_src s =
     (case skip_ws_comments s of
        [] \<Rightarrow> Some []
      | s' \<Rightarrow> (case lex_one s' of
                 None \<Rightarrow> None
               | Some (tok, rem) \<Rightarrow> map_option (Cons tok) (lex_src rem)))"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure length")
     (auto dest!: lex_one_len intro: order_less_le_trans[OF _ skip_ws_comments_len])

declare lex_src.simps[simp del]

section \<open>Recursive-Descent LL(2) Parser\<close>

datatype expr_parse_mode =
  ParseSum
| ParseSumRest ast_expr
| ParseProd
| ParseProdRest ast_expr
| ParseAtom
| ParseVecTail

datatype expr_parse_result =
  ParsedExpr ast_expr "src_tok list"
| ParsedExprs "ast_expr list" "src_tok list"

function parse_fuel :: "nat \<Rightarrow> expr_parse_mode \<Rightarrow> src_tok list \<Rightarrow> expr_parse_result option" where
  "parse_fuel n m ts =
     (if n = 0 then None
      else let k = n - 1 in
        (case m of
           ParseSum \<Rightarrow>
             (case parse_fuel k ParseProd ts of
                Some (ParsedExpr e1 ts1) \<Rightarrow> parse_fuel k (ParseSumRest e1) ts1
              | _ \<Rightarrow> None)
         | ParseSumRest acc \<Rightarrow>
             (case ts of
                TPlus # ts' \<Rightarrow>
                  (case parse_fuel k ParseProd ts' of
                     Some (ParsedExpr e2 ts1) \<Rightarrow> parse_fuel k (ParseSumRest (AEOp Add acc e2)) ts1
                   | _ \<Rightarrow> None)
              | TMinus # ts' \<Rightarrow>
                  (case parse_fuel k ParseProd ts' of
                     Some (ParsedExpr e2 ts1) \<Rightarrow> parse_fuel k (ParseSumRest (AEOp Sub acc e2)) ts1
                   | _ \<Rightarrow> None)
              | _ \<Rightarrow> Some (ParsedExpr acc ts))
         | ParseProd \<Rightarrow>
             (case parse_fuel k ParseAtom ts of
                Some (ParsedExpr e1 ts1) \<Rightarrow> parse_fuel k (ParseProdRest e1) ts1
              | _ \<Rightarrow> None)
         | ParseProdRest acc \<Rightarrow>
             (case ts of
                TMul # ts' \<Rightarrow>
                  (case parse_fuel k ParseAtom ts' of
                     Some (ParsedExpr e2 ts1) \<Rightarrow> parse_fuel k (ParseProdRest (AEOp Mul acc e2)) ts1
                   | _ \<Rightarrow> None)
              | TDiv # ts' \<Rightarrow>
                  (case parse_fuel k ParseAtom ts' of
                     Some (ParsedExpr e2 ts1) \<Rightarrow> parse_fuel k (ParseProdRest (AEOp Div acc e2)) ts1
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
                  (case parse_fuel k ParseSum ts' of
                     Some (ParsedExpr e (TRAngle # ts'')) \<Rightarrow> Some (ParsedExpr (AEDistIndep e) ts'')
                   | _ \<Rightarrow> None)
              | TLBrack # ts' \<Rightarrow>
                  (case parse_fuel k ParseSum ts' of
                     Some (ParsedExpr e0 ts1) \<Rightarrow>
                       (case parse_fuel k ParseVecTail ts1 of
                          Some (ParsedExprs es ts2) \<Rightarrow> Some (ParsedExpr (AEVec (e0 # es)) ts2)
                        | _ \<Rightarrow> None)
                   | _ \<Rightarrow> None)
              | TIdent x # ts' \<Rightarrow> Some (ParsedExpr (AEVar x) ts')
              | TLParen # ts' \<Rightarrow>
                  (case parse_fuel k ParseSum ts' of
                     Some (ParsedExpr e (TRParen # ts'')) \<Rightarrow> Some (ParsedExpr e ts'')
                   | _ \<Rightarrow> None)
              | _ \<Rightarrow> None)
         | ParseVecTail \<Rightarrow>
             (case ts of
                TComma # ts' \<Rightarrow>
                  (case parse_fuel k ParseSum ts' of
                     Some (ParsedExpr e ts1) \<Rightarrow>
                       (case parse_fuel k ParseVecTail ts1 of
                          Some (ParsedExprs es ts2) \<Rightarrow> Some (ParsedExprs (e # es) ts2)
                        | _ \<Rightarrow> None)
                   | _ \<Rightarrow> None)
              | TRBrack # ts' \<Rightarrow> Some (ParsedExprs [] ts')
              | _ \<Rightarrow> None)))"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure fst") auto

declare parse_fuel.simps[simp del]

definition parse_sum_fuel :: "nat \<Rightarrow> src_tok list \<Rightarrow> (ast_expr \<times> src_tok list) option" where
  "parse_sum_fuel n ts = (case parse_fuel n ParseSum ts of Some (ParsedExpr e r) \<Rightarrow> Some (e, r) | _ \<Rightarrow> None)"

definition parse_sum_tail_fuel :: "nat \<Rightarrow> ast_expr \<Rightarrow> src_tok list \<Rightarrow> (ast_expr \<times> src_tok list) option" where
  "parse_sum_tail_fuel n acc ts = (case parse_fuel n (ParseSumRest acc) ts of Some (ParsedExpr e r) \<Rightarrow> Some (e, r) | _ \<Rightarrow> None)"

definition parse_product_fuel :: "nat \<Rightarrow> src_tok list \<Rightarrow> (ast_expr \<times> src_tok list) option" where
  "parse_product_fuel n ts = (case parse_fuel n ParseProd ts of Some (ParsedExpr e r) \<Rightarrow> Some (e, r) | _ \<Rightarrow> None)"

definition parse_prod_tail_fuel :: "nat \<Rightarrow> ast_expr \<Rightarrow> src_tok list \<Rightarrow> (ast_expr \<times> src_tok list) option" where
  "parse_prod_tail_fuel n acc ts = (case parse_fuel n (ParseProdRest acc) ts of Some (ParsedExpr e r) \<Rightarrow> Some (e, r) | _ \<Rightarrow> None)"

definition parse_atom_fuel :: "nat \<Rightarrow> src_tok list \<Rightarrow> (ast_expr \<times> src_tok list) option" where
  "parse_atom_fuel n ts = (case parse_fuel n ParseAtom ts of Some (ParsedExpr e r) \<Rightarrow> Some (e, r) | _ \<Rightarrow> None)"

definition parse_vec_tail_fuel :: "nat \<Rightarrow> src_tok list \<Rightarrow> (ast_expr list \<times> src_tok list) option" where
  "parse_vec_tail_fuel n ts = (case parse_fuel n ParseVecTail ts of Some (ParsedExprs es r) \<Rightarrow> Some (es, r) | _ \<Rightarrow> None)"

definition parse_expr :: "src_tok list \<Rightarrow> (ast_expr \<times> src_tok list) option" where
  "parse_expr ts = parse_sum_fuel (4 * length ts + 4) ts"

lemma parse_fuel_len:
  "parse_fuel n m ts = Some res \<Longrightarrow>
     (case res of
        ParsedExpr _ ts' \<Rightarrow>
          (case m of
             ParseSumRest _ \<Rightarrow> length ts' \<le> length ts
           | ParseProdRest _ \<Rightarrow> length ts' \<le> length ts
           | _ \<Rightarrow> length ts' < length ts)
      | ParsedExprs _ ts' \<Rightarrow> length ts' < length ts)"
proof (induction n arbitrary: m ts res)
  case 0
  then show ?case by (simp add: parse_fuel.simps)
next
  case (Suc n)
  note IH = Suc.IH
  from Suc.prems show ?case
  proof (cases m)
    case ParseSum
    with Suc.prems obtain e1 ts1 where
      p1: "parse_fuel n ParseProd ts = Some (ParsedExpr e1 ts1)"
      and p2: "parse_fuel n (ParseSumRest e1) ts1 = Some res"
      by (subst (asm) parse_fuel.simps)
         (auto simp: Let_def split: option.split_asm expr_parse_result.split_asm)
    from IH[OF p1] have l1: "length ts1 < length ts" by simp
    from IH[OF p2] ParseSum show ?thesis
      by (cases res; simp) (use l1 in arith)+
  next
    case (ParseSumRest acc)
    show ?thesis
    proof (cases ts)
      case Nil
      with Suc.prems ParseSumRest show ?thesis
        by (subst (asm) parse_fuel.simps) auto
    next
      case (Cons t ts')
      show ?thesis
      proof (cases "t = TPlus \<or> t = TMinus")
        case True
        with Suc.prems ParseSumRest Cons obtain e2 ts1 where
          p1: "parse_fuel n ParseProd ts' = Some (ParsedExpr e2 ts1)"
          and p2: "parse_fuel n (ParseSumRest (AEOp (if t = TPlus then Add else Sub) acc e2)) ts1 = Some res"
          by (subst (asm) parse_fuel.simps)
             (auto simp: Let_def split: option.split_asm expr_parse_result.split_asm)
        from IH[OF p1] have l1: "length ts1 < length ts'" by simp
        from IH[OF p2] ParseSumRest Cons l1 show ?thesis
          by (cases res; auto)
      next
        case False
        with Suc.prems ParseSumRest Cons show ?thesis
          by (subst (asm) parse_fuel.simps) (cases t; auto)
      qed
    qed
  next
    case ParseProd
    with Suc.prems obtain e1 ts1 where
      p1: "parse_fuel n ParseAtom ts = Some (ParsedExpr e1 ts1)"
      and p2: "parse_fuel n (ParseProdRest e1) ts1 = Some res"
      by (subst (asm) parse_fuel.simps)
         (auto simp: Let_def split: option.split_asm expr_parse_result.split_asm)
    from IH[OF p1] have l1: "length ts1 < length ts" by simp
    from IH[OF p2] ParseProd show ?thesis
      by (cases res; simp) (use l1 in arith)+
  next
    case (ParseProdRest acc)
    show ?thesis
    proof (cases ts)
      case Nil
      with Suc.prems ParseProdRest show ?thesis
        by (subst (asm) parse_fuel.simps) auto
    next
      case (Cons t ts')
      show ?thesis
      proof (cases "t = TMul \<or> t = TDiv")
        case True
        with Suc.prems ParseProdRest Cons obtain e2 ts1 where
          p1: "parse_fuel n ParseAtom ts' = Some (ParsedExpr e2 ts1)"
          and p2: "parse_fuel n (ParseProdRest (AEOp (if t = TMul then Mul else Div) acc e2)) ts1 = Some res"
          by (subst (asm) parse_fuel.simps)
             (auto simp: Let_def split: option.split_asm expr_parse_result.split_asm)
        from IH[OF p1] have l1: "length ts1 < length ts'" by simp
        from IH[OF p2] ParseProdRest Cons l1 show ?thesis
          by (cases res; auto)
      next
        case False
        with Suc.prems ParseProdRest Cons show ?thesis
          by (subst (asm) parse_fuel.simps) (cases t; auto)
      qed
    qed
  next
    case ParseAtom
    with Suc.prems show ?thesis
      by (subst (asm) parse_fuel.simps)
         (fastforce simp: Let_def dest: IH
                    split: list.split_asm src_tok.split_asm option.split_asm expr_parse_result.split_asm if_split_asm)
  next
    case ParseVecTail
    with Suc.prems show ?thesis
      by (subst (asm) parse_fuel.simps)
         (fastforce simp: Let_def dest: IH
                    split: list.split_asm src_tok.split_asm option.split_asm expr_parse_result.split_asm)
  qed
qed

lemma parse_expr_len:
  "parse_expr ts = Some (e, ts') \<Longrightarrow> length ts' < length ts"
  unfolding parse_expr_def parse_sum_fuel_def
  by (auto dest: parse_fuel_len split: option.split_asm expr_parse_result.split_asm)

definition parse_assign_op :: "src_tok \<Rightarrow> binop option" where
  "parse_assign_op tok =
    (case tok of
       TPlusEq \<Rightarrow> Some Add
     | TMinusEq \<Rightarrow> Some Sub
     | TMulEq \<Rightarrow> Some Mul
     | TDivEq \<Rightarrow> Some Div
     | _ \<Rightarrow> None)"

definition parse_stmt :: "src_tok list \<Rightarrow> (ast_stmt \<times> src_tok list) option" where
  "parse_stmt ts =
    (case ts of
       TIdent x # TEq # ts' \<Rightarrow>
         (case parse_expr ts' of
            Some (e, TSemi # ts'') \<Rightarrow> Some (ASAssign x e, ts'')
          | _ \<Rightarrow> None)
     | TIdent x # op # ts' \<Rightarrow>
         (case parse_assign_op op of
            Some bop \<Rightarrow>
              (case parse_expr ts' of
                 Some (e, TSemi # ts'') \<Rightarrow> Some (ASUpdate x bop e, ts'')
               | _ \<Rightarrow> None)
          | None \<Rightarrow>
              (case parse_expr ts of
                 Some (e, TSemi # ts') \<Rightarrow> Some (ASExpr e, ts')
               | _ \<Rightarrow> None))
     | _ \<Rightarrow>
         (case parse_expr ts of
            Some (e, TSemi # ts') \<Rightarrow> Some (ASExpr e, ts')
          | _ \<Rightarrow> None))"

lemma parse_stmt_len:
  "parse_stmt ts = Some (s, ts') \<Longrightarrow> length ts' < length ts"
  unfolding parse_stmt_def
  by (auto dest: parse_expr_len
           split: list.split_asm src_tok.split_asm option.split_asm)

function parse_stmts :: "src_tok list \<Rightarrow> (ast_stmt list \<times> src_tok list) option" where
  "parse_stmts ts =
    (case ts of
       [] \<Rightarrow> None
     | TKwReturn # _ \<Rightarrow> Some ([], ts)
     | _ \<Rightarrow>
         (case parse_stmt ts of
            None \<Rightarrow> None
          | Some (s, ts') \<Rightarrow>
              (case parse_stmts ts' of
                 None \<Rightarrow> None
               | Some (ss, ts'') \<Rightarrow> Some (s # ss, ts''))))"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure length")
     (auto dest: parse_stmt_len)

declare parse_stmts.simps[simp del]

definition parse_tokens :: "src_tok list \<Rightarrow> ast_prog option" where
  "parse_tokens ts =
    (case parse_stmts ts of
       Some (ss, TKwReturn # ts1) \<Rightarrow>
         (case parse_expr ts1 of
            Some (e, [TSemi]) \<Rightarrow> Some (AProg ss e)
          | _ \<Rightarrow> None)
     | _ \<Rightarrow> None)"

definition parse_src :: "string \<Rightarrow> ast_prog option" where
  "parse_src s = Option.bind (lex_src s) parse_tokens"

section \<open>Canonical Printer and Syntactic Well-Formedness\<close>

function strip_factor :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "strip_factor p d =
    (if p > 1 \<and> d > 0 \<and> d mod p = 0
     then let (c, d') = strip_factor p (d div p) in (Suc c, d')
     else (0, d))"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure snd") (auto simp: div_less)

declare strip_factor.simps[simp del]

definition rat_to_dec_parts :: "rat \<Rightarrow> (bool \<times> nat \<times> nat) option" where
  "rat_to_dec_parts r =
    (let (n, d) = quotient_of r;
         dn = nat d;
         (a, d1) = strip_factor 2 dn;
         (b, d2) = strip_factor 5 d1
     in if d > 0 \<and> d2 = 1 then
          let k = max a b;
              m = nat \<bar>n\<bar> * (2 ^ (k - a)) * (5 ^ (k - b))
          in Some (n < 0, m, k)
        else None)"

definition is_decimal_rat :: "rat \<Rightarrow> bool" where
  "is_decimal_rat r \<longleftrightarrow> (rat_to_dec_parts r \<noteq> None)"

definition print_pos_decimal :: "nat \<Rightarrow> nat \<Rightarrow> string" where
  "print_pos_decimal m k =
    (if k = 0 then print_nat m
     else let ds = print_nat m;
              padded = (if length ds \<le> k then replicate (k + 1 - length ds) (CHR ''0'') @ ds else ds);
              split = length padded - k
          in take split padded @ [CHR ''.''] @ drop split padded)"

definition print_src_decimal :: "rat \<Rightarrow> string" where
  "print_src_decimal r =
    (case rat_to_dec_parts r of
       Some (is_neg, m, k) \<Rightarrow>
         if is_neg then CHR ''-'' # print_pos_decimal m k
         else print_pos_decimal m k
     | None \<Rightarrow> ''0'')"

definition is_valid_ident :: "string \<Rightarrow> bool" where
  "is_valid_ident x \<longleftrightarrow>
    (case x of
       [] \<Rightarrow> False
     | c # cs \<Rightarrow> is_ident_start c \<and> list_all is_ident_cont cs \<and> x \<noteq> ''return'')"

definition is_valid_range_str :: "string \<Rightarrow> bool" where
  "is_valid_range_str k \<longleftrightarrow>
    (case lex_range k of
       RangeOk (TRange a b) [] \<Rightarrow> k = print_int a @ ''..'' @ print_int b
     | _ \<Rightarrow> False)"

fun wf_ast_expr :: "ast_expr \<Rightarrow> bool" where
  "wf_ast_expr (AEReal r) = is_decimal_rat r"
| "wf_ast_expr (AEVar x) = is_valid_ident x"
| "wf_ast_expr (AEDist k) = is_valid_range_str k"
| "wf_ast_expr (AEDistIndep e) = wf_ast_expr e"
| "wf_ast_expr (AEOp _ e1 e2) = (wf_ast_expr e1 \<and> wf_ast_expr e2)"
| "wf_ast_expr (AEVec es) = (es \<noteq> [] \<and> list_all wf_ast_expr es)"

fun wf_ast_stmt :: "ast_stmt \<Rightarrow> bool" where
  "wf_ast_stmt (ASAssign x e) = (is_valid_ident x \<and> wf_ast_expr e)"
| "wf_ast_stmt (ASUpdate x _ e) = (is_valid_ident x \<and> wf_ast_expr e)"
| "wf_ast_stmt (ASExpr e) = wf_ast_expr e"

fun wf_ast_syntax :: "ast_prog \<Rightarrow> bool" where
  "wf_ast_syntax (AProg ss e) = (list_all wf_ast_stmt ss \<and> wf_ast_expr e)"

definition print_binop :: "binop \<Rightarrow> string" where
  "print_binop bop = (case bop of Add \<Rightarrow> '' + '' | Sub \<Rightarrow> '' - '' | Mul \<Rightarrow> '' * '' | Div \<Rightarrow> '' / '')"

definition print_update_op :: "binop \<Rightarrow> string" where
  "print_update_op bop = (case bop of Add \<Rightarrow> ''+='' | Sub \<Rightarrow> ''-='' | Mul \<Rightarrow> ''*='' | Div \<Rightarrow> ''/='')"

fun print_expr_prec :: "nat \<Rightarrow> ast_expr \<Rightarrow> string" where
  "print_expr_prec _ (AEReal r) = print_src_decimal r"
| "print_expr_prec _ (AEVar x) = x"
| "print_expr_prec _ (AEDist k) = k"
| "print_expr_prec _ (AEDistIndep e) = ''<'' @ print_expr_prec 0 e @ ''>''"
| "print_expr_prec p (AEOp bop e1 e2) =
    (let (op_prec, r_prec) = (case bop of Add \<Rightarrow> (0, 1) | Sub \<Rightarrow> (0, 1) | Mul \<Rightarrow> (1, 2) | Div \<Rightarrow> (1, 2));
         body = print_expr_prec op_prec e1 @ print_binop bop @ print_expr_prec r_prec e2
     in if p > op_prec then ''('' @ body @ '')'' else body)"
| "print_expr_prec _ (AEVec es) = ''['' @ join_sep '', '' (map (print_expr_prec 0) es) @ '']''"

definition print_expr :: "ast_expr \<Rightarrow> string" where
  "print_expr e = print_expr_prec 0 e"

fun print_stmt :: "ast_stmt \<Rightarrow> string" where
  "print_stmt (ASAssign x e) = x @ '' = '' @ print_expr e @ '';''"
| "print_stmt (ASUpdate x bop e) = x @ '' '' @ print_update_op bop @ '' '' @ print_expr e @ '';''"
| "print_stmt (ASExpr e) = print_expr e @ '';''"

fun print_src :: "ast_prog \<Rightarrow> string" where
  "print_src (AProg [] e) = ''return '' @ print_expr e @ '';''"
| "print_src (AProg ss e) = join_sep [nl_ch] (map print_stmt ss) @ [nl_ch] @ ''return '' @ print_expr e @ '';''"

end
