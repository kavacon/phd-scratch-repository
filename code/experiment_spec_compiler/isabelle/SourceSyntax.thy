theory SourceSyntax
  imports DistIR
begin

section \<open>Characters and Token Datatype\<close>

text \<open>
  Single source of truth for the \<open>v3\<close> surface syntax (Lark \<open>grammar_v3.lark\<close>
  narrowed to \<open>Syntax.thy\<close>):
  \<^item> \<open>start       ::= stmt* return_stmt\<close>
  \<^item> \<open>stmt        ::= ident "=" expr ";" | ident ("+="|"-="|"*="|"/=") expr ";" | expr ";"\<close>
  \<^item> \<open>return_stmt ::= "return" expr ";"\<close>
  \<^item> \<open>expr        ::= sum\<close>
  \<^item> \<open>sum         ::= product (("+" | "-") product)*\<close>
  \<^item> \<open>product     ::= atom (("*" | "/") atom)*\<close>
  \<^item> \<open>atom        ::= number | range | "<" expr ">" | "[" expr ("," expr)* "]" | ident | "(" expr ")"\<close>
  \<^item> \<open>number      ::= NUMBER | "-" NUMBER\<close>

  Syntactic well-formedness (\<open>wf_ast_syntax\<close>) restricts \<open>AEReal r\<close> to finite base-10
  decimal rationals (\<open>is_decimal_rat r\<close>, denominator dividing \<open>10^k\<close>), \<open>AEVar\<close>/\<open>ASAssign\<close>/\<open>ASUpdate\<close>
  names to valid non-keyword \<open>v3\<close> identifiers, \<open>AEDist k\<close> to canonical integer ranges
  \<open>"a..b"\<close> with \<open>a < b\<close>, and \<open>AEVec es\<close> to non-empty lists, yielding exact syntactic
  round-trip \<open>parse_src (print_src a) = Some a\<close>.
\<close>

definition ch_tab :: char where "ch_tab = char_of (9 :: nat)"
definition ch_nl  :: char where "ch_nl  = char_of (10 :: nat)"
definition ch_cr  :: char where "ch_cr  = char_of (13 :: nat)"

definition is_ascii_ws :: "char \<Rightarrow> bool" where
  "is_ascii_ws c \<longleftrightarrow> (c = CHR '' '' \<or> c = ch_tab \<or> c = ch_nl \<or> c = ch_cr)"

definition is_digit :: "char \<Rightarrow> bool" where
  "is_digit c \<longleftrightarrow> c \<in> set ''0123456789''"

definition is_alpha :: "char \<Rightarrow> bool" where
  "is_alpha c \<longleftrightarrow> c \<in> set ''abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ''"

definition is_ident_start :: "char \<Rightarrow> bool" where
  "is_ident_start c \<longleftrightarrow> (is_alpha c \<or> c = CHR ''_'')"

definition is_ident_cont :: "char \<Rightarrow> bool" where
  "is_ident_cont c \<longleftrightarrow> (is_ident_start c \<or> is_digit c)"

datatype v3_tok =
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

section \<open>Numeric Formatting and Exact Rational Literal Converter\<close>

definition digit_to_char :: "nat \<Rightarrow> char" where
  "digit_to_char d = ''0123456789'' ! d"

fun nat_to_digits_rev :: "nat \<Rightarrow> nat \<Rightarrow> string" where
  "nat_to_digits_rev 0 _ = []"
| "nat_to_digits_rev (Suc fuel) n =
    (if n < 10 then [digit_to_char n]
     else digit_to_char (n mod 10) # nat_to_digits_rev fuel (n div 10))"

definition nat_to_str :: "nat \<Rightarrow> string" where
  "nat_to_str n = rev (nat_to_digits_rev (Suc n) n)"

definition print_int :: "int \<Rightarrow> string" where
  "print_int i = (if i < 0 then CHR ''-'' # nat_to_str (nat (- i)) else nat_to_str (nat i))"

definition nat_of_digit :: "char \<Rightarrow> nat" where
  "nat_of_digit c =
    (if c = CHR ''0'' then 0
     else if c = CHR ''1'' then 1
     else if c = CHR ''2'' then 2
     else if c = CHR ''3'' then 3
     else if c = CHR ''4'' then 4
     else if c = CHR ''5'' then 5
     else if c = CHR ''6'' then 6
     else if c = CHR ''7'' then 7
     else if c = CHR ''8'' then 8
     else 9)"

definition nat_of_digits :: "string \<Rightarrow> nat" where
  "nat_of_digits ds = foldl (\<lambda>acc c. 10 * acc + nat_of_digit c) 0 ds"

definition parse_exp_part :: "string \<Rightarrow> int option" where
  "parse_exp_part s =
    (case s of
       [] \<Rightarrow> Some 0
     | e # cs \<Rightarrow>
         if e = CHR ''e'' \<or> e = CHR ''E'' then
           (case cs of
              sg # ds \<Rightarrow>
                if sg = CHR ''+'' then
                  (if ds \<noteq> [] \<and> list_all is_digit ds then Some (int (nat_of_digits ds)) else None)
                else if sg = CHR ''-'' then
                  (if ds \<noteq> [] \<and> list_all is_digit ds then Some (- int (nat_of_digits ds)) else None)
                else
                  (if list_all is_digit cs then Some (int (nat_of_digits cs)) else None)
            | [] \<Rightarrow> None)
         else None)"

definition parse_num_lit :: "string \<Rightarrow> rat option" where
  "parse_num_lit s =
    (let i_part = takeWhile is_digit s;
         r1 = dropWhile is_digit s
     in case r1 of
          c # r1' \<Rightarrow>
            if c = CHR ''.'' then
              let f_part = takeWhile is_digit r1';
                  r2 = dropWhile is_digit r1'
              in if i_part \<noteq> [] \<or> f_part \<noteq> [] then
                   (case parse_exp_part r2 of
                      None \<Rightarrow> None
                    | Some E \<Rightarrow>
                        let M = nat_of_digits (i_part @ f_part);
                            k = E - int (length f_part)
                        in Some (if k \<ge> 0
                                 then Rat.Fract (int M * 10 ^ nat k) 1
                                 else Rat.Fract (int M) (10 ^ nat (- k))))
                 else None
            else
              if i_part \<noteq> [] then
                (case parse_exp_part r1 of
                   None \<Rightarrow> None
                 | Some E \<Rightarrow>
                     let M = nat_of_digits i_part
                     in Some (if E \<ge> 0
                              then Rat.Fract (int M * 10 ^ nat E) 1
                              else Rat.Fract (int M) (10 ^ nat (- E))))
              else None
        | [] \<Rightarrow>
            if i_part \<noteq> [] then
              Some (Rat.Fract (int (nat_of_digits i_part)) 1)
            else None)"

section \<open>Total v3 Lexer\<close>

fun skip_ws_comments_aux :: "nat \<Rightarrow> string \<Rightarrow> string" where
  "skip_ws_comments_aux 0 s = s"
| "skip_ws_comments_aux (Suc n) [] = []"
| "skip_ws_comments_aux (Suc n) [c] = (if is_ascii_ws c then [] else [c])"
| "skip_ws_comments_aux (Suc n) (c1 # c2 # cs) =
    (if is_ascii_ws c1 then skip_ws_comments_aux n (c2 # cs)
     else if c1 = CHR ''/'' \<and> c2 = CHR ''/'' then
       skip_ws_comments_aux n (dropWhile (\<lambda>c. c \<noteq> ch_nl) cs)
     else c1 # c2 # cs)"

definition skip_ws_comments :: "string \<Rightarrow> string" where
  "skip_ws_comments s = skip_ws_comments_aux (length s) s"

definition lex_signed_int :: "string \<Rightarrow> (int \<times> string) option" where
  "lex_signed_int s =
    (case s of
       c # cs \<Rightarrow>
         if c = CHR ''-'' then
           let ds = takeWhile is_digit cs;
               rem = dropWhile is_digit cs
           in if ds = [] then None else Some (- int (nat_of_digits ds), rem)
         else
           let ds = takeWhile is_digit s;
               rem = dropWhile is_digit s
           in if ds = [] then None else Some (int (nat_of_digits ds), rem)
     | [] \<Rightarrow> None)"

datatype range_lex_res =
  RangeOk v3_tok string
| RangeInvalid
| RangeNoMatch

definition lex_range :: "string \<Rightarrow> range_lex_res" where
  "lex_range s =
    (case lex_signed_int s of
       None \<Rightarrow> RangeNoMatch
     | Some (start, r1) \<Rightarrow>
         let r2 = dropWhile is_ascii_ws r1
         in (case r2 of
               c1 # c2 # r3 \<Rightarrow>
                 if c1 = CHR ''.'' \<and> c2 = CHR ''.'' then
                   let r4 = dropWhile is_ascii_ws r3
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

definition lex_number_str :: "string \<Rightarrow> (string \<times> string) option" where
  "lex_number_str s =
    (let mant_opt =
       (case s of
          [] \<Rightarrow> None
        | c # cs \<Rightarrow>
            if is_digit c then
              let i_part = takeWhile is_digit s;
                  r1 = dropWhile is_digit s
              in (case r1 of
                    d # r1' \<Rightarrow>
                      if d = CHR ''.'' then
                        let f_part = takeWhile is_digit r1';
                            r2 = dropWhile is_digit r1'
                        in Some (i_part @ [CHR ''.''] @ f_part, r2)
                      else Some (i_part, r1)
                  | [] \<Rightarrow> Some (i_part, []))
            else if c = CHR ''.'' then
              (case cs of
                 d # _ \<Rightarrow>
                   if is_digit d then
                     let f_part = takeWhile is_digit cs;
                         r2 = dropWhile is_digit cs
                     in Some ([CHR ''.''] @ f_part, r2)
                   else None
               | [] \<Rightarrow> None)
            else None)
     in case mant_opt of
          None \<Rightarrow> None
        | Some (mant, r2) \<Rightarrow>
            (case r2 of
               e # r2' \<Rightarrow>
                 if e = CHR ''e'' \<or> e = CHR ''E'' then
                   (case r2' of
                      sg # r2'' \<Rightarrow>
                        if sg = CHR ''+'' \<or> sg = CHR ''-'' then
                          let exp_ds = takeWhile is_digit r2'';
                              r3 = dropWhile is_digit r2''
                          in if exp_ds \<noteq> []
                             then Some (mant @ [e, sg] @ exp_ds, r3)
                             else Some (mant, r2)
                        else
                          let exp_ds = takeWhile is_digit r2';
                              r3 = dropWhile is_digit r2'
                          in if exp_ds \<noteq> []
                             then Some (mant @ [e] @ exp_ds, r3)
                             else Some (mant, r2)
                    | [] \<Rightarrow> Some (mant, r2))
                 else Some (mant, r2)
             | [] \<Rightarrow> Some (mant, [])))"

definition lex_ident :: "string \<Rightarrow> (v3_tok \<times> string) option" where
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

definition lex_punct :: "string \<Rightarrow> (v3_tok \<times> string) option" where
  "lex_punct s =
    (case s of
       [] \<Rightarrow> None
     | c1 # cs \<Rightarrow>
         (case cs of
            c2 # cs2 \<Rightarrow>
              if c1 = CHR ''+'' \<and> c2 = CHR ''='' then Some (TPlusEq, cs2)
              else if c1 = CHR ''-'' \<and> c2 = CHR ''='' then Some (TMinusEq, cs2)
              else if c1 = CHR ''*'' \<and> c2 = CHR ''='' then Some (TMulEq, cs2)
              else if c1 = CHR ''/'' \<and> c2 = CHR ''='' then Some (TDivEq, cs2)
              else if c1 = CHR ''='' then Some (TEq, cs)
              else if c1 = CHR ''+'' then Some (TPlus, cs)
              else if c1 = CHR ''-'' then Some (TMinus, cs)
              else if c1 = CHR ''*'' then Some (TMul, cs)
              else if c1 = CHR ''/'' then Some (TDiv, cs)
              else if c1 = CHR ''('' then Some (TLParen, cs)
              else if c1 = CHR '')'' then Some (TRParen, cs)
              else if c1 = CHR ''['' then Some (TLBrack, cs)
              else if c1 = CHR '']'' then Some (TRBrack, cs)
              else if c1 = CHR ''<'' then Some (TLAngle, cs)
              else if c1 = CHR ''>'' then Some (TRAngle, cs)
              else if c1 = CHR '','' then Some (TComma, cs)
              else if c1 = CHR '';'' then Some (TSemi, cs)
              else None
          | [] \<Rightarrow>
              if c1 = CHR ''='' then Some (TEq, [])
              else if c1 = CHR ''+'' then Some (TPlus, [])
              else if c1 = CHR ''-'' then Some (TMinus, [])
              else if c1 = CHR ''*'' then Some (TMul, [])
              else if c1 = CHR ''/'' then Some (TDiv, [])
              else if c1 = CHR ''('' then Some (TLParen, [])
              else if c1 = CHR '')'' then Some (TRParen, [])
              else if c1 = CHR ''['' then Some (TLBrack, [])
              else if c1 = CHR '']'' then Some (TRBrack, [])
              else if c1 = CHR ''<'' then Some (TLAngle, [])
              else if c1 = CHR ''>'' then Some (TRAngle, [])
              else if c1 = CHR '','' then Some (TComma, [])
              else if c1 = CHR '';'' then Some (TSemi, [])
              else None))"

definition lex_one :: "string \<Rightarrow> (v3_tok \<times> string) option" where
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

fun lex_v3_aux :: "nat \<Rightarrow> string \<Rightarrow> v3_tok list option" where
  "lex_v3_aux 0 s = (if skip_ws_comments s = [] then Some [] else None)"
| "lex_v3_aux (Suc n) s =
    (case skip_ws_comments s of
       [] \<Rightarrow> Some []
     | s' \<Rightarrow> (case lex_one s' of
                None \<Rightarrow> None
              | Some (tok, rem) \<Rightarrow> map_option (Cons tok) (lex_v3_aux n rem)))"

definition lex_v3 :: "string \<Rightarrow> v3_tok list option" where
  "lex_v3 s = lex_v3_aux (length s) s"

section \<open>Recursive-Descent LL(2) Parser\<close>

datatype p_mode = MSum | MSumTail ast_expr | MProd | MProdTail ast_expr | MAtom | MVecTail
datatype p_res  = PExpr ast_expr "v3_tok list" | PExprs "ast_expr list" "v3_tok list"

primrec parse_fuel :: "nat \<Rightarrow> p_mode \<Rightarrow> v3_tok list \<Rightarrow> p_res option" where
  "parse_fuel 0 m ts = None"
| "parse_fuel (Suc n) m ts =
    (case m of
       MSum \<Rightarrow>
         (case parse_fuel n MProd ts of
            Some (PExpr e1 ts1) \<Rightarrow> parse_fuel n (MSumTail e1) ts1
          | _ \<Rightarrow> None)
     | MSumTail acc \<Rightarrow>
         (case ts of
            TPlus # ts' \<Rightarrow>
              (case parse_fuel n MProd ts' of
                 Some (PExpr e2 ts1) \<Rightarrow> parse_fuel n (MSumTail (AEOp Add acc e2)) ts1
               | _ \<Rightarrow> None)
          | TMinus # ts' \<Rightarrow>
              (case parse_fuel n MProd ts' of
                 Some (PExpr e2 ts1) \<Rightarrow> parse_fuel n (MSumTail (AEOp Sub acc e2)) ts1
               | _ \<Rightarrow> None)
          | _ \<Rightarrow> Some (PExpr acc ts))
     | MProd \<Rightarrow>
         (case parse_fuel n MAtom ts of
            Some (PExpr e1 ts1) \<Rightarrow> parse_fuel n (MProdTail e1) ts1
          | _ \<Rightarrow> None)
     | MProdTail acc \<Rightarrow>
         (case ts of
            TMul # ts' \<Rightarrow>
              (case parse_fuel n MAtom ts' of
                 Some (PExpr e2 ts1) \<Rightarrow> parse_fuel n (MProdTail (AEOp Mul acc e2)) ts1
               | _ \<Rightarrow> None)
          | TDiv # ts' \<Rightarrow>
              (case parse_fuel n MAtom ts' of
                 Some (PExpr e2 ts1) \<Rightarrow> parse_fuel n (MProdTail (AEOp Div acc e2)) ts1
               | _ \<Rightarrow> None)
          | _ \<Rightarrow> Some (PExpr acc ts))
     | MAtom \<Rightarrow>
         (case ts of
            TNumber s # ts' \<Rightarrow>
              map_option (\<lambda>r. PExpr (AEReal r) ts') (parse_num_lit s)
          | TMinus # ts' \<Rightarrow>
              (case ts' of
                 TNumber s # ts'' \<Rightarrow>
                   map_option (\<lambda>r. PExpr (AEReal (- r)) ts'') (parse_num_lit s)
               | _ \<Rightarrow> None)
          | TRange a b # ts' \<Rightarrow>
              (if a < b then Some (PExpr (AEDist (print_int a @ ''..'' @ print_int b)) ts') else None)
          | TLAngle # ts' \<Rightarrow>
              (case parse_fuel n MSum ts' of
                 Some (PExpr e (TRAngle # ts'')) \<Rightarrow> Some (PExpr (ADistIndep e) ts'')
               | _ \<Rightarrow> None)
          | TLBrack # ts' \<Rightarrow>
              (case parse_fuel n MSum ts' of
                 Some (PExpr e0 ts1) \<Rightarrow>
                   (case parse_fuel n MVecTail ts1 of
                      Some (PExprs es ts2) \<Rightarrow> Some (PExpr (AEVec (e0 # es)) ts2)
                    | _ \<Rightarrow> None)
               | _ \<Rightarrow> None)
          | TIdent x # ts' \<Rightarrow> Some (PExpr (AEVar x) ts')
          | TLParen # ts' \<Rightarrow>
              (case parse_fuel n MSum ts' of
                 Some (PExpr e (TRParen # ts'')) \<Rightarrow> Some (PExpr e ts'')
               | _ \<Rightarrow> None)
          | _ \<Rightarrow> None)
     | MVecTail \<Rightarrow>
         (case ts of
            TComma # ts' \<Rightarrow>
              (case parse_fuel n MSum ts' of
                 Some (PExpr e ts1) \<Rightarrow>
                   (case parse_fuel n MVecTail ts1 of
                      Some (PExprs es ts2) \<Rightarrow> Some (PExprs (e # es) ts2)
                    | _ \<Rightarrow> None)
               | _ \<Rightarrow> None)
          | TRBrack # ts' \<Rightarrow> Some (PExprs [] ts')
          | _ \<Rightarrow> None))"

definition parse_sum_fuel :: "nat \<Rightarrow> v3_tok list \<Rightarrow> (ast_expr \<times> v3_tok list) option" where
  "parse_sum_fuel n ts = (case parse_fuel n MSum ts of Some (PExpr e r) \<Rightarrow> Some (e, r) | _ \<Rightarrow> None)"

definition parse_sum_tail_fuel :: "nat \<Rightarrow> ast_expr \<Rightarrow> v3_tok list \<Rightarrow> (ast_expr \<times> v3_tok list) option" where
  "parse_sum_tail_fuel n acc ts = (case parse_fuel n (MSumTail acc) ts of Some (PExpr e r) \<Rightarrow> Some (e, r) | _ \<Rightarrow> None)"

definition parse_product_fuel :: "nat \<Rightarrow> v3_tok list \<Rightarrow> (ast_expr \<times> v3_tok list) option" where
  "parse_product_fuel n ts = (case parse_fuel n MProd ts of Some (PExpr e r) \<Rightarrow> Some (e, r) | _ \<Rightarrow> None)"

definition parse_prod_tail_fuel :: "nat \<Rightarrow> ast_expr \<Rightarrow> v3_tok list \<Rightarrow> (ast_expr \<times> v3_tok list) option" where
  "parse_prod_tail_fuel n acc ts = (case parse_fuel n (MProdTail acc) ts of Some (PExpr e r) \<Rightarrow> Some (e, r) | _ \<Rightarrow> None)"

definition parse_atom_fuel :: "nat \<Rightarrow> v3_tok list \<Rightarrow> (ast_expr \<times> v3_tok list) option" where
  "parse_atom_fuel n ts = (case parse_fuel n MAtom ts of Some (PExpr e r) \<Rightarrow> Some (e, r) | _ \<Rightarrow> None)"

definition parse_vec_tail_fuel :: "nat \<Rightarrow> v3_tok list \<Rightarrow> (ast_expr list \<times> v3_tok list) option" where
  "parse_vec_tail_fuel n ts = (case parse_fuel n MVecTail ts of Some (PExprs es r) \<Rightarrow> Some (es, r) | _ \<Rightarrow> None)"

definition parse_expr :: "v3_tok list \<Rightarrow> (ast_expr \<times> v3_tok list) option" where
  "parse_expr ts = parse_sum_fuel (4 * length ts + 4) ts"

definition parse_stmt :: "v3_tok list \<Rightarrow> (ast_stmt \<times> v3_tok list) option" where
  "parse_stmt ts =
    (case ts of
       TIdent x # TEq # ts' \<Rightarrow>
         (case parse_expr ts' of
            Some (e, TSemi # ts'') \<Rightarrow> Some (ASAssign x e, ts'')
          | _ \<Rightarrow> None)
     | TIdent x # TPlusEq # ts' \<Rightarrow>
         (case parse_expr ts' of
            Some (e, TSemi # ts'') \<Rightarrow> Some (ASUpdate x Add e, ts'')
          | _ \<Rightarrow> None)
     | TIdent x # TMinusEq # ts' \<Rightarrow>
         (case parse_expr ts' of
            Some (e, TSemi # ts'') \<Rightarrow> Some (ASUpdate x Sub e, ts'')
          | _ \<Rightarrow> None)
     | TIdent x # TMulEq # ts' \<Rightarrow>
         (case parse_expr ts' of
            Some (e, TSemi # ts'') \<Rightarrow> Some (ASUpdate x Mul e, ts'')
          | _ \<Rightarrow> None)
     | TIdent x # TDivEq # ts' \<Rightarrow>
         (case parse_expr ts' of
            Some (e, TSemi # ts'') \<Rightarrow> Some (ASUpdate x Div e, ts'')
          | _ \<Rightarrow> None)
     | _ \<Rightarrow>
         (case parse_expr ts of
            Some (e, TSemi # ts') \<Rightarrow> Some (ASExpr e, ts')
          | _ \<Rightarrow> None))"

fun parse_stmts_fuel :: "nat \<Rightarrow> v3_tok list \<Rightarrow> (ast_stmt list \<times> v3_tok list) option" where
  "parse_stmts_fuel 0 _ = None"
| "parse_stmts_fuel (Suc n) ts =
    (case ts of
       [] \<Rightarrow> None
     | TKwReturn # _ \<Rightarrow> Some ([], ts)
     | _ \<Rightarrow>
         (case parse_stmt ts of
            None \<Rightarrow> None
          | Some (s, ts') \<Rightarrow>
              (case parse_stmts_fuel n ts' of
                 None \<Rightarrow> None
               | Some (ss, ts'') \<Rightarrow> Some (s # ss, ts''))))"

definition parse_tokens :: "v3_tok list \<Rightarrow> ast_prog option" where
  "parse_tokens ts =
    (case parse_stmts_fuel (Suc (length ts)) ts of
       Some (ss, TKwReturn # ts1) \<Rightarrow>
         (case parse_expr ts1 of
            Some (e, [TSemi]) \<Rightarrow> Some (AProg ss e)
          | _ \<Rightarrow> None)
     | _ \<Rightarrow> None)"

definition parse_src :: "string \<Rightarrow> ast_prog option" where
  "parse_src s =
    (case lex_v3 s of
       None \<Rightarrow> None
     | Some ts \<Rightarrow> parse_tokens ts)"

section \<open>Canonical Printer and Syntactic Well-Formedness\<close>

fun strip_div :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "strip_div 0 _ d = (0, d)"
| "strip_div (Suc fuel) p d =
    (if p > 1 \<and> d > 0 \<and> d mod p = 0
     then let (c, d') = strip_div fuel p (d div p) in (Suc c, d')
     else (0, d))"

definition rat_to_dec_parts :: "rat \<Rightarrow> (bool \<times> nat \<times> nat) option" where
  "rat_to_dec_parts r =
    (let (n, d) = quotient_of r;
         dn = nat d;
         (a, d1) = strip_div dn 2 dn;
         (b, d2) = strip_div d1 5 d1
     in if d > 0 \<and> d2 = 1 then
          let k = max a b;
              m = nat \<bar>n\<bar> * (2 ^ (k - a)) * (5 ^ (k - b))
          in Some (n < 0, m, k)
        else None)"

definition is_decimal_rat :: "rat \<Rightarrow> bool" where
  "is_decimal_rat r \<longleftrightarrow> (rat_to_dec_parts r \<noteq> None)"

definition print_pos_decimal :: "nat \<Rightarrow> nat \<Rightarrow> string" where
  "print_pos_decimal m k =
    (if k = 0 then nat_to_str m
     else let ds = nat_to_str m;
              padded = (if length ds \<le> k then replicate (k + 1 - length ds) (CHR ''0'') @ ds else ds);
              split = length padded - k
          in take split padded @ [CHR ''.''] @ drop split padded)"

definition print_rat :: "rat \<Rightarrow> string" where
  "print_rat r =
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
| "wf_ast_expr (ADistIndep e) = wf_ast_expr e"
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

fun join_sep :: "'a list \<Rightarrow> 'a list list \<Rightarrow> 'a list" where
  "join_sep _ [] = []"
| "join_sep _ [s] = s"
| "join_sep sep (s # ss) = s @ sep @ join_sep sep ss"

fun print_expr_prec :: "nat \<Rightarrow> ast_expr \<Rightarrow> string" where
  "print_expr_prec _ (AEReal r) = print_rat r"
| "print_expr_prec _ (AEVar x) = x"
| "print_expr_prec _ (AEDist k) = k"
| "print_expr_prec _ (ADistIndep e) = ''<'' @ print_expr_prec 0 e @ ''>''"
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
| "print_src (AProg ss e) = join_sep [ch_nl] (map print_stmt ss) @ [ch_nl] @ ''return '' @ print_expr e @ '';''"

end
