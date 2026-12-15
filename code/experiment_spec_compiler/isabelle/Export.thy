theory Export
  imports Elaborate SourceSyntaxProofs MLIRSyntaxProofs "HOL-Library.Code_Target_Numeral"
begin

section \<open>Code Equations for Code_Target_Numeral\<close>

lemma nat_to_digits_rev_code[code]:
  "nat_to_digits_rev fuel n =
     (if fuel = 0 then []
      else if n < 10 then [digit_to_char n]
      else digit_to_char (n mod 10) # nat_to_digits_rev (fuel - 1) (n div 10))"
  by (cases fuel) simp_all

lemma skip_ws_comments_aux_code[code]:
  "skip_ws_comments_aux n s =
     (if n = 0 then s
      else case s of
             [] \<Rightarrow> []
           | [c] \<Rightarrow> (if is_ascii_ws c then [] else [c])
           | c1 # c2 # cs \<Rightarrow>
               (if is_ascii_ws c1 then skip_ws_comments_aux (n - 1) (c2 # cs)
                else if c1 = CHR ''/'' \<and> c2 = CHR ''/'' then
                  skip_ws_comments_aux (n - 1) (dropWhile (\<lambda>c. c \<noteq> ch_nl) cs)
                else c1 # c2 # cs))"
  by (cases n) (auto split: list.splits)

lemma lex_v3_aux_code[code]:
  "lex_v3_aux n s =
     (if n = 0 then (if skip_ws_comments s = [] then Some [] else None)
      else case skip_ws_comments s of
             [] \<Rightarrow> Some []
           | s' \<Rightarrow> (case lex_one s' of
                      None \<Rightarrow> None
                    | Some (tok, rem) \<Rightarrow> map_option (Cons tok) (lex_v3_aux (n - 1) rem)))"
  by (cases n) (auto split: list.splits option.splits)

lemma parse_fuel_code[code]:
  "parse_fuel n m ts =
     (if n = 0 then None
      else let k = n - 1 in
        (case m of
           MSum \<Rightarrow>
             (case parse_fuel k MProd ts of
                Some (PExpr e1 ts1) \<Rightarrow> parse_fuel k (MSumTail e1) ts1
              | _ \<Rightarrow> None)
         | MSumTail acc \<Rightarrow>
             (case ts of
                TPlus # ts' \<Rightarrow>
                  (case parse_fuel k MProd ts' of
                     Some (PExpr e2 ts1) \<Rightarrow> parse_fuel k (MSumTail (AEOp Add acc e2)) ts1
                   | _ \<Rightarrow> None)
              | TMinus # ts' \<Rightarrow>
                  (case parse_fuel k MProd ts' of
                     Some (PExpr e2 ts1) \<Rightarrow> parse_fuel k (MSumTail (AEOp Sub acc e2)) ts1
                   | _ \<Rightarrow> None)
              | _ \<Rightarrow> Some (PExpr acc ts))
         | MProd \<Rightarrow>
             (case parse_fuel k MAtom ts of
                Some (PExpr e1 ts1) \<Rightarrow> parse_fuel k (MProdTail e1) ts1
              | _ \<Rightarrow> None)
         | MProdTail acc \<Rightarrow>
             (case ts of
                TMul # ts' \<Rightarrow>
                  (case parse_fuel k MAtom ts' of
                     Some (PExpr e2 ts1) \<Rightarrow> parse_fuel k (MProdTail (AEOp Mul acc e2)) ts1
                   | _ \<Rightarrow> None)
              | TDiv # ts' \<Rightarrow>
                  (case parse_fuel k MAtom ts' of
                     Some (PExpr e2 ts1) \<Rightarrow> parse_fuel k (MProdTail (AEOp Div acc e2)) ts1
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
                  (if a < b then Some (PExpr (AEDist (SourceSyntax.print_int a @ ''..'' @ SourceSyntax.print_int b)) ts') else None)
              | TKwDist # ts' \<Rightarrow>
                  (case ts' of
                     TLParen # ts'' \<Rightarrow>
                       (case parse_fuel k MSum ts'' of
                          Some (PExpr e (TRParen # ts''')) \<Rightarrow> Some (PExpr (ADistIndep e) ts''')
                        | _ \<Rightarrow> None)
                   | _ \<Rightarrow> None)
              | TLBrack # ts' \<Rightarrow>
                  (case parse_fuel k MSum ts' of
                     Some (PExpr e0 ts1) \<Rightarrow>
                       (case parse_fuel k MVecTail ts1 of
                          Some (PExprs es ts2) \<Rightarrow> Some (PExpr (AEVec (e0 # es)) ts2)
                        | _ \<Rightarrow> None)
                   | _ \<Rightarrow> None)
              | TIdent x # ts' \<Rightarrow> Some (PExpr (AEVar x) ts')
              | TLParen # ts' \<Rightarrow>
                  (case parse_fuel k MSum ts' of
                     Some (PExpr e (TRParen # ts'')) \<Rightarrow> Some (PExpr e ts'')
                   | _ \<Rightarrow> None)
              | _ \<Rightarrow> None)
         | MVecTail \<Rightarrow>
             (case ts of
                TComma # ts' \<Rightarrow>
                  (case parse_fuel k MSum ts' of
                     Some (PExpr e ts1) \<Rightarrow>
                       (case parse_fuel k MVecTail ts1 of
                          Some (PExprs es ts2) \<Rightarrow> Some (PExprs (e # es) ts2)
                        | _ \<Rightarrow> None)
                   | _ \<Rightarrow> None)
              | TRBrack # ts' \<Rightarrow> Some (PExprs [] ts')
              | _ \<Rightarrow> None)))"
  by (cases n) (simp_all add: Let_def)

lemma parse_stmts_fuel_code[code]:
  "parse_stmts_fuel n ts =
     (if n = 0 then None
      else case ts of
             [] \<Rightarrow> None
           | TKwReturn # _ \<Rightarrow> Some ([], ts)
           | _ \<Rightarrow>
               (case parse_stmt ts of
                  None \<Rightarrow> None
                | Some (s, ts') \<Rightarrow>
                    (case parse_stmts_fuel (n - 1) ts' of
                       None \<Rightarrow> None
                     | Some (ss, ts'') \<Rightarrow> Some (s # ss, ts''))))"
  by (cases n) (auto split: list.splits v3_tok.splits option.splits)

lemma strip_div_code[code]:
  "strip_div fuel p d =
     (if fuel = 0 then (0, d)
      else if p > 1 \<and> d > 0 \<and> d mod p = 0
           then let (c, d') = strip_div (fuel - 1) p (d div p) in (Suc c, d')
           else (0, d))"
  by (cases fuel) simp_all

lemma lex_mlir_aux_code[code]:
  "lex_mlir_aux n s =
     (case s of
        [] \<Rightarrow> Some []
      | c # cs \<Rightarrow>
          if n = 0 then None
          else let k = n - 1 in
            (if is_ws_char c then lex_mlir_aux k cs
             else if c = CHR ''/'' then
               (case cs of
                  c2 # cs' \<Rightarrow>
                    if c2 = CHR ''/'' then
                      lex_mlir_aux k (snd (take_while (\<lambda>x. x \<noteq> nl_ch) cs'))
                    else None
                | [] \<Rightarrow> None)
             else if is_punct_char c then map_option (Cons (MTPunct c)) (lex_mlir_aux k cs)
             else if c = CHR ''-'' then
               (case cs of
                  c2 # cs' \<Rightarrow>
                    if c2 = CHR ''>'' then map_option (Cons MTArrow) (lex_mlir_aux k cs')
                    else map_option (Cons MTMinus) (lex_mlir_aux k cs)
                | [] \<Rightarrow> map_option (Cons MTMinus) (lex_mlir_aux k []))
             else if c = CHR ''%'' then
               (let (name, rest) = take_while is_ssa_char cs in
                if name = [] then None
                else map_option (Cons (MTSSA name)) (lex_mlir_aux k rest))
             else if c = quote_ch then
               (case lex_string_body cs of
                  None \<Rightarrow> None
                | Some (str, rest) \<Rightarrow> map_option (Cons (MTString str)) (lex_mlir_aux k rest))
             else if is_digit_char c then
               (let (ds, rest) = take_while is_digit_char cs in
                map_option (Cons (MTNat (MLIRSyntax.nat_of_digits (c # ds)))) (lex_mlir_aux k rest))
             else if MLIRSyntax.is_ident_start c then
               (let (xs, rest) = take_while is_ident_char cs in
                map_option (Cons (MTIdent (c # xs))) (lex_mlir_aux k rest))
             else None))"
  by (cases n; cases s) (simp_all add: Let_def)

lemma parse_scalar_tys_tail_aux_code[code]:
  "parse_scalar_tys_tail_aux n toks =
     (case toks of
        MTPunct c # rest \<Rightarrow>
          if n = 0 then (if c = CHR ''>'' then Some ([], rest) else None)
          else if c = CHR ''>'' then Some ([], rest)
          else if c = CHR '','' then
            (case MLIRSyntax.parse_scalar_ty rest of
               Some (st, rest') \<Rightarrow>
                 map_option (\<lambda>(ts, r). (st # ts, r)) (parse_scalar_tys_tail_aux (n - 1) rest')
             | None \<Rightarrow> None)
          else None
      | _ \<Rightarrow> None)"
  by (cases n; cases toks) (auto split: mlir_tok.splits option.splits)

lemma parse_ty_list_tail_aux_code[code]:
  "parse_ty_list_tail_aux n toks =
     (case toks of
        MTPunct c # rest \<Rightarrow>
          if n = 0 then (if c = CHR '')'' then Some ([], rest) else None)
          else if c = CHR '')'' then Some ([], rest)
          else if c = CHR '','' then
            (case MLIRSyntax.parse_ty rest of
               Some (t, rest') \<Rightarrow>
                 map_option (\<lambda>(ts, r). (t # ts, r)) (parse_ty_list_tail_aux (n - 1) rest')
             | None \<Rightarrow> None)
          else None
      | _ \<Rightarrow> None)"
  by (cases n; cases toks) (auto split: mlir_tok.splits option.splits)

lemma parse_mlir_ops_aux_code[code]:
  "parse_mlir_ops_aux n toks =
     (case toks of
        [] \<Rightarrow> None
      | tok # rest \<Rightarrow>
          if n = 0 then
            (case tok of
               MTString s \<Rightarrow> if s = ''vdist.return'' then Some ([], tok # rest) else None
             | _ \<Rightarrow> None)
          else
            (case tok of
               MTString s \<Rightarrow>
                 if s = ''vdist.return'' then Some ([], tok # rest)
                 else (case parse_mlir_op (tok # rest) of
                         Some (op, r') \<Rightarrow>
                           map_option (\<lambda>(ops, r''). (op # ops, r'')) (parse_mlir_ops_aux (n - 1) r')
                       | None \<Rightarrow> None)
             | _ \<Rightarrow>
                 (case parse_mlir_op (tok # rest) of
                    Some (op, r') \<Rightarrow>
                      map_option (\<lambda>(ops, r''). (op # ops, r'')) (parse_mlir_ops_aux (n - 1) r')
                  | None \<Rightarrow> None)))"
  by (cases n; cases toks) (auto split: mlir_tok.splits option.splits)

section \<open>SML Code Generation for Raw-Text Spec Compiler & Validator CLI\<close>

export_code
  compile_pre_text certify_raw_text roundtrip_mlir_text roundtrip_src_text
  CliOk CliErr CertOk CertReject CertParseErr
  in SML module_name SpecValidator file_prefix "spec_validator"

end
