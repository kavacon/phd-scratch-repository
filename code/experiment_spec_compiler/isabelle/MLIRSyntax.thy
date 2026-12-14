theory MLIRSyntax
  imports DistIR
begin

section \<open>Character Helpers and String Escaping\<close>

definition quote_ch :: char where
  "quote_ch = char_of (34 :: nat)"

definition bslash_ch :: char where
  "bslash_ch = char_of (92 :: nat)"

definition tab_ch :: char where
  "tab_ch = char_of (9 :: nat)"

definition nl_ch :: char where
  "nl_ch = char_of (10 :: nat)"

definition cr_ch :: char where
  "cr_ch = char_of (13 :: nat)"

definition is_ws_char :: "char \<Rightarrow> bool" where
  "is_ws_char c \<longleftrightarrow> c = CHR '' '' \<or> c = tab_ch \<or> c = nl_ch \<or> c = cr_ch"

definition is_digit_char :: "char \<Rightarrow> bool" where
  "is_digit_char c \<longleftrightarrow> 48 \<le> (of_char c :: nat) \<and> (of_char c :: nat) \<le> 57"

definition is_alpha_char :: "char \<Rightarrow> bool" where
  "is_alpha_char c \<longleftrightarrow>
     (65 \<le> (of_char c :: nat) \<and> (of_char c :: nat) \<le> 90) \<or>
     (97 \<le> (of_char c :: nat) \<and> (of_char c :: nat) \<le> 122)"

definition is_ssa_char :: "char \<Rightarrow> bool" where
  "is_ssa_char c \<longleftrightarrow> is_alpha_char c \<or> is_digit_char c \<or> c = CHR ''_''"

definition is_ident_start :: "char \<Rightarrow> bool" where
  "is_ident_start c \<longleftrightarrow> is_alpha_char c \<or> c = CHR ''_''"

definition is_ident_char :: "char \<Rightarrow> bool" where
  "is_ident_char c \<longleftrightarrow> is_alpha_char c \<or> is_digit_char c \<or> c = CHR ''_'' \<or> c = CHR ''.''"

definition is_printable_ascii :: "char \<Rightarrow> bool" where
  "is_printable_ascii c \<longleftrightarrow> 32 \<le> (of_char c :: nat) \<and> (of_char c :: nat) \<le> 126"

definition digit_val :: "char \<Rightarrow> nat" where
  "digit_val c = of_char c - 48"

definition digit_char :: "nat \<Rightarrow> char" where
  "digit_char d = char_of (48 + d)"

definition hex_val :: "char \<Rightarrow> nat option" where
  "hex_val c =
     (let n = (of_char c :: nat) in
      if 48 \<le> n \<and> n \<le> 57 then Some (n - 48)
      else if 65 \<le> n \<and> n \<le> 70 then Some (n - 55)
      else if 97 \<le> n \<and> n \<le> 102 then Some (n - 87)
      else None)"

definition hex_char :: "nat \<Rightarrow> char" where
  "hex_char d = (if d < 10 then char_of (48 + d) else char_of (87 + d))"

definition escape_mlir_char :: "char \<Rightarrow> string" where
  "escape_mlir_char c =
     (if c = quote_ch then [bslash_ch, quote_ch]
      else if c = bslash_ch then [bslash_ch, bslash_ch]
      else if c = nl_ch then [bslash_ch, CHR ''n'']
      else if c = tab_ch then [bslash_ch, CHR ''t'']
      else if c = cr_ch then [bslash_ch, CHR ''r'']
      else if is_printable_ascii c then [c]
      else [bslash_ch, hex_char ((of_char c :: nat) div 16), hex_char ((of_char c :: nat) mod 16)])"

definition escape_mlir_str :: "string \<Rightarrow> string" where
  "escape_mlir_str s = concat (map escape_mlir_char s)"

definition quote_mlir_str :: "string \<Rightarrow> string" where
  "quote_mlir_str s = quote_ch # escape_mlir_str s @ [quote_ch]"

section \<open>Integer Formatting and Parsing\<close>

definition nat_of_digits :: "string \<Rightarrow> nat" where
  "nat_of_digits ds = foldl (\<lambda>acc c. acc * 10 + digit_val c) 0 ds"

function print_nat_pos :: "nat \<Rightarrow> string" where
  "print_nat_pos n =
     (if n = 0 then ''''
      else print_nat_pos (n div 10) @ [digit_char (n mod 10)])"
  by pat_completeness auto
termination by (relation "measure id") auto

definition print_nat :: "nat \<Rightarrow> string" where
  "print_nat n = (if n = 0 then ''0'' else print_nat_pos n)"

definition print_int :: "int \<Rightarrow> string" where
  "print_int i =
     (if i < 0 then CHR ''-'' # print_nat (nat (- i)) else print_nat (nat i))"

section \<open>Generic MLIR Lexer\<close>

definition is_punct_char :: "char \<Rightarrow> bool" where
  "is_punct_char c \<longleftrightarrow>
     c = CHR ''('' \<or> c = CHR '')'' \<or> c = CHR ''{'' \<or> c = CHR ''}'' \<or>
     c = CHR ''<'' \<or> c = CHR ''>'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or>
     c = CHR ''='' \<or> c = CHR ''!'' \<or> c = CHR ''#''"

datatype mlir_tok =
  MTPunct char
| MTArrow
| MTSSA string
| MTIdent string
| MTString string
| MTNat nat

abbreviation MTLParen :: mlir_tok where "MTLParen \<equiv> MTPunct (CHR ''('')"
abbreviation MTRParen :: mlir_tok where "MTRParen \<equiv> MTPunct (CHR '')'')"
abbreviation MTLBrace :: mlir_tok where "MTLBrace \<equiv> MTPunct (CHR ''{'')"
abbreviation MTRBrace :: mlir_tok where "MTRBrace \<equiv> MTPunct (CHR ''}'')"
abbreviation MTLAngle :: mlir_tok where "MTLAngle \<equiv> MTPunct (CHR ''<'')"
abbreviation MTRAngle :: mlir_tok where "MTRAngle \<equiv> MTPunct (CHR ''>'')"
abbreviation MTComma :: mlir_tok where "MTComma \<equiv> MTPunct (CHR '','')"
abbreviation MTColon :: mlir_tok where "MTColon \<equiv> MTPunct (CHR '':'')"
abbreviation MTEq :: mlir_tok where "MTEq \<equiv> MTPunct (CHR ''='')"
abbreviation MTMinus :: mlir_tok where "MTMinus \<equiv> MTPunct (CHR ''-'')"
abbreviation MTBang :: mlir_tok where "MTBang \<equiv> MTPunct (CHR ''!'')"
abbreviation MTHash :: mlir_tok where "MTHash \<equiv> MTPunct (CHR ''#'')"

fun take_while :: "(char \<Rightarrow> bool) \<Rightarrow> string \<Rightarrow> string \<times> string" where
  "take_while P [] = ([], [])"
| "take_while P (c # cs) =
     (if P c then let (xs, rest) = take_while P cs in (c # xs, rest)
      else ([], c # cs))"

fun lex_string_body :: "string \<Rightarrow> (string \<times> string) option" where
  "lex_string_body [] = None"
| "lex_string_body (c # cs) =
     (if c = quote_ch then Some ([], cs)
      else if c = bslash_ch then
        (case cs of
           [] \<Rightarrow> None
         | e # cs' \<Rightarrow>
             if e = quote_ch then map_option (\<lambda>(s, r). (quote_ch # s, r)) (lex_string_body cs')
             else if e = bslash_ch then map_option (\<lambda>(s, r). (bslash_ch # s, r)) (lex_string_body cs')
             else if e = CHR ''n'' then map_option (\<lambda>(s, r). (nl_ch # s, r)) (lex_string_body cs')
             else if e = CHR ''t'' then map_option (\<lambda>(s, r). (tab_ch # s, r)) (lex_string_body cs')
             else if e = CHR ''r'' then map_option (\<lambda>(s, r). (cr_ch # s, r)) (lex_string_body cs')
             else (case cs' of
                     e2 # cs'' \<Rightarrow>
                       (case (hex_val e, hex_val e2) of
                          (Some h1, Some h2) \<Rightarrow>
                            map_option (\<lambda>(s, r). (char_of (h1 * 16 + h2) # s, r)) (lex_string_body cs'')
                        | _ \<Rightarrow> None)
                   | [] \<Rightarrow> None))
      else if is_printable_ascii c then
        map_option (\<lambda>(s, r). (c # s, r)) (lex_string_body cs)
      else None)"

fun lex_mlir_aux :: "nat \<Rightarrow> string \<Rightarrow> mlir_tok list option" where
  "lex_mlir_aux _ [] = Some []"
| "lex_mlir_aux 0 (_ # _) = None"
| "lex_mlir_aux (Suc n) (c # cs) =
     (if is_ws_char c then lex_mlir_aux n cs
      else if c = CHR ''/'' then
        (case cs of
           c2 # cs' \<Rightarrow>
             if c2 = CHR ''/'' then
               lex_mlir_aux n (snd (take_while (\<lambda>x. x \<noteq> nl_ch) cs'))
             else None
         | [] \<Rightarrow> None)
      else if is_punct_char c then map_option (Cons (MTPunct c)) (lex_mlir_aux n cs)
      else if c = CHR ''-'' then
        (case cs of
           c2 # cs' \<Rightarrow>
             if c2 = CHR ''>'' then map_option (Cons MTArrow) (lex_mlir_aux n cs')
             else map_option (Cons MTMinus) (lex_mlir_aux n cs)
         | [] \<Rightarrow> map_option (Cons MTMinus) (lex_mlir_aux n []))
      else if c = CHR ''%'' then
        (let (name, rest) = take_while is_ssa_char cs in
         if name = [] then None
         else map_option (Cons (MTSSA name)) (lex_mlir_aux n rest))
      else if c = quote_ch then
        (case lex_string_body cs of
           None \<Rightarrow> None
         | Some (s, rest) \<Rightarrow> map_option (Cons (MTString s)) (lex_mlir_aux n rest))
      else if is_digit_char c then
        (let (ds, rest) = take_while is_digit_char cs in
         map_option (Cons (MTNat (nat_of_digits (c # ds)))) (lex_mlir_aux n rest))
      else if is_ident_start c then
        (let (xs, rest) = take_while is_ident_char cs in
         map_option (Cons (MTIdent (c # xs))) (lex_mlir_aux n rest))
      else None)"

definition lex_mlir :: "string \<Rightarrow> mlir_tok list option" where
  "lex_mlir s = lex_mlir_aux (length s) s"

section \<open>Generic MLIR Parser\<close>

fun parse_scalar_ty :: "mlir_tok list \<Rightarrow> (scalar_ty \<times> mlir_tok list) option" where
  "parse_scalar_ty (MTBang # MTIdent s # rest) =
     (if s = ''vdist.real'' then Some (TReal, rest)
      else if s = ''vdist.dist'' then
        (case rest of
           MTLAngle # MTBang # MTIdent s2 # MTRAngle # rest2 \<Rightarrow>
             if s2 = ''vdist.real'' then Some (TDist, rest2) else None
         | _ \<Rightarrow> None)
      else None)"
| "parse_scalar_ty _ = None"

fun parse_scalar_tys_tail :: "mlir_tok list \<Rightarrow> (scalar_ty list \<times> mlir_tok list) option" where
  "parse_scalar_tys_tail (MTRAngle # rest) = Some ([], rest)"
| "parse_scalar_tys_tail (MTComma # MTBang # MTIdent s # rest) =
     (if s = ''vdist.real'' then
        map_option (\<lambda>(ts, r). (TReal # ts, r)) (parse_scalar_tys_tail rest)
      else if s = ''vdist.dist'' then
        (case rest of
           MTLAngle # MTBang # MTIdent s2 # MTRAngle # rest2 \<Rightarrow>
             if s2 = ''vdist.real'' then
               map_option (\<lambda>(ts, r). (TDist # ts, r)) (parse_scalar_tys_tail rest2)
             else None
         | _ \<Rightarrow> None)
      else None)"
| "parse_scalar_tys_tail _ = None"

definition parse_ty :: "mlir_tok list \<Rightarrow> (ty \<times> mlir_tok list) option" where
  "parse_ty toks =
     (case toks of
        MTBang # MTIdent s # MTLAngle # rest \<Rightarrow>
          if s = ''vdist.vec'' then
            (case parse_scalar_ty rest of
               Some (t, rest') \<Rightarrow>
                 map_option (\<lambda>(ts, r). (TVec (t # ts), r)) (parse_scalar_tys_tail rest')
             | None \<Rightarrow> None)
          else map_option (\<lambda>(st, r). (TScalar st, r)) (parse_scalar_ty toks)
      | _ \<Rightarrow> map_option (\<lambda>(st, r). (TScalar st, r)) (parse_scalar_ty toks))"

definition parse_memref_ty :: "mlir_tok list \<Rightarrow> (ty \<times> mlir_tok list) option" where
  "parse_memref_ty toks =
     (case toks of
        MTIdent s # MTLAngle # rest \<Rightarrow>
          if s = ''memref'' then
            (case parse_ty rest of
               Some (t, MTRAngle # rest') \<Rightarrow> Some (t, rest')
             | _ \<Rightarrow> None)
          else None
      | _ \<Rightarrow> None)"

fun parse_ssa_list_tail :: "mlir_tok list \<Rightarrow> (ssa list \<times> mlir_tok list) option" where
  "parse_ssa_list_tail (MTRParen # rest) = Some ([], rest)"
| "parse_ssa_list_tail (MTComma # MTSSA s # rest) =
     map_option (\<lambda>(ss, r). (s # ss, r)) (parse_ssa_list_tail rest)"
| "parse_ssa_list_tail _ = None"

fun parse_ssa_list :: "mlir_tok list \<Rightarrow> (ssa list \<times> mlir_tok list) option" where
  "parse_ssa_list (MTSSA s # rest) =
     map_option (\<lambda>(ss, r). (s # ss, r)) (parse_ssa_list_tail rest)"
| "parse_ssa_list _ = None"

fun parse_ty_list_tail_aux :: "nat \<Rightarrow> mlir_tok list \<Rightarrow> (ty list \<times> mlir_tok list) option" where
  "parse_ty_list_tail_aux _ (MTRParen # rest) = Some ([], rest)"
| "parse_ty_list_tail_aux 0 _ = None"
| "parse_ty_list_tail_aux (Suc n) (MTComma # rest) =
     (case parse_ty rest of
        Some (t, rest') \<Rightarrow>
          map_option (\<lambda>(ts, r). (t # ts, r)) (parse_ty_list_tail_aux n rest')
      | None \<Rightarrow> None)"
| "parse_ty_list_tail_aux _ _ = None"

definition parse_ty_list :: "mlir_tok list \<Rightarrow> (ty list \<times> mlir_tok list) option" where
  "parse_ty_list toks =
     (case parse_ty toks of
        Some (t, rest) \<Rightarrow>
          map_option (\<lambda>(ts, r). (t # ts, r)) (parse_ty_list_tail_aux (length rest) rest)
      | None \<Rightarrow> None)"

fun parse_int_tok :: "mlir_tok list \<Rightarrow> (int \<times> mlir_tok list) option" where
  "parse_int_tok (MTNat n # rest) = Some (int n, rest)"
| "parse_int_tok (MTMinus # MTNat n # rest) = Some (- int n, rest)"
| "parse_int_tok _ = None"

definition parse_rat_attr :: "mlir_tok list \<Rightarrow> (rat \<times> mlir_tok list) option" where
  "parse_rat_attr toks =
     (case toks of
        MTHash # MTIdent s # MTLAngle # r1 \<Rightarrow>
          if s = ''vdist.rat'' then
            (case parse_int_tok r1 of
               Some (num, MTComma # r2) \<Rightarrow>
                 (case parse_int_tok r2 of
                    Some (den, MTRAngle # r3) \<Rightarrow>
                      if den > 0 then Some (Rat.Fract num den, r3) else None
                  | _ \<Rightarrow> None)
             | _ \<Rightarrow> None)
          else None
      | _ \<Rightarrow> None)"

definition parse_binop_name :: "string \<Rightarrow> binop option" where
  "parse_binop_name s =
     (if s = ''vdist.add'' then Some Add
      else if s = ''vdist.sub'' then Some Sub
      else if s = ''vdist.mul'' then Some Mul
      else if s = ''vdist.div'' then Some Div
      else None)"

definition parse_alloca_attrs :: "mlir_tok list \<Rightarrow> mlir_tok list option" where
  "parse_alloca_attrs toks =
     (case toks of
        MTLAngle # MTLBrace # MTIdent s1 # MTEq # MTIdent s2 # MTLAngle #
          MTIdent s3 # MTColon # MTNat 0 # MTComma # MTNat 0 # MTRAngle #
          MTRBrace # MTRAngle # rest \<Rightarrow>
          if s1 = ''operandSegmentSizes'' \<and> s2 = ''array'' \<and> s3 = ''i32'' then Some rest else None
      | _ \<Rightarrow> Some toks)"

definition parse_mlir_op :: "mlir_tok list \<Rightarrow> (ir_op \<times> mlir_tok list) option" where
  "parse_mlir_op toks =
     (case toks of
        MTString opname # MTLParen # MTSSA val # MTComma # MTSSA slot # MTRParen #
          MTColon # MTLParen # r1 \<Rightarrow>
          if opname = ''memref.store'' then
            (case parse_ty r1 of
               Some (val_ty, MTComma # r2) \<Rightarrow>
                 (case parse_memref_ty r2 of
                    Some (slot_ty, MTRParen # MTArrow # MTLParen # MTRParen # r3) \<Rightarrow>
                      if val_ty = slot_ty then Some (IRStore val slot, r3) else None
                  | _ \<Rightarrow> None)
             | _ \<Rightarrow> None)
          else None
      | MTSSA dst # MTEq # MTString opname # r0 \<Rightarrow>
          if opname = ''memref.alloca'' then
            (case r0 of
               MTLParen # MTRParen # r1 \<Rightarrow>
                 (case parse_alloca_attrs r1 of
                    Some (MTColon # MTLParen # MTRParen # MTArrow # r2) \<Rightarrow>
                      (case parse_memref_ty r2 of
                         Some (t, r3) \<Rightarrow> Some (IRAlloca dst t, r3)
                       | None \<Rightarrow> None)
                  | _ \<Rightarrow> None)
             | _ \<Rightarrow> None)
          else if opname = ''memref.load'' then
            (case r0 of
               MTLParen # MTSSA slot # MTRParen # MTColon # MTLParen # r1 \<Rightarrow>
                 (case parse_memref_ty r1 of
                    Some (slot_ty, MTRParen # MTArrow # r2) \<Rightarrow>
                      (case parse_ty r2 of
                         Some (res_ty, r3) \<Rightarrow>
                           if slot_ty = res_ty then Some (IRLoad dst slot res_ty, r3) else None
                       | None \<Rightarrow> None)
                  | _ \<Rightarrow> None)
             | _ \<Rightarrow> None)
          else if opname = ''vdist.const'' then
            (case r0 of
               MTLParen # MTRParen # MTLAngle # MTLBrace # MTIdent attr # MTEq # r1 \<Rightarrow>
                 if attr = ''value'' then
                   (case parse_rat_attr r1 of
                      Some (q, MTRBrace # MTRAngle # MTColon # MTLParen # MTRParen #
                               MTArrow # MTBang # MTIdent rty # r2) \<Rightarrow>
                        if rty = ''vdist.real'' then Some (IRConst dst q, r2) else None
                    | _ \<Rightarrow> None)
                 else None
             | _ \<Rightarrow> None)
          else if opname = ''vdist.dist'' then
            (case r0 of
               MTLParen # MTRParen # MTLAngle # MTLBrace # MTIdent attr # MTEq # MTString law #
                 MTRBrace # MTRAngle # MTColon # MTLParen # MTRParen # MTArrow #
                 MTBang # MTIdent s1 # MTLAngle # MTBang # MTIdent s2 # MTRAngle # r1 \<Rightarrow>
                 if attr = ''law'' \<and> s1 = ''vdist.dist'' \<and> s2 = ''vdist.real''
                 then Some (IRDist dst law, r1) else None
             | _ \<Rightarrow> None)
          else if opname = ''vdist.dot'' then
            (case r0 of
               MTLParen # MTSSA l # MTComma # MTSSA r # MTRParen # MTColon # MTLParen # r1 \<Rightarrow>
                 (case parse_ty r1 of
                    Some (_, MTComma # r2) \<Rightarrow>
                      (case parse_ty r2 of
                         Some (_, MTRParen # MTArrow # r3) \<Rightarrow>
                           (case parse_ty r3 of
                              Some (res_ty, r4) \<Rightarrow> Some (IRDot dst l r res_ty, r4)
                            | None \<Rightarrow> None)
                       | _ \<Rightarrow> None)
                  | _ \<Rightarrow> None)
             | _ \<Rightarrow> None)
          else if opname = ''vdist.vec'' then
            (case r0 of
               MTLParen # r1 \<Rightarrow>
                 (case parse_ssa_list r1 of
                    Some (elems, MTColon # MTLParen # r2) \<Rightarrow>
                      (case parse_ty_list r2 of
                         Some (elem_tys, MTArrow # r3) \<Rightarrow>
                           (case parse_ty r3 of
                              Some (res_ty, r4) \<Rightarrow>
                                if length elem_tys = length elems
                                then Some (IRVec dst elems res_ty, r4) else None
                            | None \<Rightarrow> None)
                       | _ \<Rightarrow> None)
                  | _ \<Rightarrow> None)
             | _ \<Rightarrow> None)
          else if opname = ''vdist.extract'' then
            (case r0 of
               MTLParen # MTSSA v # MTRParen # MTLAngle # MTLBrace # MTIdent attr # MTEq #
                 MTNat idx # MTColon # MTIdent ity # MTRBrace # MTRAngle #
                 MTColon # MTLParen # r1 \<Rightarrow>
                 if attr = ''index'' \<and> ity = ''i64'' then
                   (case parse_ty r1 of
                      Some (_, MTRParen # MTArrow # r2) \<Rightarrow>
                        (case parse_ty r2 of
                           Some (res_ty, r3) \<Rightarrow> Some (IRExtract dst v idx res_ty, r3)
                         | None \<Rightarrow> None)
                    | _ \<Rightarrow> None)
                 else None
             | _ \<Rightarrow> None)
          else if opname = ''vdist.instance'' then
            (case r0 of
               MTLParen # MTSSA x # MTRParen # MTColon # MTLParen #
                 MTBang # MTIdent a1 # MTLAngle # MTBang # MTIdent a2 # MTRAngle # MTRParen #
                 MTArrow # MTBang # MTIdent b1 # MTLAngle # MTBang # MTIdent b2 # MTRAngle # r1 \<Rightarrow>
                 if a1 = ''vdist.dist'' \<and> a2 = ''vdist.real'' \<and>
                    b1 = ''vdist.dist'' \<and> b2 = ''vdist.real''
                 then Some (IRInstance dst x, r1) else None
             | _ \<Rightarrow> None)
          else
            (case parse_binop_name opname of
               Some bop \<Rightarrow>
                 (case r0 of
                    MTLParen # MTSSA l # MTComma # MTSSA r # MTRParen # MTColon # MTLParen # r1 \<Rightarrow>
                      (case parse_ty r1 of
                         Some (_, MTComma # r2) \<Rightarrow>
                           (case parse_ty r2 of
                              Some (_, MTRParen # MTArrow # r3) \<Rightarrow>
                                (case parse_ty r3 of
                                   Some (res_ty, r4) \<Rightarrow> Some (IROp dst bop l r res_ty, r4)
                                 | None \<Rightarrow> None)
                            | _ \<Rightarrow> None)
                       | _ \<Rightarrow> None)
                  | _ \<Rightarrow> None)
             | None \<Rightarrow> None)
      | _ \<Rightarrow> None)"

fun parse_mlir_ops_aux :: "nat \<Rightarrow> mlir_tok list \<Rightarrow> (ir_op list \<times> mlir_tok list) option" where
  "parse_mlir_ops_aux _ [] = None"
| "parse_mlir_ops_aux 0 (MTString s # rest) =
     (if s = ''vdist.return'' then Some ([], MTString s # rest) else None)"
| "parse_mlir_ops_aux 0 _ = None"
| "parse_mlir_ops_aux (Suc m) (MTString s # rest) =
     (if s = ''vdist.return'' then Some ([], MTString s # rest)
      else (case parse_mlir_op (MTString s # rest) of
              Some (op, r') \<Rightarrow>
                map_option (\<lambda>(ops, r''). (op # ops, r'')) (parse_mlir_ops_aux m r')
            | None \<Rightarrow> None))"
| "parse_mlir_ops_aux (Suc m) toks =
     (case parse_mlir_op toks of
        Some (op, r') \<Rightarrow>
          map_option (\<lambda>(ops, r''). (op # ops, r'')) (parse_mlir_ops_aux m r')
      | None \<Rightarrow> None)"

definition parse_func_attrs :: "mlir_tok list \<Rightarrow> (ty \<times> mlir_tok list) option" where
  "parse_func_attrs toks =
     (case toks of
        MTLAngle # MTLBrace # MTIdent k1 # MTEq # MTLParen # MTRParen # MTArrow # r1 \<Rightarrow>
          if k1 = ''function_type'' then
            (case parse_ty r1 of
               Some (ret_ty, MTComma # MTIdent k2 # MTEq # MTString fname #
                             MTRBrace # MTRAngle # rest) \<Rightarrow>
                 if k2 = ''sym_name'' \<and> fname = ''main'' then Some (ret_ty, rest) else None
             | _ \<Rightarrow> None)
          else None
      | MTLAngle # MTLBrace # MTIdent k1 # MTEq # MTString fname # MTComma #
          MTIdent k2 # MTEq # MTLParen # MTRParen # MTArrow # r1 \<Rightarrow>
          if k1 = ''sym_name'' \<and> fname = ''main'' \<and> k2 = ''function_type'' then
            (case parse_ty r1 of
               Some (ret_ty, MTRBrace # MTRAngle # rest) \<Rightarrow> Some (ret_ty, rest)
             | _ \<Rightarrow> None)
          else None
      | _ \<Rightarrow> None)"

definition parse_mlir_toks :: "mlir_tok list \<Rightarrow> ir_prog option" where
  "parse_mlir_toks toks =
     (case toks of
        MTString m # MTLParen # MTRParen # MTLParen # MTLBrace #
          MTString f # MTLParen # MTRParen # r1 \<Rightarrow>
          if m = ''builtin.module'' \<and> f = ''func.func'' then
            (case parse_func_attrs r1 of
               Some (func_ret_ty, MTLParen # MTLBrace # r2) \<Rightarrow>
                 (case parse_mlir_ops_aux (length r2) r2 of
                    Some (ops, MTString ret_op # MTLParen # MTSSA ret_ssa # MTRParen #
                                 MTColon # MTLParen # r3) \<Rightarrow>
                      if ret_op = ''vdist.return'' then
                        (case parse_ty r3 of
                           Some (ret_ty,
                                 MTRParen # MTArrow # MTLParen # MTRParen #
                                 MTRBrace # MTRParen # MTColon # MTLParen # MTRParen # MTArrow # MTLParen # MTRParen #
                                 MTRBrace # MTRParen # MTColon # MTLParen # MTRParen # MTArrow # MTLParen # MTRParen # []) \<Rightarrow>
                             if func_ret_ty = ret_ty then Some (IRProg ops ret_ssa ret_ty) else None
                         | _ \<Rightarrow> None)
                      else None
                  | _ \<Rightarrow> None)
             | _ \<Rightarrow> None)
          else None
      | _ \<Rightarrow> None)"

definition parse_mlir :: "string \<Rightarrow> ir_prog option" where
  "parse_mlir s = Option.bind (lex_mlir s) parse_mlir_toks"

section \<open>Canonical Generic MLIR Printer\<close>

fun join_comma :: "string list \<Rightarrow> string" where
  "join_comma [] = ''''"
| "join_comma [s] = s"
| "join_comma (s # ss) = s @ '', '' @ join_comma ss"

fun print_scalar_ty :: "scalar_ty \<Rightarrow> string" where
  "print_scalar_ty TReal = ''!vdist.real''"
| "print_scalar_ty TDist = ''!vdist.dist<!vdist.real>''"

fun print_ty :: "ty \<Rightarrow> string" where
  "print_ty (TScalar st) = print_scalar_ty st"
| "print_ty (TVec sts) = ''!vdist.vec<'' @ join_comma (map print_scalar_ty sts) @ ''>''"

definition print_memref_ty :: "ty \<Rightarrow> string" where
  "print_memref_ty t = ''memref<'' @ print_ty t @ ''>''"

definition print_rat :: "rat \<Rightarrow> string" where
  "print_rat r =
     (let (n, d) = quotient_of r in
      ''#vdist.rat<'' @ print_int n @ '', '' @ print_int d @ ''>'')"

fun print_binop_name :: "binop \<Rightarrow> string" where
  "print_binop_name Add = ''vdist.add''"
| "print_binop_name Sub = ''vdist.sub''"
| "print_binop_name Mul = ''vdist.mul''"
| "print_binop_name Div = ''vdist.div''"

definition lookup_ty :: "(ssa \<Rightarrow> ty option) \<Rightarrow> ssa \<Rightarrow> ty" where
  "lookup_ty env x = (case env x of Some t \<Rightarrow> t | None \<Rightarrow> TScalar TReal)"

definition print_ir_op :: "(ssa \<Rightarrow> ty option) \<Rightarrow> (ssa \<Rightarrow> ty option) \<Rightarrow> ir_op \<Rightarrow> string" where
  "print_ir_op ssa_tys slot_tys op =
     (case op of
        IRAlloca dst t \<Rightarrow>
          ''%'' @ dst @ '' = '' @ quote_mlir_str ''memref.alloca'' @
          ''() <{operandSegmentSizes = array<i32: 0, 0>}> : () -> '' @ print_memref_ty t
      | IRStore val slot \<Rightarrow>
          quote_mlir_str ''memref.store'' @ ''(%'' @ val @ '', %'' @ slot @ '') : ('' @
          print_ty (lookup_ty ssa_tys val) @ '', '' @
          print_memref_ty (lookup_ty slot_tys slot) @ '') -> ()''
      | IRLoad dst slot t \<Rightarrow>
          ''%'' @ dst @ '' = '' @ quote_mlir_str ''memref.load'' @ ''(%'' @ slot @ '') : ('' @
          print_memref_ty t @ '') -> '' @ print_ty t
      | IRConst dst r \<Rightarrow>
          ''%'' @ dst @ '' = '' @ quote_mlir_str ''vdist.const'' @ ''() <{value = '' @
          print_rat r @ ''}> : () -> !vdist.real''
      | IRDist dst law \<Rightarrow>
          ''%'' @ dst @ '' = '' @ quote_mlir_str ''vdist.dist'' @ ''() <{law = '' @
          quote_mlir_str law @ ''}> : () -> !vdist.dist<!vdist.real>''
      | IROp dst bop l r res_t \<Rightarrow>
          ''%'' @ dst @ '' = '' @ quote_mlir_str (print_binop_name bop) @
          ''(%'' @ l @ '', %'' @ r @ '') : ('' @
          print_ty (lookup_ty ssa_tys l) @ '', '' @
          print_ty (lookup_ty ssa_tys r) @ '') -> '' @ print_ty res_t
      | IRDot dst l r res_t \<Rightarrow>
          ''%'' @ dst @ '' = '' @ quote_mlir_str ''vdist.dot'' @
          ''(%'' @ l @ '', %'' @ r @ '') : ('' @
          print_ty (lookup_ty ssa_tys l) @ '', '' @
          print_ty (lookup_ty ssa_tys r) @ '') -> '' @ print_ty res_t
      | IRVec dst elems res_t \<Rightarrow>
          ''%'' @ dst @ '' = '' @ quote_mlir_str ''vdist.vec'' @
          ''('' @ join_comma (map (\<lambda>e. ''%'' @ e) elems) @ '') : ('' @
          join_comma (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) elems) @ '') -> '' @
          print_ty res_t
      | IRExtract dst v idx res_t \<Rightarrow>
          ''%'' @ dst @ '' = '' @ quote_mlir_str ''vdist.extract'' @
          ''(%'' @ v @ '') <{index = '' @ print_nat idx @ '' : i64}> : ('' @
          print_ty (lookup_ty ssa_tys v) @ '') -> '' @ print_ty res_t
      | IRInstance dst x \<Rightarrow>
          ''%'' @ dst @ '' = '' @ quote_mlir_str ''vdist.instance'' @
          ''(%'' @ x @ '') : (!vdist.dist<!vdist.real>) -> !vdist.dist<!vdist.real>'')"

definition step_ir_tys ::
  "(ssa \<Rightarrow> ty option) \<times> (ssa \<Rightarrow> ty option) \<Rightarrow> ir_op \<Rightarrow> (ssa \<Rightarrow> ty option) \<times> (ssa \<Rightarrow> ty option)" where
  "step_ir_tys env op = (let (ssa_tys, slot_tys) = env in
     case op of
       IRAlloca dst t \<Rightarrow> (ssa_tys, slot_tys(dst \<mapsto> t))
     | IRStore _ _ \<Rightarrow> (ssa_tys, slot_tys)
     | IRLoad dst _ t \<Rightarrow> (ssa_tys(dst \<mapsto> t), slot_tys)
     | IRConst dst _ \<Rightarrow> (ssa_tys(dst \<mapsto> TScalar TReal), slot_tys)
     | IRDist dst _ \<Rightarrow> (ssa_tys(dst \<mapsto> TScalar TDist), slot_tys)
     | IROp dst _ _ _ res_t \<Rightarrow> (ssa_tys(dst \<mapsto> res_t), slot_tys)
     | IRDot dst _ _ res_t \<Rightarrow> (ssa_tys(dst \<mapsto> res_t), slot_tys)
     | IRVec dst _ res_t \<Rightarrow> (ssa_tys(dst \<mapsto> res_t), slot_tys)
     | IRExtract dst _ _ res_t \<Rightarrow> (ssa_tys(dst \<mapsto> res_t), slot_tys)
     | IRInstance dst _ \<Rightarrow> (ssa_tys(dst \<mapsto> TScalar TDist), slot_tys))"

fun print_ir_ops :: "(ssa \<Rightarrow> ty option) \<Rightarrow> (ssa \<Rightarrow> ty option) \<Rightarrow> ir_op list \<Rightarrow> string" where
  "print_ir_ops _ _ [] = ''''"
| "print_ir_ops ssa_tys slot_tys (op # ops) =
     (let (ssa_tys', slot_tys') = step_ir_tys (ssa_tys, slot_tys) op in
      ''    '' @ print_ir_op ssa_tys slot_tys op @ [nl_ch] @
      print_ir_ops ssa_tys' slot_tys' ops)"

definition print_mlir :: "ir_prog \<Rightarrow> string" where
  "print_mlir p =
     (case p of
        IRProg ops ret_ssa ret_ty \<Rightarrow>
          quote_mlir_str ''builtin.module'' @ ''() ({'' @ [nl_ch] @
          ''  '' @ quote_mlir_str ''func.func'' @ ''() <{function_type = () -> '' @
          print_ty ret_ty @ '', sym_name = '' @ quote_mlir_str ''main'' @ ''}> ({'' @ [nl_ch] @
          print_ir_ops Map.empty Map.empty ops @
          ''    '' @ quote_mlir_str ''vdist.return'' @ ''(%'' @ ret_ssa @ '') : ('' @
          print_ty ret_ty @ '') -> ()'' @ [nl_ch] @
          ''  }) : () -> ()'' @ [nl_ch] @
          ''}) : () -> ()'' @ [nl_ch])"

section \<open>IR Syntactic Well-Formedness\<close>

definition wf_ssa_name :: "ssa \<Rightarrow> bool" where
  "wf_ssa_name s \<longleftrightarrow> s \<noteq> [] \<and> (\<forall>c \<in> set s. is_ssa_char c)"

definition wf_ir_op_step ::
  "(ssa \<Rightarrow> ty option) \<times> (ssa \<Rightarrow> ty option) \<Rightarrow> ir_op \<Rightarrow>
   ((ssa \<Rightarrow> ty option) \<times> (ssa \<Rightarrow> ty option)) option" where
  "wf_ir_op_step env op = (let (ssa_tys, slot_tys) = env in
     case op of
       IRAlloca slot \<tau> \<Rightarrow>
         if wf_ssa_name slot \<and> slot \<notin> dom ssa_tys \<and> slot \<notin> dom slot_tys \<and> wf_ty \<tau>
         then Some (ssa_tys, slot_tys(slot \<mapsto> \<tau>))
         else None
     | IRStore val slot \<Rightarrow>
         (case (ssa_tys val, slot_tys slot) of
            (Some \<tau>1, Some \<tau>2) \<Rightarrow>
              if \<tau>1 = \<tau>2 then Some (ssa_tys, slot_tys) else None
          | _ \<Rightarrow> None)
     | IRLoad dst slot \<tau> \<Rightarrow>
         if wf_ssa_name dst \<and> dst \<notin> dom ssa_tys \<and> dst \<notin> dom slot_tys \<and> wf_ty \<tau>
         then (case slot_tys slot of
                 Some \<tau>' \<Rightarrow> if \<tau>' = \<tau> then Some (ssa_tys(dst \<mapsto> \<tau>), slot_tys) else None
               | None \<Rightarrow> None)
         else None
     | IRConst dst r \<Rightarrow>
         if wf_ssa_name dst \<and> dst \<notin> dom ssa_tys \<and> dst \<notin> dom slot_tys
         then Some (ssa_tys(dst \<mapsto> TScalar TReal), slot_tys)
         else None
     | IRDist dst law \<Rightarrow>
         if wf_ssa_name dst \<and> dst \<notin> dom ssa_tys \<and> dst \<notin> dom slot_tys
         then Some (ssa_tys(dst \<mapsto> TScalar TDist), slot_tys)
         else None
     | IROp dst bop l r res_\<tau> \<Rightarrow>
         if wf_ssa_name dst \<and> dst \<notin> dom ssa_tys \<and> dst \<notin> dom slot_tys \<and> wf_ty res_\<tau>
         then (case (ssa_tys l, ssa_tys r) of
                 (Some l\<tau>, Some r\<tau>) \<Rightarrow>
                   if \<not> (bop = Mul \<and> \<not> is_scalar_ty l\<tau> \<and> \<not> is_scalar_ty r\<tau>) \<and>
                      T_op bop l\<tau> r\<tau> = Some res_\<tau>
                   then Some (ssa_tys(dst \<mapsto> res_\<tau>), slot_tys)
                   else None
               | _ \<Rightarrow> None)
         else None
     | IRDot dst l r res_\<tau> \<Rightarrow>
         if wf_ssa_name dst \<and> dst \<notin> dom ssa_tys \<and> dst \<notin> dom slot_tys \<and> wf_ty res_\<tau>
         then (case (ssa_tys l, ssa_tys r) of
                 (Some (TVec ls), Some (TVec rs)) \<Rightarrow>
                   if T_op Mul (TVec ls) (TVec rs) = Some res_\<tau>
                   then Some (ssa_tys(dst \<mapsto> res_\<tau>), slot_tys)
                   else None
               | _ \<Rightarrow> None)
         else None
     | IRVec dst elems res_\<tau> \<Rightarrow>
         if wf_ssa_name dst \<and> dst \<notin> dom ssa_tys \<and> dst \<notin> dom slot_tys \<and> elems \<noteq> [] \<and> wf_ty res_\<tau>
         then (if (\<forall>e \<in> set elems. \<exists>\<alpha>. ssa_tys e = Some (TScalar \<alpha>)) \<and>
                  res_\<tau> = TVec (map (\<lambda>e. case ssa_tys e of Some (TScalar \<alpha>) \<Rightarrow> \<alpha> | _ \<Rightarrow> TReal) elems)
               then Some (ssa_tys(dst \<mapsto> res_\<tau>), slot_tys)
               else None)
         else None
     | IRExtract dst v idx res_\<tau> \<Rightarrow>
         if wf_ssa_name dst \<and> dst \<notin> dom ssa_tys \<and> dst \<notin> dom slot_tys \<and> wf_ty res_\<tau>
         then (case ssa_tys v of
                 Some (TVec \<alpha>s) \<Rightarrow>
                   if idx < length \<alpha>s \<and> res_\<tau> = TScalar (\<alpha>s ! idx)
                   then Some (ssa_tys(dst \<mapsto> res_\<tau>), slot_tys)
                   else None
               | _ \<Rightarrow> None)
         else None
     | IRInstance dst src \<Rightarrow>
         if wf_ssa_name dst \<and> dst \<notin> dom ssa_tys \<and> dst \<notin> dom slot_tys
         then (case ssa_tys src of
                 Some (TScalar TDist) \<Rightarrow> Some (ssa_tys(dst \<mapsto> TScalar TDist), slot_tys)
               | _ \<Rightarrow> None)
         else None)"

fun wf_ir_ops ::
  "(ssa \<Rightarrow> ty option) \<times> (ssa \<Rightarrow> ty option) \<Rightarrow> ir_op list \<Rightarrow>
   ((ssa \<Rightarrow> ty option) \<times> (ssa \<Rightarrow> ty option)) option" where
  "wf_ir_ops env [] = Some env"
| "wf_ir_ops env (op # ops) =
     (case wf_ir_op_step env op of
        None \<Rightarrow> None
      | Some env' \<Rightarrow> wf_ir_ops env' ops)"

definition wf_ir_syntax :: "ir_prog \<Rightarrow> bool" where
  "wf_ir_syntax p \<longleftrightarrow>
     (case p of
        IRProg ops ret_ssa ret_\<tau> \<Rightarrow>
          wf_ty ret_\<tau> \<and> wf_ssa_name ret_ssa \<and>
          (case wf_ir_ops (Map.empty, Map.empty) ops of
             Some (ssa_tys, _) \<Rightarrow> ssa_tys ret_ssa = Some ret_\<tau>
           | None \<Rightarrow> False))"

end
