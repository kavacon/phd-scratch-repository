theory MLIRSyntax
  imports DistIR SyntaxCommon "HOL-Library.Monad_Syntax"
begin

section \<open>Roadmap\<close>

text \<open>
  Generic MLIR syntax, lexer, parser, canonical printer, and syntactic well-formedness
  for the \<open>vdist\<close> dialect:
  \<^item> Character classes, string escaping (\<open>escape_mlir_char\<close>, \<open>quote_mlir_str\<close>),
    and hex literal helpers
  \<^item> Well-founded generic MLIR lexer (\<open>lex_string_body\<close>, \<open>lex_mlir\<close>)
  \<^item> Monad-flattened generic MLIR parser (\<open>parse_ty\<close>, \<open>parse_mlir_op\<close>,
    \<open>parse_mlir_ops\<close>, \<open>parse_mlir_toks\<close>, \<open>parse_mlir\<close>) using named token templates
  \<^item> Canonical generic MLIR printer (\<open>print_mlir_rat_attr\<close>, \<open>print_ir_op\<close>, \<open>print_mlir\<close>)
  \<^item> Syntactic well-formedness (\<open>wf_ir_op_step\<close>, \<open>wf_ir_ops\<close>, \<open>wf_typed_ir_prog\<close>)
\<close>

section \<open>Character Classes and String Escaping\<close>

definition is_ssa_char :: "char \<Rightarrow> bool" where
  "is_ssa_char c \<longleftrightarrow> is_alpha_char c \<or> is_digit_char c \<or> c = CHR ''_''"

definition is_ident_char :: "char \<Rightarrow> bool" where
  "is_ident_char c \<longleftrightarrow> is_alpha_char c \<or> is_digit_char c \<or> c = CHR ''_'' \<or> c = CHR ''.''"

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

definition unescape_mlir_char :: "char \<Rightarrow> char option" where
  "unescape_mlir_char e =
     (if e = quote_ch then Some quote_ch
      else if e = bslash_ch then Some bslash_ch
      else if e = CHR ''n'' then Some nl_ch
      else if e = CHR ''t'' then Some tab_ch
      else if e = CHR ''r'' then Some cr_ch
      else None)"

fun lex_string_body :: "string \<Rightarrow> (string \<times> string) option" where
  "lex_string_body [] = None"
| "lex_string_body (c # cs) =
     (if c = quote_ch then Some ([], cs)
      else if c = bslash_ch then
        (case cs of
           [] \<Rightarrow> None
         | e # cs' \<Rightarrow>
             (case unescape_mlir_char e of
                Some ch \<Rightarrow> map_option (\<lambda>(s, r). (ch # s, r)) (lex_string_body cs')
              | None \<Rightarrow>
                  (case cs' of
                     e2 # cs'' \<Rightarrow>
                       do {
                         h1 \<leftarrow> hex_val e;
                         h2 \<leftarrow> hex_val e2;
                         (s, r) \<leftarrow> lex_string_body cs'';
                         Some (char_of (h1 * 16 + h2) # s, r)
                       }
                   | [] \<Rightarrow> None)))
      else if is_printable_ascii c then
        map_option (\<lambda>(s, r). (c # s, r)) (lex_string_body cs)
      else None)"

lemma lex_string_body_len:
  "lex_string_body cs = Some (s, rest) \<Longrightarrow> length rest < length cs"
proof (induction cs arbitrary: s rest rule: length_induct)
  case (1 cs)
  show ?case
  proof (cases cs)
    case Nil
    with "1.prems" show ?thesis by simp
  next
    case (Cons c cs1)
    show ?thesis
    proof (cases "c = quote_ch")
      case True
      with Cons "1.prems" show ?thesis by simp
    next
      case False
      show ?thesis
      proof (cases "c = bslash_ch")
        case True
        show ?thesis
        proof (cases cs1)
          case Nil
          with Cons False True "1.prems" show ?thesis by simp
        next
          case (Cons e cs2)
          show ?thesis
          proof (cases "unescape_mlir_char e")
            case (Some ch)
            from "1.prems" \<open>cs = c # cs1\<close> \<open>cs1 = e # cs2\<close> False True Some
            obtain s' where "lex_string_body cs2 = Some (s', rest)" by auto
            from "1.IH"[rule_format, of cs2 s' rest] this \<open>cs = c # cs1\<close> \<open>cs1 = e # cs2\<close>
            show ?thesis by simp
          next
            case None
            show ?thesis
            proof (cases cs2)
              case Nil
              with "1.prems" \<open>cs = c # cs1\<close> \<open>cs1 = e # cs2\<close> False True None
              show ?thesis by simp
            next
              case (Cons e2 cs3)
              from "1.prems" \<open>cs = c # cs1\<close> \<open>cs1 = e # cs2\<close> Cons False True None
              obtain s' where "lex_string_body cs3 = Some (s', rest)"
                by (cases "hex_val e"; cases "hex_val e2"; cases "lex_string_body cs3"; auto)
              from "1.IH"[rule_format, of cs3 s' rest] this \<open>cs = c # cs1\<close> \<open>cs1 = e # cs2\<close> Cons
              show ?thesis by simp
            qed
          qed
        qed
      next
        case False_bs: False
        from "1.prems" \<open>cs = c # cs1\<close> False False_bs
        obtain s' where "lex_string_body cs1 = Some (s', rest)"
          by (auto split: if_split_asm)
        from "1.IH"[rule_format, of cs1 s' rest] this \<open>cs = c # cs1\<close>
        show ?thesis by simp
      qed
    qed
  qed
qed

function lex_mlir :: "string \<Rightarrow> mlir_tok list option" where
  "lex_mlir s =
     (case s of
        [] \<Rightarrow> Some []
      | c # cs \<Rightarrow>
          (if is_ws_char c then lex_mlir cs
           else if c = CHR ''/'' then
             (case cs of
                c2 # cs' \<Rightarrow>
                  if c2 = CHR ''/'' then
                    lex_mlir (snd (take_while (\<lambda>x. x \<noteq> nl_ch) cs'))
                  else None
              | [] \<Rightarrow> None)
           else if is_punct_char c then map_option (Cons (MTPunct c)) (lex_mlir cs)
           else if c = CHR ''-'' then
             (case cs of
                c2 # cs' \<Rightarrow>
                  if c2 = CHR ''>'' then map_option (Cons MTArrow) (lex_mlir cs')
                  else map_option (Cons MTMinus) (lex_mlir cs)
              | [] \<Rightarrow> map_option (Cons MTMinus) (lex_mlir []))
           else if c = CHR ''%'' then
             (let (name, rest) = take_while is_ssa_char cs in
              if name = [] then None
              else map_option (Cons (MTSSA name)) (lex_mlir rest))
           else if c = quote_ch then
             do {
               (str, rest) \<leftarrow> lex_string_body cs;
               toks \<leftarrow> lex_mlir rest;
               Some (MTString str # toks)
             }
           else if is_digit_char c then
             (let (ds, rest) = take_while is_digit_char cs in
              map_option (Cons (MTNat (nat_of_digits (c # ds)))) (lex_mlir rest))
           else if is_ident_start c then
             (let (xs, rest) = take_while is_ident_char cs in
              map_option (Cons (MTIdent (c # xs))) (lex_mlir rest))
           else None))"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure length")
     (auto simp: le_imp_less_Suc le_less_trans[OF take_while_len]
           dest: lex_string_body_len take_while_pair_len)

declare lex_mlir.simps[simp del]

section \<open>Generic MLIR Parser and Token Templates\<close>

definition vdist_real_ty_toks :: "mlir_tok list" where
  "vdist_real_ty_toks = [MTBang, MTIdent ''vdist.real'']"

definition vdist_dist_ty_toks :: "mlir_tok list" where
  "vdist_dist_ty_toks =
     [MTBang, MTIdent ''vdist.dist'', MTLAngle, MTBang, MTIdent ''vdist.real'', MTRAngle]"

definition alloca_attrs_toks :: "mlir_tok list" where
  "alloca_attrs_toks =
     [MTLAngle, MTLBrace, MTIdent ''operandSegmentSizes'', MTEq, MTIdent ''array'',
      MTLAngle, MTIdent ''i32'', MTColon, MTNat 0, MTComma, MTNat 0, MTRAngle,
      MTRBrace, MTRAngle]"

definition mlir_void_sig_toks :: "mlir_tok list" where
  "mlir_void_sig_toks = [MTRParen, MTArrow, MTLParen, MTRParen]"

definition mlir_prog_header_toks :: "mlir_tok list" where
  "mlir_prog_header_toks =
     [MTString ''builtin.module'', MTLParen, MTRParen, MTLParen, MTLBrace,
      MTString ''func.func'', MTLParen, MTRParen]"

definition mlir_prog_trailer_toks :: "mlir_tok list" where
  "mlir_prog_trailer_toks =
     [MTRParen, MTArrow, MTLParen, MTRParen,
      MTRBrace, MTRParen, MTColon, MTLParen, MTRParen, MTArrow, MTLParen, MTRParen,
      MTRBrace, MTRParen, MTColon, MTLParen, MTRParen, MTArrow, MTLParen, MTRParen]"

fun expect_toks :: "mlir_tok list \<Rightarrow> mlir_tok list \<Rightarrow> mlir_tok list option" where
  "expect_toks [] rest = Some rest"
| "expect_toks (x # xs) (y # ys) = (if x = y then expect_toks xs ys else None)"
| "expect_toks _ [] = None"

lemma expect_toks_len:
  "expect_toks pat toks = Some rest \<Longrightarrow> length toks = length pat + length rest"
  by (induction pat toks rule: expect_toks.induct) (auto split: if_split_asm)

definition parse_scalar_ty :: "mlir_tok list \<Rightarrow> (scalar_ty \<times> mlir_tok list) option" where
  "parse_scalar_ty toks =
     (case expect_toks vdist_real_ty_toks toks of
        Some rest \<Rightarrow> Some (TReal, rest)
      | None \<Rightarrow>
          do {
            rest \<leftarrow> expect_toks vdist_dist_ty_toks toks;
            Some (TDist, rest)
          })"

lemma option_bind_someE:
  "Option.bind m f = Some y \<Longrightarrow> (\<And>x. m = Some x \<Longrightarrow> f x = Some y \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases m) simp_all

lemma parse_scalar_ty_len:
  "parse_scalar_ty toks = Some (st, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_scalar_ty_def vdist_real_ty_toks_def vdist_dist_ty_toks_def
  by (auto elim!: option_bind_someE dest!: expect_toks_len split: option.split_asm)

function parse_scalar_tys_tail :: "mlir_tok list \<Rightarrow> (scalar_ty list \<times> mlir_tok list) option" where
  "parse_scalar_tys_tail toks =
     (case toks of
        MTPunct c # rest \<Rightarrow>
          if c = CHR ''>'' then Some ([], rest)
          else if c = CHR '','' then
            do {
              (st, rest') \<leftarrow> parse_scalar_ty rest;
              (ts, r) \<leftarrow> parse_scalar_tys_tail rest';
              Some (st # ts, r)
            }
          else None
      | _ \<Rightarrow> None)"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure length")
     (auto elim!: option_bind_someE dest!: parse_scalar_ty_len)

declare parse_scalar_tys_tail.simps[simp del]

lemma parse_scalar_tys_tail_len:
  "parse_scalar_tys_tail toks = Some (sts, rest) \<Longrightarrow> length rest < length toks"
proof (induction toks arbitrary: sts rest rule: length_induct)
  case (1 toks)
  from "1.prems" obtain c r where toks_eq: "toks = MTPunct c # r"
    by (subst (asm) parse_scalar_tys_tail.simps)
       (auto split: list.split_asm mlir_tok.split_asm)
  show ?case
  proof (cases "c = CHR ''>''")
    case True
    with "1.prems" toks_eq show ?thesis
      by (subst (asm) parse_scalar_tys_tail.simps) simp
  next
    case False
    with "1.prems" toks_eq obtain st r' ts where
      "c = CHR '',''" "parse_scalar_ty r = Some (st, r')"
      "parse_scalar_tys_tail r' = Some (ts, rest)"
      by (subst (asm) parse_scalar_tys_tail.simps)
         (auto elim!: option_bind_someE split: if_split_asm)
    from parse_scalar_ty_len[OF this(2)] "1.IH"[rule_format, of r' ts rest] this(3) toks_eq
    show ?thesis by simp
  qed
qed

definition parse_ty :: "mlir_tok list \<Rightarrow> (ty \<times> mlir_tok list) option" where
  "parse_ty toks =
     (case expect_toks [MTBang, MTIdent ''vdist.vec'', MTLAngle] toks of
        Some rest \<Rightarrow>
          do {
            (t, rest') \<leftarrow> parse_scalar_ty rest;
            (ts, r) \<leftarrow> parse_scalar_tys_tail rest';
            Some (TVec (t # ts), r)
          }
      | None \<Rightarrow> map_option (\<lambda>(st, r). (TScalar st, r)) (parse_scalar_ty toks))"

lemma parse_ty_len:
  "parse_ty toks = Some (t, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_ty_def
  by (auto elim!: option_bind_someE
           dest!: expect_toks_len parse_scalar_ty_len parse_scalar_tys_tail_len
           split: option.split_asm)

definition parse_memref_ty :: "mlir_tok list \<Rightarrow> (ty \<times> mlir_tok list) option" where
  "parse_memref_ty toks = do {
     r1 \<leftarrow> expect_toks [MTIdent ''memref'', MTLAngle] toks;
     (t, r2) \<leftarrow> parse_ty r1;
     r3 \<leftarrow> expect_toks [MTRAngle] r2;
     Some (t, r3)
   }"

lemma parse_memref_ty_len:
  "parse_memref_ty toks = Some (t, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_memref_ty_def
  by (auto elim!: option_bind_someE dest!: expect_toks_len parse_ty_len)

fun parse_ssa_list_tail :: "mlir_tok list \<Rightarrow> (ssa list \<times> mlir_tok list) option" where
  "parse_ssa_list_tail (MTPunct c # rest) =
     (if c = CHR '')'' then Some ([], rest)
      else if c = CHR '','' then
        (case rest of
           MTSSA s # rest' \<Rightarrow>
             map_option (\<lambda>(ss, r). (s # ss, r)) (parse_ssa_list_tail rest')
         | _ \<Rightarrow> None)
      else None)"
| "parse_ssa_list_tail _ = None"

lemma parse_ssa_list_tail_len:
  "parse_ssa_list_tail toks = Some (ss, rest) \<Longrightarrow> length rest < length toks"
proof (induction toks arbitrary: ss rest rule: length_induct)
  case (1 toks)
  obtain c r where toks_eq: "toks = MTPunct c # r"
  proof (cases toks)
    case Nil
    with "1.prems" show ?thesis by simp
  next
    case (Cons a list)
    with "1.prems" show ?thesis by (cases a) (auto intro: that)
  qed
  show ?case
  proof (cases "c = CHR '')''")
    case True
    with "1.prems" toks_eq show ?thesis by simp
  next
    case False
    with "1.prems" toks_eq obtain s r' ss' where
      "c = CHR '',''" "r = MTSSA s # r'" "parse_ssa_list_tail r' = Some (ss', rest)"
      by (auto split: if_split_asm list.split_asm mlir_tok.split_asm)
    with "1.IH"[rule_format, of r' ss' rest] toks_eq show ?thesis by simp
  qed
qed

fun parse_ssa_list :: "mlir_tok list \<Rightarrow> (ssa list \<times> mlir_tok list) option" where
  "parse_ssa_list (MTSSA s # rest) =
     map_option (\<lambda>(ss, r). (s # ss, r)) (parse_ssa_list_tail rest)"
| "parse_ssa_list _ = None"

lemma parse_ssa_list_len:
  "parse_ssa_list toks = Some (ss, rest) \<Longrightarrow> length rest < length toks"
  by (cases toks rule: parse_ssa_list.cases) (auto dest!: parse_ssa_list_tail_len)

function parse_ty_list_tail :: "mlir_tok list \<Rightarrow> (ty list \<times> mlir_tok list) option" where
  "parse_ty_list_tail toks =
     (case toks of
        MTPunct c # rest \<Rightarrow>
          if c = CHR '')'' then Some ([], rest)
          else if c = CHR '','' then
            do {
              (t, rest') \<leftarrow> parse_ty rest;
              (ts, r) \<leftarrow> parse_ty_list_tail rest';
              Some (t # ts, r)
            }
          else None
      | _ \<Rightarrow> None)"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure length")
     (auto elim!: option_bind_someE dest!: parse_ty_len)

declare parse_ty_list_tail.simps[simp del]

lemma parse_ty_list_tail_len:
  "parse_ty_list_tail toks = Some (ts, rest) \<Longrightarrow> length rest < length toks"
proof (induction toks arbitrary: ts rest rule: length_induct)
  case (1 toks)
  from "1.prems" obtain c r where toks_eq: "toks = MTPunct c # r"
    by (subst (asm) parse_ty_list_tail.simps)
       (auto split: list.split_asm mlir_tok.split_asm)
  show ?case
  proof (cases "c = CHR '')''")
    case True
    with "1.prems" toks_eq show ?thesis
      by (subst (asm) parse_ty_list_tail.simps) simp
  next
    case False
    with "1.prems" toks_eq obtain t r' ts' where
      "c = CHR '',''" "parse_ty r = Some (t, r')"
      "parse_ty_list_tail r' = Some (ts', rest)"
      by (subst (asm) parse_ty_list_tail.simps)
         (auto elim!: option_bind_someE split: if_split_asm)
    from parse_ty_len[OF this(2)] "1.IH"[rule_format, of r' ts' rest] this(3) toks_eq
    show ?thesis by simp
  qed
qed

definition parse_ty_list :: "mlir_tok list \<Rightarrow> (ty list \<times> mlir_tok list) option" where
  "parse_ty_list toks = do {
     (t, rest) \<leftarrow> parse_ty toks;
     (ts, r) \<leftarrow> parse_ty_list_tail rest;
     Some (t # ts, r)
   }"

lemma parse_ty_list_len:
  "parse_ty_list toks = Some (ts, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_ty_list_def
  by (auto elim!: option_bind_someE dest!: parse_ty_len parse_ty_list_tail_len)

definition parse_int_tok :: "mlir_tok list \<Rightarrow> (int \<times> mlir_tok list) option" where
  "parse_int_tok toks =
     (case toks of
        MTNat n # rest \<Rightarrow> Some (int n, rest)
      | MTPunct c # MTNat n # rest \<Rightarrow> if c = CHR ''-'' then Some (- int n, rest) else None
      | _ \<Rightarrow> None)"

lemma parse_int_tok_len:
  "parse_int_tok toks = Some (i, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_int_tok_def
  by (auto split: list.split_asm mlir_tok.split_asm if_split_asm)

definition parse_rat_attr :: "mlir_tok list \<Rightarrow> (rat \<times> mlir_tok list) option" where
  "parse_rat_attr toks = do {
     r1 \<leftarrow> expect_toks [MTHash, MTIdent ''vdist.rat'', MTLAngle] toks;
     (num, r1') \<leftarrow> parse_int_tok r1;
     r2 \<leftarrow> expect_toks [MTComma] r1';
     (den, r2') \<leftarrow> parse_int_tok r2;
     r3 \<leftarrow> expect_toks [MTRAngle] r2';
     if den > 0 then Some (Rat.Fract num den, r3) else None
   }"

lemma parse_rat_attr_len:
  "parse_rat_attr toks = Some (r, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_rat_attr_def
  by (auto elim!: option_bind_someE dest!: expect_toks_len parse_int_tok_len split: if_split_asm)

definition parse_binop_name :: "string \<Rightarrow> binop option" where
  "parse_binop_name s =
     (if s = ''vdist.add'' then Some Add
      else if s = ''vdist.sub'' then Some Sub
      else if s = ''vdist.mul'' then Some Mul
      else if s = ''vdist.div'' then Some Div
      else None)"

definition parse_alloca_attrs :: "mlir_tok list \<Rightarrow> mlir_tok list option" where
  "parse_alloca_attrs toks =
     (case expect_toks alloca_attrs_toks toks of
        Some rest \<Rightarrow> Some rest
      | None \<Rightarrow> Some toks)"

lemma parse_alloca_attrs_len:
  "parse_alloca_attrs toks = Some rest \<Longrightarrow> length rest \<le> length toks"
  unfolding parse_alloca_attrs_def
  by (auto dest!: expect_toks_len split: option.split_asm)

definition parse_binary_ssa_sig ::
  "mlir_tok list \<Rightarrow> ((ssa \<times> ssa \<times> ty) \<times> mlir_tok list) option" where
  "parse_binary_ssa_sig toks = do {
     (l, r, r1) \<leftarrow> (case toks of
                      p1 # MTSSA l # cm # MTSSA r # p2 # col # p3 # r1 \<Rightarrow>
                        if p1 = MTLParen \<and> cm = MTComma \<and> p2 = MTRParen \<and>
                           col = MTColon \<and> p3 = MTLParen
                        then Some (l, r, r1) else None
                    | _ \<Rightarrow> None);
     (_, r1') \<leftarrow> parse_ty r1;
     r2 \<leftarrow> expect_toks [MTComma] r1';
     (_, r2') \<leftarrow> parse_ty r2;
     r3 \<leftarrow> expect_toks [MTRParen, MTArrow] r2';
     (res_ty, r4) \<leftarrow> parse_ty r3;
     Some ((l, r, res_ty), r4)
   }"

lemma parse_binary_ssa_sig_len:
  "parse_binary_ssa_sig toks = Some (sig, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_binary_ssa_sig_def
  by (auto elim!: option_bind_someE dest!: expect_toks_len parse_ty_len
           split: list.split_asm mlir_tok.split_asm if_split_asm)

definition parse_mlir_op :: "mlir_tok list \<Rightarrow> (ir_op \<times> mlir_tok list) option" where
  "parse_mlir_op toks =
     (case toks of
        MTString opname # p1 # MTSSA val # cm # MTSSA slot # p2 # col # p3 # r1 \<Rightarrow>
          if opname = ''memref.store'' \<and> p1 = MTLParen \<and> cm = MTComma \<and>
             p2 = MTRParen \<and> col = MTColon \<and> p3 = MTLParen then
            do {
              (val_ty, r1') \<leftarrow> parse_ty r1;
              r2 \<leftarrow> expect_toks [MTComma] r1';
              (slot_ty, r2') \<leftarrow> parse_memref_ty r2;
              r3 \<leftarrow> expect_toks mlir_void_sig_toks r2';
              if val_ty = slot_ty then Some (IRStore val slot, r3) else None
            }
          else None
      | MTSSA dst # eq # MTString opname # r0 \<Rightarrow>
          if eq \<noteq> MTEq then None
          else if opname = ''memref.alloca'' then
            do {
              r1 \<leftarrow> expect_toks [MTLParen, MTRParen] r0;
              r1' \<leftarrow> parse_alloca_attrs r1;
              r2 \<leftarrow> expect_toks [MTColon, MTLParen, MTRParen, MTArrow] r1';
              (t, r3) \<leftarrow> parse_memref_ty r2;
              Some (IRAlloca dst t, r3)
            }
          else if opname = ''memref.load'' then
            do {
              (slot, r1) \<leftarrow> (case r0 of
                               p1 # MTSSA slot # p2 # col # p3 # r1 \<Rightarrow>
                                 if p1 = MTLParen \<and> p2 = MTRParen \<and> col = MTColon \<and> p3 = MTLParen
                                 then Some (slot, r1) else None
                             | _ \<Rightarrow> None);
              (slot_ty, r1') \<leftarrow> parse_memref_ty r1;
              r2 \<leftarrow> expect_toks [MTRParen, MTArrow] r1';
              (res_ty, r3) \<leftarrow> parse_ty r2;
              if slot_ty = res_ty then Some (IRLoad dst slot res_ty, r3) else None
            }
          else if opname = ''vdist.const'' then
            do {
              r1 \<leftarrow> expect_toks [MTLParen, MTRParen, MTLAngle, MTLBrace, MTIdent ''value'', MTEq] r0;
              (q, r1') \<leftarrow> parse_rat_attr r1;
              r2 \<leftarrow> expect_toks ([MTRBrace, MTRAngle, MTColon, MTLParen, MTRParen, MTArrow] @ vdist_real_ty_toks) r1';
              Some (IRConst dst q, r2)
            }
          else if opname = ''vdist.dist'' then
            do {
              r1_all \<leftarrow> expect_toks [MTLParen, MTRParen, MTLAngle, MTLBrace, MTIdent ''law'', MTEq] r0;
              (law, r1) \<leftarrow> (case r1_all of MTString law # r1 \<Rightarrow> Some (law, r1) | _ \<Rightarrow> None);
              r2 \<leftarrow> expect_toks ([MTRBrace, MTRAngle, MTColon, MTLParen, MTRParen, MTArrow] @ vdist_dist_ty_toks) r1;
              Some (IRDist dst law, r2)
            }
          else if opname = ''vdist.dot'' then
            do {
              ((l, r, res_ty), r4) \<leftarrow> parse_binary_ssa_sig r0;
              Some (IRDot dst l r res_ty, r4)
            }
          else if opname = ''vdist.vec'' then
            do {
              r1 \<leftarrow> expect_toks [MTLParen] r0;
              (elems, r1') \<leftarrow> parse_ssa_list r1;
              r2 \<leftarrow> expect_toks [MTColon, MTLParen] r1';
              (elem_tys, r2') \<leftarrow> parse_ty_list r2;
              r3 \<leftarrow> expect_toks [MTArrow] r2';
              (res_ty, r4) \<leftarrow> parse_ty r3;
              if length elem_tys = length elems then Some (IRVec dst elems res_ty, r4) else None
            }
          else if opname = ''vdist.extract'' then
            do {
              (v, idx, r1) \<leftarrow> (case r0 of
                                 p1 # MTSSA v # p2 # a1 # a2 # id_tok # eq2 # MTNat idx # col1 # i64_tok #
                                 a3 # a4 # col2 # p3 # r1 \<Rightarrow>
                                   if p1 = MTLParen \<and> p2 = MTRParen \<and> a1 = MTLAngle \<and> a2 = MTLBrace \<and>
                                      id_tok = MTIdent ''index'' \<and> eq2 = MTEq \<and> col1 = MTColon \<and>
                                      i64_tok = MTIdent ''i64'' \<and> a3 = MTRBrace \<and> a4 = MTRAngle \<and>
                                      col2 = MTColon \<and> p3 = MTLParen
                                   then Some (v, idx, r1) else None
                               | _ \<Rightarrow> None);
              (_, r1') \<leftarrow> parse_ty r1;
              r2 \<leftarrow> expect_toks [MTRParen, MTArrow] r1';
              (res_ty, r3) \<leftarrow> parse_ty r2;
              Some (IRExtract dst v idx res_ty, r3)
            }
          else if opname = ''vdist.instance'' then
            do {
              (x, r1) \<leftarrow> (case r0 of
                            p1 # MTSSA x # r1 \<Rightarrow> if p1 = MTLParen then Some (x, r1) else None
                          | _ \<Rightarrow> None);
              r2 \<leftarrow> expect_toks ([MTRParen, MTColon, MTLParen] @ vdist_dist_ty_toks @
                                 [MTRParen, MTArrow] @ vdist_dist_ty_toks) r1;
              Some (IRInstance dst x, r2)
            }
          else
            do {
              bop \<leftarrow> parse_binop_name opname;
              ((l, r, res_ty), r4) \<leftarrow> parse_binary_ssa_sig r0;
              Some (IROp dst bop l r res_ty, r4)
            }
      | _ \<Rightarrow> None)"

lemma parse_mlir_op_len:
  assumes "parse_mlir_op toks = Some (op, rest)"
  shows "length rest < length toks"
proof (cases toks)
  case Nil
  with assms show ?thesis by (simp add: parse_mlir_op_def)
next
  case (Cons t1 ts1)
  show ?thesis
  proof (cases t1)
    case (MTString opname)
    with assms Cons show ?thesis
      by (auto simp: parse_mlir_op_def elim!: option_bind_someE
               dest!: expect_toks_len parse_ty_len parse_memref_ty_len
               split: list.split_asm mlir_tok.split_asm if_split_asm)
  next
    case (MTSSA dst)
    obtain eq opname r0 where
      ts1_eq: "ts1 = eq # MTString opname # r0" and eq_ok: "eq = MTEq"
    proof (cases ts1)
      case Nil
      with assms Cons MTSSA show ?thesis by (simp add: parse_mlir_op_def)
    next
      case (Cons eq ts2)
      show ?thesis
      proof (cases ts2)
        case Nil
        with assms \<open>toks = t1 # ts1\<close> MTSSA \<open>ts1 = eq # ts2\<close> show ?thesis
          by (simp add: parse_mlir_op_def)
      next
        case (Cons t2 r0)
        with assms \<open>toks = t1 # ts1\<close> MTSSA \<open>ts1 = eq # ts2\<close> show ?thesis
          by (cases t2; cases "eq = MTEq") (auto simp: parse_mlir_op_def intro: that)
      qed
    qed
    have len_toks: "length toks = 3 + length r0"
      using Cons ts1_eq by simp
    consider
      (Alloca) "opname = ''memref.alloca''"
    | (Load) "opname = ''memref.load''"
    | (Const) "opname = ''vdist.const''"
    | (Dist) "opname = ''vdist.dist''"
    | (Dot) "opname = ''vdist.dot''"
    | (Vec) "opname = ''vdist.vec''"
    | (Extract) "opname = ''vdist.extract''"
    | (Instance) "opname = ''vdist.instance''"
    | (Binop) "opname \<notin> {''memref.alloca'', ''memref.load'', ''vdist.const'', ''vdist.dist'',
                           ''vdist.dot'', ''vdist.vec'', ''vdist.extract'', ''vdist.instance''}"
      by auto
    then show ?thesis
    proof cases
      case Alloca
      with assms Cons MTSSA ts1_eq eq_ok show ?thesis
        by (auto simp: parse_mlir_op_def elim!: option_bind_someE
                 dest!: expect_toks_len parse_alloca_attrs_len parse_memref_ty_len)
    next
      case Load
      with assms Cons MTSSA ts1_eq eq_ok obtain slot r1 slot_ty r1' r2 res_ty where
        "r0 = MTLParen # MTSSA slot # MTRParen # MTColon # MTLParen # r1"
        "parse_memref_ty r1 = Some (slot_ty, r1')"
        "expect_toks [MTRParen, MTArrow] r1' = Some r2"
        "parse_ty r2 = Some (res_ty, rest)"
        by (auto simp: parse_mlir_op_def elim!: option_bind_someE
                 split: list.split_asm mlir_tok.split_asm if_split_asm)
      from parse_memref_ty_len[OF this(2)] expect_toks_len[OF this(3)] parse_ty_len[OF this(4)]
           this(1) len_toks
      show ?thesis by simp
    next
      case Const
      with assms Cons MTSSA ts1_eq eq_ok show ?thesis
        by (auto simp: parse_mlir_op_def elim!: option_bind_someE
                 dest!: expect_toks_len parse_rat_attr_len)
    next
      case Dist
      with assms Cons MTSSA ts1_eq eq_ok show ?thesis
        by (auto simp: parse_mlir_op_def elim!: option_bind_someE
                 dest!: expect_toks_len split: list.split_asm mlir_tok.split_asm)
    next
      case Dot
      with assms Cons MTSSA ts1_eq eq_ok show ?thesis
        by (auto simp: parse_mlir_op_def elim!: option_bind_someE
                 dest!: parse_binary_ssa_sig_len)
    next
      case Vec
      with assms Cons MTSSA ts1_eq eq_ok show ?thesis
        by (auto simp: parse_mlir_op_def elim!: option_bind_someE
                 dest!: expect_toks_len parse_ssa_list_len parse_ty_list_len parse_ty_len
                 split: if_split_asm)
    next
      case Extract
      from Extract assms Cons MTSSA ts1_eq eq_ok obtain r1_all r1 r1' r2 ty1 res_ty where
        body: "(case r0 of
                  p1 # MTSSA v # p2 # a1 # a2 # id_tok # eq2 # MTNat idx # col1 # i64_tok #
                  a3 # a4 # col2 # p3 # r1 \<Rightarrow>
                    if p1 = MTLParen \<and> p2 = MTRParen \<and> a1 = MTLAngle \<and> a2 = MTLBrace \<and>
                       id_tok = MTIdent ''index'' \<and> eq2 = MTEq \<and> col1 = MTColon \<and>
                       i64_tok = MTIdent ''i64'' \<and> a3 = MTRBrace \<and> a4 = MTRAngle \<and>
                       col2 = MTColon \<and> p3 = MTLParen
                    then Some (v, idx, r1) else None
                | _ \<Rightarrow> None) = Some r1_all"
        and r1_eq: "r1 = snd (snd r1_all)"
        and p1: "parse_ty r1 = Some (ty1, r1')"
        and p2: "expect_toks [MTRParen, MTArrow] r1' = Some r2"
        and p3: "parse_ty r2 = Some (res_ty, rest)"
        by (auto simp: parse_mlir_op_def elim!: option_bind_someE)
      from body r1_eq have l1: "length r1 < length r0"
        by (cases r0; auto split: list.split_asm mlir_tok.split_asm if_split_asm)
      from l1 parse_ty_len[OF p1] expect_toks_len[OF p2] parse_ty_len[OF p3] len_toks
      show ?thesis by simp
    next
      case Instance
      with assms Cons MTSSA ts1_eq eq_ok show ?thesis
        by (auto simp: parse_mlir_op_def elim!: option_bind_someE
                 dest!: expect_toks_len split: list.split_asm mlir_tok.split_asm if_split_asm)
    next
      case Binop
      with assms Cons MTSSA ts1_eq eq_ok show ?thesis
        by (auto simp: parse_mlir_op_def elim!: option_bind_someE
                 dest!: parse_binary_ssa_sig_len)
    qed
  qed (use assms Cons in \<open>simp_all add: parse_mlir_op_def\<close>)
qed

function parse_mlir_ops :: "mlir_tok list \<Rightarrow> (ir_op list \<times> mlir_tok list) option" where
  "parse_mlir_ops toks =
     (case toks of
        [] \<Rightarrow> None
      | MTString s # rest \<Rightarrow>
          if s = ''vdist.return'' then Some ([], MTString s # rest)
          else do {
            (op, r') \<leftarrow> parse_mlir_op (MTString s # rest);
            (ops, r'') \<leftarrow> parse_mlir_ops r';
            Some (op # ops, r'')
          }
      | _ \<Rightarrow> do {
          (op, r') \<leftarrow> parse_mlir_op toks;
          (ops, r'') \<leftarrow> parse_mlir_ops r';
          Some (op # ops, r'')
        })"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure length")
     (auto elim!: option_bind_someE dest!: parse_mlir_op_len)

declare parse_mlir_ops.simps[simp del]

definition parse_func_attrs :: "mlir_tok list \<Rightarrow> (ty \<times> mlir_tok list) option" where
  "parse_func_attrs toks =
     (case do {
        r1 \<leftarrow> expect_toks [MTLAngle, MTLBrace, MTIdent ''function_type'', MTEq,
                           MTLParen, MTRParen, MTArrow] toks;
        (ret_ty, r1') \<leftarrow> parse_ty r1;
        rest \<leftarrow> expect_toks [MTComma, MTIdent ''sym_name'', MTEq, MTString ''main'',
                             MTRBrace, MTRAngle] r1';
        Some (ret_ty, rest)
      } of
        Some res \<Rightarrow> Some res
      | None \<Rightarrow> do {
          r1 \<leftarrow> expect_toks [MTLAngle, MTLBrace, MTIdent ''sym_name'', MTEq, MTString ''main'',
                             MTComma, MTIdent ''function_type'', MTEq,
                             MTLParen, MTRParen, MTArrow] toks;
          (ret_ty, r1') \<leftarrow> parse_ty r1;
          rest \<leftarrow> expect_toks [MTRBrace, MTRAngle] r1';
          Some (ret_ty, rest)
        })"

definition parse_mlir_toks :: "mlir_tok list \<Rightarrow> ir_prog option" where
  "parse_mlir_toks toks = do {
     r1 \<leftarrow> expect_toks mlir_prog_header_toks toks;
     (func_ret_ty, r1') \<leftarrow> parse_func_attrs r1;
     r2 \<leftarrow> expect_toks [MTLParen, MTLBrace] r1';
     (ops, rem) \<leftarrow> parse_mlir_ops r2;
     (ret_ssa, r3) \<leftarrow> (case rem of
                         MTString ret_op # p1 # MTSSA ret_ssa # p2 # col # p3 # r3 \<Rightarrow>
                           if ret_op = ''vdist.return'' \<and> p1 = MTLParen \<and> p2 = MTRParen \<and>
                              col = MTColon \<and> p3 = MTLParen
                           then Some (ret_ssa, r3) else None
                       | _ \<Rightarrow> None);
     (ret_ty, r4) \<leftarrow> parse_ty r3;
     r5 \<leftarrow> expect_toks mlir_prog_trailer_toks r4;
     if r5 = [] \<and> func_ret_ty = ret_ty then Some (IRProg ops ret_ssa ret_ty) else None
   }"

definition parse_mlir :: "string \<Rightarrow> ir_prog option" where
  "parse_mlir s = Option.bind (lex_mlir s) parse_mlir_toks"

section \<open>Canonical Generic MLIR Printer\<close>

fun print_scalar_ty :: "scalar_ty \<Rightarrow> string" where
  "print_scalar_ty TReal = ''!vdist.real''"
| "print_scalar_ty TDist = ''!vdist.dist<!vdist.real>''"

fun print_ty :: "ty \<Rightarrow> string" where
  "print_ty (TScalar st) = print_scalar_ty st"
| "print_ty (TVec sts) = ''!vdist.vec<'' @ join_sep '', '' (map print_scalar_ty sts) @ ''>''"

definition print_memref_ty :: "ty \<Rightarrow> string" where
  "print_memref_ty t = ''memref<'' @ print_ty t @ ''>''"

definition print_mlir_rat_attr :: "rat \<Rightarrow> string" where
  "print_mlir_rat_attr r =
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
          print_mlir_rat_attr r @ ''}> : () -> !vdist.real''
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
          ''('' @ join_sep '', '' (map (\<lambda>e. ''%'' @ e) elems) @ '') : ('' @
          join_sep '', '' (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) elems) @ '') -> '' @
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

definition fresh_ssa :: "(ssa \<Rightarrow> ty option) \<Rightarrow> (ssa \<Rightarrow> ty option) \<Rightarrow> ssa \<Rightarrow> bool" where
  "fresh_ssa ssa_tys slot_tys x \<longleftrightarrow> wf_ssa_name x \<and> x \<notin> dom ssa_tys \<and> x \<notin> dom slot_tys"

definition wf_ir_op_step ::
  "(ssa \<Rightarrow> ty option) \<times> (ssa \<Rightarrow> ty option) \<Rightarrow> ir_op \<Rightarrow>
   ((ssa \<Rightarrow> ty option) \<times> (ssa \<Rightarrow> ty option)) option" where
  "wf_ir_op_step env op = (let (ssa_tys, slot_tys) = env in
     case op of
       IRAlloca slot \<tau> \<Rightarrow>
         if fresh_ssa ssa_tys slot_tys slot \<and> wf_ty \<tau>
         then Some (ssa_tys, slot_tys(slot \<mapsto> \<tau>))
         else None
     | IRStore val slot \<Rightarrow>
         (case (ssa_tys val, slot_tys slot) of
            (Some \<tau>1, Some \<tau>2) \<Rightarrow>
              if \<tau>1 = \<tau>2 then Some (ssa_tys, slot_tys) else None
          | _ \<Rightarrow> None)
     | IRLoad dst slot \<tau> \<Rightarrow>
         if fresh_ssa ssa_tys slot_tys dst \<and> wf_ty \<tau>
         then (case slot_tys slot of
                 Some \<tau>' \<Rightarrow> if \<tau>' = \<tau> then Some (ssa_tys(dst \<mapsto> \<tau>), slot_tys) else None
               | None \<Rightarrow> None)
         else None
     | IRConst dst r \<Rightarrow>
         if fresh_ssa ssa_tys slot_tys dst
         then Some (ssa_tys(dst \<mapsto> TScalar TReal), slot_tys)
         else None
     | IRDist dst law \<Rightarrow>
         if fresh_ssa ssa_tys slot_tys dst
         then Some (ssa_tys(dst \<mapsto> TScalar TDist), slot_tys)
         else None
     | IROp dst bop l r res_ty \<Rightarrow>
         if fresh_ssa ssa_tys slot_tys dst \<and> wf_ty res_ty
         then (case (ssa_tys l, ssa_tys r) of
                 (Some l_ty, Some r_ty) \<Rightarrow>
                   if \<not> (bop = Mul \<and> \<not> is_scalar_ty l_ty \<and> \<not> is_scalar_ty r_ty) \<and>
                      T_op bop l_ty r_ty = Some res_ty
                   then Some (ssa_tys(dst \<mapsto> res_ty), slot_tys)
                   else None
               | _ \<Rightarrow> None)
         else None
     | IRDot dst l r res_ty \<Rightarrow>
         if fresh_ssa ssa_tys slot_tys dst \<and> wf_ty res_ty
         then (case (ssa_tys l, ssa_tys r) of
                 (Some (TVec ls), Some (TVec rs)) \<Rightarrow>
                   if T_op Mul (TVec ls) (TVec rs) = Some res_ty
                   then Some (ssa_tys(dst \<mapsto> res_ty), slot_tys)
                   else None
               | _ \<Rightarrow> None)
         else None
     | IRVec dst elems res_ty \<Rightarrow>
         if fresh_ssa ssa_tys slot_tys dst \<and> elems \<noteq> [] \<and> wf_ty res_ty
         then (if (\<forall>e \<in> set elems. \<exists>\<alpha>. ssa_tys e = Some (TScalar \<alpha>)) \<and>
                  res_ty = TVec (map (\<lambda>e. case ssa_tys e of Some (TScalar \<alpha>) \<Rightarrow> \<alpha> | _ \<Rightarrow> TReal) elems)
               then Some (ssa_tys(dst \<mapsto> res_ty), slot_tys)
               else None)
         else None
     | IRExtract dst v idx res_ty \<Rightarrow>
         if fresh_ssa ssa_tys slot_tys dst \<and> wf_ty res_ty
         then (case ssa_tys v of
                 Some (TVec \<alpha>s) \<Rightarrow>
                   if idx < length \<alpha>s \<and> res_ty = TScalar (\<alpha>s ! idx)
                   then Some (ssa_tys(dst \<mapsto> res_ty), slot_tys)
                   else None
               | _ \<Rightarrow> None)
         else None
     | IRInstance dst src \<Rightarrow>
         if fresh_ssa ssa_tys slot_tys dst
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

definition wf_typed_ir_prog :: "ir_prog \<Rightarrow> bool" where
  "wf_typed_ir_prog p \<longleftrightarrow>
     (case p of
        IRProg ops ret_ssa ret_ty \<Rightarrow>
          wf_ty ret_ty \<and> wf_ssa_name ret_ssa \<and>
          (case wf_ir_ops (Map.empty, Map.empty) ops of
             Some (ssa_tys, _) \<Rightarrow> ssa_tys ret_ssa = Some ret_ty
           | None \<Rightarrow> False))"

end
