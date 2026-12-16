theory MLIRLexerProofs
  imports MLIRSyntax
begin

section \<open>Roadmap\<close>

text \<open>
  Lexer inversion for canonical generic \<open>vdist\<close> MLIR output:
  \<^item> Character-class disjointness and escaping inversion (\<open>lex_string_body_escape\<close>)
  \<^item> Shared \<open>is_valid_mlir_ident\<close> predicate and per-token \<open>lex_mlir\<close> stepping rules
    (\<open>lex_mlir_char_tok\<close>, \<open>lex_mlir_arrow\<close>, \<open>lex_mlir_minus\<close>, \<open>lex_mlir_ssa\<close>,
    \<open>lex_mlir_str\<close>, \<open>lex_mlir_nat\<close>, \<open>lex_mlir_int\<close>, \<open>lex_mlir_ident\<close>)
  \<^item> Structural token-stream definitions (\<open>toks_of_scalar_ty\<close>, \<open>toks_of_ty\<close>,
    \<open>toks_of_ir_op\<close>, \<open>toks_of_ir_ops\<close>, \<open>toks_of_ir_prog\<close>)
  \<^item> Well-formed SSA environment invariants (\<open>wf_ir_op_step_ssa_wf\<close>) and full
    lexer inversion (\<open>lex_mlir_print_mlir\<close>)
\<close>

section \<open>Character Disjointness and String Escaping Proofs\<close>

definition is_valid_mlir_ident :: "string \<Rightarrow> bool" where
  "is_valid_mlir_ident s \<longleftrightarrow> s \<noteq> [] \<and> is_ident_start (hd s) \<and> (\<forall>c \<in> set s. is_ident_char c)"

lemma is_valid_mlir_identI:
  "s \<noteq> [] \<Longrightarrow> is_ident_start (hd s) \<Longrightarrow> (\<forall>c \<in> set s. is_ident_char c) \<Longrightarrow> is_valid_mlir_ident s"
  by (simp add: is_valid_mlir_ident_def)

lemma mlir_special_chars_distinct[simp]:
  "quote_ch \<noteq> CHR ''%''" "quote_ch \<noteq> CHR ''-''" "quote_ch \<noteq> CHR ''/''"
  "CHR ''%'' \<noteq> quote_ch" "CHR ''-'' \<noteq> quote_ch" "CHR ''/'' \<noteq> quote_ch"
  by (rule char_neqI, simp add: quote_ch_def of_char_of)+

lemma special_chars_printable[simp]:
  "is_printable_ascii quote_ch" "is_printable_ascii bslash_ch"
  "\<not> is_printable_ascii nl_ch" "\<not> is_printable_ascii tab_ch" "\<not> is_printable_ascii cr_ch"
  by (simp_all add: quote_ch_def bslash_ch_def nl_ch_def tab_ch_def cr_ch_def
      is_printable_ascii_def of_char_of)

lemma hex_val_hex_char[simp]: "d < 16 \<Longrightarrow> hex_val (hex_char d) = Some d"
  by (auto simp: hex_val_def hex_char_def Let_def)

lemma hex_char_not_special:
  assumes "d < 16"
  shows "hex_char d \<noteq> quote_ch"
    and "hex_char d \<noteq> bslash_ch"
    and "hex_char d \<noteq> CHR ''n''"
    and "hex_char d \<noteq> CHR ''t''"
    and "hex_char d \<noteq> CHR ''r''"
proof -
  have lt: "(of_char (hex_char d) :: nat) = (if d < 10 then 48 + d else 87 + d)"
    using assms by (simp add: hex_char_def of_char_of)
  show "hex_char d \<noteq> quote_ch"
    using assms lt by (intro char_neqI) (cases "d < 10"; simp add: quote_ch_def of_char_of)
  show "hex_char d \<noteq> bslash_ch"
    using assms lt by (intro char_neqI) (cases "d < 10"; simp add: bslash_ch_def of_char_of)
  show "hex_char d \<noteq> CHR ''n''"
    using assms lt by (intro char_neqI) (cases "d < 10"; simp add: of_char_of)
  show "hex_char d \<noteq> CHR ''t''"
    using assms lt by (intro char_neqI) (cases "d < 10"; simp add: of_char_of)
  show "hex_char d \<noteq> CHR ''r''"
    using assms lt by (intro char_neqI) (cases "d < 10"; simp add: of_char_of)
qed

lemma unescape_hex_char_none:
  "d < 16 \<Longrightarrow> unescape_mlir_char (hex_char d) = None"
  by (simp add: unescape_mlir_char_def hex_char_not_special)

lemma lex_string_body_escape_char:
  "lex_string_body (escape_mlir_char c @ cs) =
     map_option (\<lambda>(s, r). (c # s, r)) (lex_string_body cs)"
proof -
  let ?n = "of_char c :: nat"
  consider
    (Q) "c = quote_ch"
  | (B) "c = bslash_ch" "c \<noteq> quote_ch"
  | (N) "c = nl_ch" "c \<noteq> quote_ch" "c \<noteq> bslash_ch"
  | (T) "c = tab_ch" "c \<noteq> quote_ch" "c \<noteq> bslash_ch" "c \<noteq> nl_ch"
  | (R) "c = cr_ch" "c \<noteq> quote_ch" "c \<noteq> bslash_ch" "c \<noteq> nl_ch" "c \<noteq> tab_ch"
  | (P) "is_printable_ascii c" "c \<noteq> quote_ch" "c \<noteq> bslash_ch"
        "c \<noteq> nl_ch" "c \<noteq> tab_ch" "c \<noteq> cr_ch"
  | (H) "\<not> is_printable_ascii c" "c \<noteq> quote_ch" "c \<noteq> bslash_ch"
        "c \<noteq> nl_ch" "c \<noteq> tab_ch" "c \<noteq> cr_ch"
    by blast
  then show ?thesis
  proof cases
    case Q
    then show ?thesis by (simp add: escape_mlir_char_def unescape_mlir_char_def)
  next
    case B
    then show ?thesis by (simp add: escape_mlir_char_def unescape_mlir_char_def)
  next
    case N
    then show ?thesis by (simp add: escape_mlir_char_def unescape_mlir_char_def)
  next
    case T
    then show ?thesis by (simp add: escape_mlir_char_def unescape_mlir_char_def)
  next
    case R
    then show ?thesis by (simp add: escape_mlir_char_def unescape_mlir_char_def)
  next
    case P
    then show ?thesis by (simp add: escape_mlir_char_def)
  next
    case H
    have lt1: "?n div 16 < 16" and lt2: "?n mod 16 < 16"
      using of_char_lt_256[of c] by arith+
    have eq_c: "char_of (?n div 16 * 16 + ?n mod 16) = c"
    proof -
      have "?n div 16 * 16 + ?n mod 16 = ?n" by arith
      then show ?thesis by simp
    qed
    from H lt1 lt2 show ?thesis
      by (cases "lex_string_body cs")
         (simp_all add: escape_mlir_char_def unescape_hex_char_none eq_c split: prod.split)
  qed
qed

lemma lex_string_body_escape:
  "lex_string_body (escape_mlir_str s @ quote_ch # cs) = Some (s, cs)"
proof (induction s)
  case Nil
  then show ?case by (simp add: escape_mlir_str_def)
next
  case (Cons c s)
  have "escape_mlir_str (c # s) @ quote_ch # cs =
        escape_mlir_char c @ (escape_mlir_str s @ quote_ch # cs)"
    by (simp add: escape_mlir_str_def)
  with Cons.IH lex_string_body_escape_char show ?case by simp
qed

lemma lex_char_concrete[simp]:
  "\<not> is_ws_char (CHR ''/'')"
  "\<not> is_ws_char (CHR ''-'')"
  "\<not> is_ws_char (CHR ''>'')"
  "\<not> is_ws_char (CHR ''%'')"
  "\<not> is_ws_char quote_ch"
  "\<not> is_digit_char (CHR ''-'')"
  "\<not> is_digit_char (CHR ''%'')"
  "\<not> is_digit_char (CHR ''/'')"
  "\<not> is_digit_char quote_ch"
  "\<not> is_digit_char (CHR '' '')"
  "\<not> is_digit_char (CHR '','')"
  "\<not> is_digit_char (CHR ''>'')"
  "\<not> is_digit_char (CHR ''}'' )"
  "\<not> is_digit_char (CHR '')'' )"
  "\<not> is_digit_char (CHR '':'' )"
  "\<not> is_digit_char (CHR ''='' )"
  "\<not> is_punct_char (CHR ''-'')"
  "\<not> is_punct_char (CHR ''%'')"
  "\<not> is_punct_char (CHR ''/'')"
  "\<not> is_punct_char quote_ch"
  "is_punct_char (CHR ''('')"
  "is_punct_char (CHR '')'')"
  "is_punct_char (CHR ''{'')"
  "is_punct_char (CHR ''}'')"
  "is_punct_char (CHR ''<'')"
  "is_punct_char (CHR ''>'')"
  "is_punct_char (CHR '','')"
  "is_punct_char (CHR '':'')"
  "is_punct_char (CHR ''='')"
  "is_punct_char (CHR ''!'')"
  "is_punct_char (CHR ''#'')"
  "\<not> is_ident_char (CHR '' '')"
  "\<not> is_ident_char nl_ch"
  "\<not> is_ident_char (CHR '','')"
  "\<not> is_ident_char (CHR '')'')"
  "\<not> is_ident_char (CHR ''>'')"
  "\<not> is_ident_char (CHR ''<'')"
  "\<not> is_ident_char (CHR '':'' )"
  "\<not> is_ident_char (CHR ''='' )"
  "\<not> is_ident_char (CHR ''}'' )"
  "\<not> is_ssa_char (CHR '' '')"
  "\<not> is_ssa_char nl_ch"
  "\<not> is_ssa_char (CHR '','')"
  "\<not> is_ssa_char (CHR '')'')"
  "\<not> is_ssa_char (CHR ''='')"
  unfolding is_ws_char_def tab_ch_def nl_ch_def cr_ch_def quote_ch_def
    is_punct_char_def is_digit_char_def is_ssa_char_def is_ident_char_def is_alpha_char_def
  by (simp_all add: of_char_of of_char_eq_iff[where 'a=nat, symmetric])

lemma lex_punct_disj:
  "is_punct_char c \<Longrightarrow> \<not> is_ws_char c \<and> c \<noteq> CHR ''/'' \<and> c \<noteq> CHR ''-'' \<and> c \<noteq> CHR ''%'' \<and> c \<noteq> quote_ch"
  unfolding is_punct_char_def is_ws_char_def tab_ch_def nl_ch_def cr_ch_def quote_ch_def
  by (auto simp: of_char_of of_char_eq_iff[where 'a=nat, symmetric])

lemma lex_digit_disj:
  "is_digit_char c \<Longrightarrow> \<not> is_ws_char c \<and> \<not> is_punct_char c \<and> c \<noteq> CHR ''/'' \<and> c \<noteq> CHR ''-'' \<and> c \<noteq> CHR ''%'' \<and> c \<noteq> quote_ch"
  unfolding is_digit_char_def is_punct_char_def is_ws_char_def tab_ch_def nl_ch_def cr_ch_def quote_ch_def
  by (auto simp: of_char_of of_char_eq_iff[where 'a=nat, symmetric])

lemma lex_ident_disj:
  "is_ident_start c \<Longrightarrow> \<not> is_ws_char c \<and> \<not> is_digit_char c \<and> \<not> is_punct_char c \<and> c \<noteq> CHR ''/'' \<and> c \<noteq> CHR ''-'' \<and> c \<noteq> CHR ''%'' \<and> c \<noteq> quote_ch"
  unfolding is_ident_start_def is_alpha_char_def is_digit_char_def is_punct_char_def is_ws_char_def
    tab_ch_def nl_ch_def cr_ch_def quote_ch_def
  by (auto simp: of_char_of of_char_eq_iff[where 'a=nat, symmetric])

section \<open>Lexer Stepping and Token-Stream Lemmas\<close>

lemma lex_mlir_nil[simp]: "lex_mlir [] = Some []"
  by (subst lex_mlir.simps) simp

lemma lex_mlir_ws:
  "is_ws_char c \<Longrightarrow> lex_mlir (c # cs) = lex_mlir cs"
  by (subst lex_mlir.simps) simp

lemma lex_mlir_ws_str:
  "\<forall>c \<in> set ws. is_ws_char c \<Longrightarrow> lex_mlir (ws @ cs) = lex_mlir cs"
  by (induction ws) (simp_all add: lex_mlir_ws)

lemma lex_mlir_char_tok:
  assumes "is_punct_char c"
  shows "lex_mlir (c # cs) = map_option (Cons (MTPunct c)) (lex_mlir cs)"
  using assms lex_punct_disj[OF assms]
  by (subst lex_mlir.simps) simp

lemma lex_mlir_arrow:
  "lex_mlir (''->'' @ cs) = map_option (Cons MTArrow) (lex_mlir cs)"
  by (subst lex_mlir.simps) simp

lemma lex_mlir_minus:
  "cs = [] \<or> hd cs \<noteq> CHR ''>'' \<Longrightarrow>
   lex_mlir (''-'' @ cs) = map_option (Cons MTMinus) (lex_mlir cs)"
  by (cases cs; subst lex_mlir.simps; simp)

lemma lex_mlir_ssa:
  assumes "wf_ssa_name s" "cs = [] \<or> \<not> is_ssa_char (hd cs)"
  shows "lex_mlir (''%'' @ s @ cs) = map_option (Cons (MTSSA s)) (lex_mlir cs)"
proof -
  from assms(1) have s_ne: "s \<noteq> []" and s_ch: "\<forall>c \<in> set s. is_ssa_char c"
    unfolding wf_ssa_name_def by auto
  have tw: "take_while is_ssa_char (s @ cs) = (s, cs)"
    by (rule take_while_append[OF s_ch assms(2)])
  show ?thesis
    using s_ne tw
    by (subst lex_mlir.simps) simp
qed

lemma lex_mlir_str:
  "lex_mlir (quote_mlir_str s @ cs) = map_option (Cons (MTString s)) (lex_mlir cs)"
  using lex_string_body_escape[of s cs]
  unfolding quote_mlir_str_def
  by (subst lex_mlir.simps) (cases "lex_mlir cs"; simp)

lemma lex_mlir_nat:
  assumes "cs = [] \<or> \<not> is_digit_char (hd cs)"
  shows "lex_mlir (print_nat n @ cs) = map_option (Cons (MTNat n)) (lex_mlir cs)"
proof -
  obtain d ds where d_eq: "print_nat n = d # ds"
    using print_nat_nonempty[of n] by (cases "print_nat n") auto
  from print_nat_digits[of n] d_eq have d_dig: "is_digit_char d"
    and ds_dig: "\<forall>c \<in> set ds. is_digit_char c" by (simp_all add: list_all_iff)
  have tw: "take_while is_digit_char (ds @ cs) = (ds, cs)"
    by (rule take_while_append[OF ds_dig assms])
  have nat_eq: "nat_of_digits (d # ds) = n"
    using d_eq nat_of_digits_print_nat[of n] by simp
  show ?thesis
    using d_eq d_dig lex_digit_disj[OF d_dig] tw nat_eq
    by (subst lex_mlir.simps) simp
qed

lemma lex_mlir_nat_0[simp]:
  "cs = [] \<or> \<not> is_digit_char (hd cs) \<Longrightarrow>
   lex_mlir (CHR ''0'' # cs) = map_option (Cons (MTNat 0)) (lex_mlir cs)"
  using lex_mlir_nat[of cs 0] by (simp add: print_nat_def)

lemma lex_mlir_int:
  assumes "cs = [] \<or> \<not> is_digit_char (hd cs)"
  shows "lex_mlir (print_int i @ cs) =
    (if i < 0 then map_option (\<lambda>ts. MTMinus # MTNat (nat (- i)) # ts) (lex_mlir cs)
     else map_option (Cons (MTNat (nat i))) (lex_mlir cs))"
proof (cases "i < 0")
  case True
  obtain d ds where d_eq: "print_nat (nat (- i)) = d # ds"
    using print_nat_nonempty[of "nat (- i)"] by (cases "print_nat (nat (- i))") auto
  from print_nat_digits[of "nat (- i)"] d_eq have "is_digit_char d" by simp
  then have not_gt: "d \<noteq> CHR ''>''" by (auto simp: is_digit_char_def)
  from True d_eq not_gt lex_mlir_minus[of "print_nat (nat (- i)) @ cs"] lex_mlir_nat[OF assms, of "nat (- i)"]
  show ?thesis by (auto simp: print_int_def option.map_comp o_def)
next
  case False
  with lex_mlir_nat[OF assms, of "nat i"] show ?thesis
    by (simp add: print_int_def)
qed

lemma lex_mlir_ident:
  assumes "is_valid_mlir_ident s"
          "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (s @ cs) = map_option (Cons (MTIdent s)) (lex_mlir cs)"
proof -
  from assms(1) obtain c xs where s_eq: "s = c # xs" and c_start: "is_ident_start c"
    and xs_ch: "\<forall>x \<in> set xs. is_ident_char x"
    unfolding is_valid_mlir_ident_def by (cases s) auto
  have tw: "take_while is_ident_char (xs @ cs) = (xs, cs)"
    by (rule take_while_append[OF xs_ch assms(2)])
  show ?thesis
    using s_eq c_start lex_ident_disj[OF c_start] tw
    by (subst lex_mlir.simps) simp
qed

section \<open>Token Representation and Lexer Round-Trip\<close>

fun toks_of_scalar_ty :: "scalar_ty \<Rightarrow> mlir_tok list" where
  "toks_of_scalar_ty TReal = vdist_real_ty_toks"
| "toks_of_scalar_ty TDist = vdist_dist_ty_toks"

fun toks_of_ty :: "ty \<Rightarrow> mlir_tok list" where
  "toks_of_ty (TScalar st) = toks_of_scalar_ty st"
| "toks_of_ty (TVec sts) =
     [MTBang, MTIdent ''vdist.vec'', MTLAngle] @
     tl (concat (map (\<lambda>st. MTComma # toks_of_scalar_ty st) sts)) @ [MTRAngle]"

definition toks_of_memref_ty :: "ty \<Rightarrow> mlir_tok list" where
  "toks_of_memref_ty t = [MTIdent ''memref'', MTLAngle] @ toks_of_ty t @ [MTRAngle]"

definition toks_of_int :: "int \<Rightarrow> mlir_tok list" where
  "toks_of_int i = (if i < 0 then [MTMinus, MTNat (nat (- i))] else [MTNat (nat i)])"

definition toks_of_rat :: "rat \<Rightarrow> mlir_tok list" where
  "toks_of_rat r = (let (n, d) = quotient_of r in
     [MTHash, MTIdent ''vdist.rat'', MTLAngle] @
     toks_of_int n @ [MTComma] @ toks_of_int d @ [MTRAngle])"

definition toks_of_ir_op :: "(ssa \<Rightarrow> ty option) \<Rightarrow> (ssa \<Rightarrow> ty option) \<Rightarrow> ir_op \<Rightarrow> mlir_tok list" where
  "toks_of_ir_op ssa_tys slot_tys op =
     (case op of
        IRAlloca dst t \<Rightarrow>
          [MTSSA dst, MTEq, MTString ''memref.alloca'', MTLParen, MTRParen] @
          alloca_attrs_toks @ [MTColon, MTLParen, MTRParen, MTArrow] @
          toks_of_memref_ty t
      | IRStore val slot \<Rightarrow>
          [MTString ''memref.store'', MTLParen, MTSSA val, MTComma, MTSSA slot, MTRParen,
           MTColon, MTLParen] @ toks_of_ty (lookup_ty ssa_tys val) @ [MTComma] @
          toks_of_memref_ty (lookup_ty slot_tys slot) @ mlir_void_sig_toks
      | IRLoad dst slot t \<Rightarrow>
          [MTSSA dst, MTEq, MTString ''memref.load'', MTLParen, MTSSA slot, MTRParen,
           MTColon, MTLParen] @ toks_of_memref_ty t @ [MTRParen, MTArrow] @ toks_of_ty t
      | IRConst dst r \<Rightarrow>
          [MTSSA dst, MTEq, MTString ''vdist.const'', MTLParen, MTRParen,
           MTLAngle, MTLBrace, MTIdent ''value'', MTEq] @ toks_of_rat r @
          [MTRBrace, MTRAngle, MTColon, MTLParen, MTRParen, MTArrow] @ vdist_real_ty_toks
      | IRDist dst law \<Rightarrow>
          [MTSSA dst, MTEq, MTString ''vdist.dist'', MTLParen, MTRParen,
           MTLAngle, MTLBrace, MTIdent ''law'', MTEq, MTString law,
           MTRBrace, MTRAngle, MTColon, MTLParen, MTRParen, MTArrow] @ vdist_dist_ty_toks
      | IROp dst bop l r res_t \<Rightarrow>
          [MTSSA dst, MTEq, MTString (print_binop_name bop), MTLParen,
           MTSSA l, MTComma, MTSSA r, MTRParen, MTColon, MTLParen] @
          toks_of_ty (lookup_ty ssa_tys l) @ [MTComma] @
          toks_of_ty (lookup_ty ssa_tys r) @ [MTRParen, MTArrow] @ toks_of_ty res_t
      | IRDot dst l r res_t \<Rightarrow>
          [MTSSA dst, MTEq, MTString ''vdist.dot'', MTLParen,
           MTSSA l, MTComma, MTSSA r, MTRParen, MTColon, MTLParen] @
          toks_of_ty (lookup_ty ssa_tys l) @ [MTComma] @
          toks_of_ty (lookup_ty ssa_tys r) @ [MTRParen, MTArrow] @ toks_of_ty res_t
      | IRVec dst elems res_t \<Rightarrow>
          [MTSSA dst, MTEq, MTString ''vdist.vec'', MTLParen] @
          tl (concat (map (\<lambda>e. [MTComma, MTSSA e]) elems)) @
          [MTRParen, MTColon, MTLParen] @
          tl (concat (map (\<lambda>e. MTComma # toks_of_ty (lookup_ty ssa_tys e)) elems)) @
          [MTRParen, MTArrow] @ toks_of_ty res_t
      | IRExtract dst v idx res_t \<Rightarrow>
          [MTSSA dst, MTEq, MTString ''vdist.extract'', MTLParen, MTSSA v, MTRParen,
           MTLAngle, MTLBrace, MTIdent ''index'', MTEq, MTNat idx, MTColon, MTIdent ''i64'',
           MTRBrace, MTRAngle, MTColon, MTLParen] @
          toks_of_ty (lookup_ty ssa_tys v) @ [MTRParen, MTArrow] @ toks_of_ty res_t
      | IRInstance dst x \<Rightarrow>
          [MTSSA dst, MTEq, MTString ''vdist.instance'', MTLParen, MTSSA x, MTRParen,
           MTColon, MTLParen] @ vdist_dist_ty_toks @ [MTRParen, MTArrow] @ vdist_dist_ty_toks)"

fun toks_of_ir_ops :: "(ssa \<Rightarrow> ty option) \<Rightarrow> (ssa \<Rightarrow> ty option) \<Rightarrow> ir_op list \<Rightarrow> mlir_tok list" where
  "toks_of_ir_ops _ _ [] = []"
| "toks_of_ir_ops ssa_tys slot_tys (op # ops) =
     (let (ssa_tys', slot_tys') = step_ir_tys (ssa_tys, slot_tys) op in
      toks_of_ir_op ssa_tys slot_tys op @ toks_of_ir_ops ssa_tys' slot_tys' ops)"

definition toks_of_ir_prog :: "ir_prog \<Rightarrow> mlir_tok list" where
  "toks_of_ir_prog p =
     (case p of
        IRProg ops ret_ssa ret_ty \<Rightarrow>
          mlir_prog_header_toks @
          [MTLAngle, MTLBrace, MTIdent ''function_type'', MTEq, MTLParen, MTRParen, MTArrow] @
          toks_of_ty ret_ty @
          [MTComma, MTIdent ''sym_name'', MTEq, MTString ''main'',
           MTRBrace, MTRAngle, MTLParen, MTLBrace] @
          toks_of_ir_ops Map.empty Map.empty ops @
          [MTString ''vdist.return'', MTLParen, MTSSA ret_ssa, MTRParen,
           MTColon, MTLParen] @ toks_of_ty ret_ty @ mlir_prog_trailer_toks)"

lemma lex_mlir_print_scalar_ty:
  assumes "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (print_scalar_ty st @ cs) =
           map_option (\<lambda>ts. toks_of_scalar_ty st @ ts) (lex_mlir cs)"
proof (cases st)
  case TReal
  have id: "is_valid_mlir_ident ''vdist.real''"
    by (auto simp: is_valid_mlir_ident_def is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
  show ?thesis
    using TReal lex_mlir_char_tok[of "CHR ''!''"] lex_mlir_ident[OF id assms]
    by (simp add: vdist_real_ty_toks_def option.map_comp o_def)
next
  case TDist
  have id1: "is_valid_mlir_ident ''vdist.dist''"
   and id2: "is_valid_mlir_ident ''vdist.real''"
    by (auto simp: is_valid_mlir_ident_def is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
  have ni1: "''<!vdist.real>'' @ cs = [] \<or> \<not> is_ident_char (hd (''<!vdist.real>'' @ cs))"
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  have ni2: "''>'' @ cs = [] \<or> \<not> is_ident_char (hd (''>'' @ cs))"
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  show ?thesis
    using TDist
      lex_mlir_char_tok[of "CHR ''!''"]
      lex_mlir_ident[OF id1 ni1]
      lex_mlir_char_tok[of "CHR ''<''"]
      lex_mlir_ident[OF id2 ni2]
      lex_mlir_char_tok[of "CHR ''>''"]
    by (simp add: vdist_dist_ty_toks_def option.map_comp o_def)
qed

lemma lex_mlir_join_scalar_tys:
  assumes "sts \<noteq> []" "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (join_sep '', '' (map print_scalar_ty sts) @ cs) =
           map_option (\<lambda>ts. tl (concat (map (\<lambda>st. MTComma # toks_of_scalar_ty st) sts)) @ ts)
             (lex_mlir cs)"
  using assms
proof (induction sts)
  case Nil
  then show ?case by simp
next
  case (Cons st sts')
  show ?case
  proof (cases sts')
    case Nil
    with Cons.prems(2) show ?thesis
      by (simp add: lex_mlir_print_scalar_ty)
  next
    case (Cons st2 sts'')
    have jc: "join_sep '', '' (map print_scalar_ty (st # st2 # sts'')) @ cs =
              print_scalar_ty st @ '', '' @ join_sep '', '' (map print_scalar_ty (st2 # sts'')) @ cs"
      by simp
    have ni: "'', '' @ join_sep '', '' (map print_scalar_ty (st2 # sts'')) @ cs = [] \<or>
              \<not> is_ident_char (hd ('', '' @ join_sep '', '' (map print_scalar_ty (st2 # sts'')) @ cs))"
      by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
    have ws: "is_ws_char (CHR '' '')" by simp
    have IH: "lex_mlir (join_sep '', '' (map print_scalar_ty (st2 # sts'')) @ cs) =
              map_option (\<lambda>ts. tl (concat (map (\<lambda>st. MTComma # toks_of_scalar_ty st) (st2 # sts''))) @ ts)
                (lex_mlir cs)"
      using Cons.IH Cons Cons.prems(2) by simp
    show ?thesis
      unfolding Cons jc
      using lex_mlir_print_scalar_ty[OF ni, of st]
        lex_mlir_char_tok[of "CHR '',''"] lex_mlir_ws[OF ws] IH
      by (simp add: option.map_comp o_def)
  qed
qed

lemma lex_mlir_print_ty:
  assumes "wf_ty t" "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (print_ty t @ cs) = map_option (\<lambda>ts. toks_of_ty t @ ts) (lex_mlir cs)"
proof (cases t)
  case (TScalar st)
  with assms show ?thesis by (simp add: lex_mlir_print_scalar_ty)
next
  case (TVec sts)
  with assms(1) have sts_ne: "sts \<noteq> []" by simp
  have id: "is_valid_mlir_ident ''vdist.vec''"
    by (auto simp: is_valid_mlir_ident_def is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
  have ni1: "''<'' @ join_sep '', '' (map print_scalar_ty sts) @ ''>'' @ cs = [] \<or>
             \<not> is_ident_char (hd (''<'' @ join_sep '', '' (map print_scalar_ty sts) @ ''>'' @ cs))"
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  have ni2: "''>'' @ cs = [] \<or> \<not> is_ident_char (hd (''>'' @ cs))"
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  show ?thesis
    using TVec
      lex_mlir_char_tok[of "CHR ''!''"]
      lex_mlir_ident[OF id ni1]
      lex_mlir_char_tok[of "CHR ''<''"]
      lex_mlir_join_scalar_tys[OF sts_ne ni2]
      lex_mlir_char_tok[of "CHR ''>''"]
    by (simp add: option.map_comp o_def)
qed

lemma lex_mlir_print_memref_ty:
  assumes "wf_ty t"
  shows "lex_mlir (print_memref_ty t @ cs) =
           map_option (\<lambda>ts. toks_of_memref_ty t @ ts) (lex_mlir cs)"
proof -
  have id: "is_valid_mlir_ident ''memref''"
    by (auto simp: is_valid_mlir_ident_def is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
  have ni1: "''<'' @ print_ty t @ ''>'' @ cs = [] \<or>
             \<not> is_ident_char (hd (''<'' @ print_ty t @ ''>'' @ cs))"
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  have ni2: "''>'' @ cs = [] \<or> \<not> is_ident_char (hd (''>'' @ cs))"
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  show ?thesis
    using lex_mlir_ident[OF id ni1]
      lex_mlir_char_tok[of "CHR ''<''"]
      lex_mlir_print_ty[OF assms ni2]
      lex_mlir_char_tok[of "CHR ''>''"]
    by (simp add: print_memref_ty_def toks_of_memref_ty_def option.map_comp o_def)
qed

lemma lex_mlir_print_mlir_rat_attr:
  "lex_mlir (print_mlir_rat_attr r @ cs) = map_option (\<lambda>ts. toks_of_rat r @ ts) (lex_mlir cs)"
proof -
  obtain n d where nd: "quotient_of r = (n, d)" by (cases "quotient_of r") auto
  have id: "is_valid_mlir_ident ''vdist.rat''"
    by (auto simp: is_valid_mlir_ident_def is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
  have ni1: "''<'' @ print_int n @ '', '' @ print_int d @ ''>'' @ cs = [] \<or>
             \<not> is_ident_char (hd (''<'' @ print_int n @ '', '' @ print_int d @ ''>'' @ cs))"
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  have ndig1: "'', '' @ print_int d @ ''>'' @ cs = [] \<or>
               \<not> is_digit_char (hd ('', '' @ print_int d @ ''>'' @ cs))"
    by (auto simp: is_digit_char_def)
  have ndig2: "''>'' @ cs = [] \<or> \<not> is_digit_char (hd (''>'' @ cs))"
    by (auto simp: is_digit_char_def)
  have ws: "is_ws_char (CHR '' '')" by simp
  show ?thesis
    using nd
      lex_mlir_char_tok[of "CHR ''#''"]
      lex_mlir_ident[OF id ni1]
      lex_mlir_char_tok[of "CHR ''<''"]
      lex_mlir_int[OF ndig1, of n]
      lex_mlir_char_tok[of "CHR '',''"]
      lex_mlir_ws[OF ws]
      lex_mlir_int[OF ndig2, of d]
      lex_mlir_char_tok[of "CHR ''>''"]
    by (simp add: print_mlir_rat_attr_def toks_of_rat_def toks_of_int_def option.map_comp o_def)
qed

lemma wf_ir_op_step_tys:
  "wf_ir_op_step (ssa_tys, slot_tys) op = Some env' \<Longrightarrow>
   env' = step_ir_tys (ssa_tys, slot_tys) op"
  by (cases op)
     (auto simp: wf_ir_op_step_def step_ir_tys_def
        split: option.splits ty.splits scalar_ty.splits if_splits)

lemma wf_env_upd:
  assumes "\<forall>x \<in> dom m. wf_ssa_name x \<and> (\<exists>t. m x = Some t \<and> wf_ty t)"
          "wf_ssa_name k" "wf_ty v"
  shows "\<forall>x \<in> dom (m(k \<mapsto> v)). wf_ssa_name x \<and> (\<exists>t. (m(k \<mapsto> v)) x = Some t \<and> wf_ty t)"
  using assms by auto

lemma wf_ir_op_step_ssa_wf:
  assumes "wf_ir_op_step (ssa_tys, slot_tys) op = Some (ssa_tys', slot_tys')"
          "\<forall>x \<in> dom ssa_tys. wf_ssa_name x \<and> (\<exists>t. ssa_tys x = Some t \<and> wf_ty t)"
          "\<forall>x \<in> dom slot_tys. wf_ssa_name x \<and> (\<exists>t. slot_tys x = Some t \<and> wf_ty t)"
  shows "(\<forall>x \<in> dom ssa_tys'. wf_ssa_name x \<and> (\<exists>t. ssa_tys' x = Some t \<and> wf_ty t)) \<and>
         (\<forall>x \<in> dom slot_tys'. wf_ssa_name x \<and> (\<exists>t. slot_tys' x = Some t \<and> wf_ty t))"
proof (cases op)
  case (IRAlloca slot \<tau>)
  with assms(1) have wfn: "wf_ssa_name slot" and wft: "wf_ty \<tau>"
    and eq: "ssa_tys' = ssa_tys" "slot_tys' = slot_tys(slot \<mapsto> \<tau>)"
    by (auto simp: wf_ir_op_step_def fresh_ssa_def split: if_splits)
  show ?thesis unfolding eq using assms(2) wf_env_upd[OF assms(3) wfn wft] by blast
next
  case (IRStore val slot)
  with assms(1) have eq: "ssa_tys' = ssa_tys" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
  show ?thesis unfolding eq using assms(2,3) by blast
next
  case (IRLoad dst slot \<tau>)
  with assms(1) have wfn: "wf_ssa_name dst" and wft: "wf_ty \<tau>"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> \<tau>)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def fresh_ssa_def split: option.splits if_splits)
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRConst dst r)
  with assms(1) have wfn: "wf_ssa_name dst"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> TScalar TReal)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def fresh_ssa_def split: if_splits)
  have wft: "wf_ty (TScalar TReal)" by simp
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRDist dst law)
  with assms(1) have wfn: "wf_ssa_name dst"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> TScalar TDist)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def fresh_ssa_def split: if_splits)
  have wft: "wf_ty (TScalar TDist)" by simp
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IROp dst bop l r res_ty)
  with assms(1) have wfn: "wf_ssa_name dst" and wft: "wf_ty res_ty"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> res_ty)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def fresh_ssa_def split: option.splits if_splits)
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRDot dst l r res_ty)
  with assms(1) have wfn: "wf_ssa_name dst" and wft: "wf_ty res_ty"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> res_ty)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def fresh_ssa_def split: option.splits ty.splits if_splits)
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRVec dst elems res_ty)
  with assms(1) have wfn: "wf_ssa_name dst" and wft: "wf_ty res_ty"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> res_ty)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def fresh_ssa_def split: if_splits)
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRExtract dst v idx res_ty)
  with assms(1) have wfn: "wf_ssa_name dst" and wft: "wf_ty res_ty"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> res_ty)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def fresh_ssa_def split: option.splits ty.splits if_splits)
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRInstance dst src)
  with assms(1) have wfn: "wf_ssa_name dst"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> TScalar TDist)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def fresh_ssa_def split: option.splits ty.splits scalar_ty.splits if_splits)
  have wft: "wf_ty (TScalar TDist)" by simp
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
qed

lemma pct_append_eq_Cons[simp]:
  "((@) ''%'') = ((#) (CHR ''%''))"
  by (intro ext) simp

lemma lex_mlir_join_ssa_list:
  assumes "elems \<noteq> []" "\<forall>e \<in> set elems. wf_ssa_name e"
          "cs = [] \<or> \<not> is_ssa_char (hd cs)"
  shows "lex_mlir (join_sep '', '' (map (\<lambda>e. ''%'' @ e) elems) @ cs) =
           map_option (\<lambda>ts. tl (concat (map (\<lambda>e. [MTComma, MTSSA e]) elems)) @ ts)
             (lex_mlir cs)"
  using assms
proof (induction elems)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases es)
    case Nil
    from Cons.prems(2) have wf_e: "wf_ssa_name e" by simp
    show ?thesis
      unfolding Nil using lex_mlir_ssa[OF wf_e Cons.prems(3)] by simp
  next
    case (Cons e2 es')
    have jc: "join_sep '', '' (map (\<lambda>e. ''%'' @ e) (e # e2 # es')) @ cs =
              (''%'' @ e) @ '', '' @ join_sep '', '' (map (\<lambda>e. ''%'' @ e) (e2 # es')) @ cs"
      by simp
    have ns: "'', '' @ join_sep '', '' (map (\<lambda>e. ''%'' @ e) (e2 # es')) @ cs = [] \<or>
              \<not> is_ssa_char (hd ('', '' @ join_sep '', '' (map (\<lambda>e. ''%'' @ e) (e2 # es')) @ cs))"
      by (auto simp: is_ssa_char_def is_alpha_char_def is_digit_char_def)
    have ws: "is_ws_char (CHR '' '')" by simp
    from Cons.prems(2) have wf_e: "wf_ssa_name e" and wf_es: "\<forall>x \<in> set (e2 # es'). wf_ssa_name x"
      using Cons by simp_all
    have IH: "lex_mlir (join_sep '', '' (map (\<lambda>e. ''%'' @ e) (e2 # es')) @ cs) =
              map_option (\<lambda>ts. tl (concat (map (\<lambda>e. [MTComma, MTSSA e]) (e2 # es'))) @ ts)
                (lex_mlir cs)"
      using Cons.IH wf_es Cons.prems(3) Cons by simp
    have map_eq: "map (\<lambda>e. ''%'' @ e) es' = map ((#) (CHR ''%'')) es'"
      by simp
    show ?thesis
      unfolding Cons jc
      using lex_mlir_ssa[OF wf_e ns]
        lex_mlir_char_tok[of "CHR '',''"] lex_mlir_ws[OF ws] IH map_eq
      by (simp add: option.map_comp o_def)
  qed
qed

lemma lex_mlir_join_lookup_tys:
  assumes "elems \<noteq> []" "\<forall>e \<in> set elems. \<exists>t. ssa_tys e = Some t \<and> wf_ty t"
          "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (join_sep '', '' (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) elems) @ cs) =
           map_option (\<lambda>ts. tl (concat (map (\<lambda>e. MTComma # toks_of_ty (lookup_ty ssa_tys e)) elems)) @ ts)
             (lex_mlir cs)"
  using assms
proof (induction elems)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  from Cons.prems(2) obtain te where te: "ssa_tys e = Some te" "wf_ty te" by auto
  have wf_lk: "wf_ty (lookup_ty ssa_tys e)" using te by (simp add: lookup_ty_def)
  show ?case
  proof (cases es)
    case Nil
    with Cons.prems(3) wf_lk show ?thesis
      by (simp add: lex_mlir_print_ty)
  next
    case (Cons e2 es')
    have jc: "join_sep '', '' (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) (e # e2 # es')) @ cs =
              print_ty (lookup_ty ssa_tys e) @ '', '' @
              join_sep '', '' (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) (e2 # es')) @ cs"
      by simp
    have ni: "'', '' @ join_sep '', '' (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) (e2 # es')) @ cs = [] \<or>
              \<not> is_ident_char (hd ('', '' @ join_sep '', '' (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) (e2 # es')) @ cs))"
      by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
    have ws: "is_ws_char (CHR '' '')" by simp
    from Cons.prems(2) have wf_es: "\<forall>x \<in> set (e2 # es'). \<exists>t. ssa_tys x = Some t \<and> wf_ty t"
      using Cons by simp_all
    have IH: "lex_mlir (join_sep '', '' (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) (e2 # es')) @ cs) =
              map_option (\<lambda>ts. tl (concat (map (\<lambda>e. MTComma # toks_of_ty (lookup_ty ssa_tys e)) (e2 # es'))) @ ts)
                (lex_mlir cs)"
      using Cons.IH wf_es Cons.prems(3) Cons by simp
    show ?thesis
      unfolding Cons jc
      using lex_mlir_print_ty[OF wf_lk ni]
        lex_mlir_char_tok[of "CHR '',''"] lex_mlir_ws[OF ws] IH
      by (simp add: option.map_comp o_def)
  qed
qed

lemma lex_mlir_print_ir_op:
  assumes "wf_ir_op_step (ssa_tys, slot_tys) op = Some env'"
          "\<forall>x \<in> dom ssa_tys. wf_ssa_name x \<and> (\<exists>t. ssa_tys x = Some t \<and> wf_ty t)"
          "\<forall>x \<in> dom slot_tys. wf_ssa_name x \<and> (\<exists>t. slot_tys x = Some t \<and> wf_ty t)"
          "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (print_ir_op ssa_tys slot_tys op @ cs) =
           map_option (\<lambda>ts. toks_of_ir_op ssa_tys slot_tys op @ ts) (lex_mlir cs)"
proof -
  have ws: "is_ws_char (CHR '' '')" by simp
  have n_ssa: "c \<in> {CHR '' '', CHR ''='', CHR '','', CHR '')''} \<Longrightarrow> \<not> is_ssa_char c" for c
    by (auto simp: is_ssa_char_def is_alpha_char_def is_digit_char_def)
  have n_id: "c \<in> {CHR '' '', CHR ''='', CHR ''<'', CHR '':'', CHR ''}'', CHR '')'', CHR '',''} \<Longrightarrow>
              \<not> is_ident_char c" for c
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  have n_dig: "c \<in> {CHR '' ''} \<Longrightarrow> \<not> is_digit_char c" for c
    by (auto simp: is_digit_char_def)
  have id_ok:
    "is_valid_mlir_ident ''operandSegmentSizes''"
    "is_valid_mlir_ident ''array''"
    "is_valid_mlir_ident ''i32''"
    "is_valid_mlir_ident ''value''"
    "is_valid_mlir_ident ''vdist.real''"
    "is_valid_mlir_ident ''law''"
    "is_valid_mlir_ident ''vdist.dist''"
    "is_valid_mlir_ident ''index''"
    "is_valid_mlir_ident ''i64''"
    by (auto simp: is_valid_mlir_ident_def is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
  show ?thesis
  proof (cases op)
    case (IRAlloca dst t)
    with assms(1) have wf_dst: "wf_ssa_name dst" and wf_t: "wf_ty t"
      by (auto simp: wf_ir_op_step_def fresh_ssa_def split: if_splits)
    show ?thesis
      unfolding IRAlloca print_ir_op_def toks_of_ir_op_def alloca_attrs_toks_def
      using lex_mlir_ssa[OF wf_dst] lex_mlir_ws[OF ws] lex_mlir_char_tok
        lex_mlir_str lex_mlir_ident[of "''operandSegmentSizes''"]
        lex_mlir_ident[of "''array''"] lex_mlir_ident[of "''i32''"]
        lex_mlir_arrow lex_mlir_print_memref_ty[OF wf_t] id_ok
      by (simp add: option.map_comp o_def n_ssa n_id n_dig)
  next
    case (IRStore val slot)
    with assms(1) obtain \<tau> where s1: "ssa_tys val = Some \<tau>" and s2: "slot_tys slot = Some \<tau>"
      by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
    from s1 assms(2) have wf_v: "wf_ssa_name val" and wf_t1: "wf_ty (lookup_ty ssa_tys val)"
      by (auto simp: lookup_ty_def dom_def)
    from s2 assms(3) have wf_s: "wf_ssa_name slot" and wf_t2: "wf_ty (lookup_ty slot_tys slot)"
      by (auto simp: lookup_ty_def dom_def)
    show ?thesis
      unfolding IRStore print_ir_op_def toks_of_ir_op_def mlir_void_sig_toks_def
      using lex_mlir_str lex_mlir_char_tok lex_mlir_ssa[OF wf_v] lex_mlir_ssa[OF wf_s]
        lex_mlir_ws[OF ws] lex_mlir_print_ty[OF wf_t1] lex_mlir_print_memref_ty[OF wf_t2]
        lex_mlir_arrow
      by (simp add: option.map_comp o_def n_ssa n_id)
  next
    case (IRLoad dst slot t)
    with assms(1) have wf_dst: "wf_ssa_name dst" and wf_t: "wf_ty t"
      and sl: "slot_tys slot = Some t"
      by (auto simp: wf_ir_op_step_def fresh_ssa_def split: option.splits if_splits)
    from sl assms(3) have wf_s: "wf_ssa_name slot" by (auto simp: dom_def)
    show ?thesis
      unfolding IRLoad print_ir_op_def toks_of_ir_op_def
      using lex_mlir_ssa[OF wf_dst] lex_mlir_ws[OF ws] lex_mlir_char_tok lex_mlir_str
        lex_mlir_ssa[OF wf_s] lex_mlir_print_memref_ty[OF wf_t] lex_mlir_arrow
        lex_mlir_print_ty[OF wf_t assms(4)]
      by (simp add: option.map_comp o_def n_ssa n_id)
  next
    case (IRConst dst r)
    with assms(1) have wf_dst: "wf_ssa_name dst"
      by (auto simp: wf_ir_op_step_def fresh_ssa_def split: if_splits)
    show ?thesis
      unfolding IRConst print_ir_op_def toks_of_ir_op_def vdist_real_ty_toks_def
      using lex_mlir_ssa[OF wf_dst] lex_mlir_ws[OF ws] lex_mlir_char_tok lex_mlir_str
        lex_mlir_ident[of "''value''"] lex_mlir_print_mlir_rat_attr lex_mlir_arrow
        lex_mlir_ident[of "''vdist.real''" cs] id_ok assms(4)
      by (simp add: option.map_comp o_def n_ssa n_id)
  next
    case (IRDist dst law)
    with assms(1) have wf_dst: "wf_ssa_name dst"
      by (auto simp: wf_ir_op_step_def fresh_ssa_def split: if_splits)
    show ?thesis
      unfolding IRDist print_ir_op_def toks_of_ir_op_def vdist_dist_ty_toks_def
      using lex_mlir_ssa[OF wf_dst] lex_mlir_ws[OF ws] lex_mlir_char_tok lex_mlir_str
        lex_mlir_ident[of "''law''"] lex_mlir_arrow
        lex_mlir_ident[of "''vdist.dist''"] lex_mlir_ident[of "''vdist.real''"] id_ok
      by (simp add: option.map_comp o_def n_ssa n_id)
  next
    case (IROp dst bop l r res_t)
    with assms(1) obtain l_ty r_ty where wf_dst: "wf_ssa_name dst" and wf_res: "wf_ty res_t"
      and sl: "ssa_tys l = Some l_ty" and sr: "ssa_tys r = Some r_ty"
      by (auto simp: wf_ir_op_step_def fresh_ssa_def split: option.splits if_splits)
    from sl assms(2) have wf_l: "wf_ssa_name l" and wf_tl: "wf_ty (lookup_ty ssa_tys l)"
      by (auto simp: lookup_ty_def dom_def)
    from sr assms(2) have wf_r: "wf_ssa_name r" and wf_tr: "wf_ty (lookup_ty ssa_tys r)"
      by (auto simp: lookup_ty_def dom_def)
    show ?thesis
      unfolding IROp print_ir_op_def toks_of_ir_op_def
      using lex_mlir_ssa[OF wf_dst] lex_mlir_ws[OF ws] lex_mlir_char_tok lex_mlir_str
        lex_mlir_ssa[OF wf_l] lex_mlir_ssa[OF wf_r]
        lex_mlir_print_ty[OF wf_tl] lex_mlir_print_ty[OF wf_tr]
        lex_mlir_arrow lex_mlir_print_ty[OF wf_res assms(4)]
      by (simp add: option.map_comp o_def n_ssa n_id)
  next
    case (IRDot dst l r res_t)
    with assms(1) obtain ls rs where wf_dst: "wf_ssa_name dst" and wf_res: "wf_ty res_t"
      and sl: "ssa_tys l = Some (TVec ls)" and sr: "ssa_tys r = Some (TVec rs)"
      by (auto simp: wf_ir_op_step_def fresh_ssa_def split: option.splits ty.splits if_splits)
    from sl assms(2) have wf_l: "wf_ssa_name l" and wf_tl: "wf_ty (lookup_ty ssa_tys l)"
      by (auto simp: lookup_ty_def dom_def)
    from sr assms(2) have wf_r: "wf_ssa_name r" and wf_tr: "wf_ty (lookup_ty ssa_tys r)"
      by (auto simp: lookup_ty_def dom_def)
    show ?thesis
      unfolding IRDot print_ir_op_def toks_of_ir_op_def
      using lex_mlir_ssa[OF wf_dst] lex_mlir_ws[OF ws] lex_mlir_char_tok lex_mlir_str
        lex_mlir_ssa[OF wf_l] lex_mlir_ssa[OF wf_r]
        lex_mlir_print_ty[OF wf_tl] lex_mlir_print_ty[OF wf_tr]
        lex_mlir_arrow lex_mlir_print_ty[OF wf_res assms(4)]
      by (simp add: option.map_comp o_def n_ssa n_id)
  next
    case (IRVec dst elems res_t)
    with assms(1) have wf_dst: "wf_ssa_name dst" and elems_ne: "elems \<noteq> []" and wf_res: "wf_ty res_t"
      and all_e: "\<forall>e \<in> set elems. \<exists>\<alpha>. ssa_tys e = Some (TScalar \<alpha>)"
      by (auto simp: wf_ir_op_step_def fresh_ssa_def split: if_splits)
    from all_e assms(2) have wf_elems_ssa: "\<forall>e \<in> set elems. wf_ssa_name e"
      and wf_elems_ty: "\<forall>e \<in> set elems. \<exists>t. ssa_tys e = Some t \<and> wf_ty t"
      by (auto simp: dom_def)
    show ?thesis
      unfolding IRVec print_ir_op_def toks_of_ir_op_def
      using lex_mlir_ssa[OF wf_dst] lex_mlir_ws[OF ws] lex_mlir_char_tok lex_mlir_str
        lex_mlir_join_ssa_list[OF elems_ne wf_elems_ssa]
        lex_mlir_join_lookup_tys[OF elems_ne wf_elems_ty]
        lex_mlir_arrow lex_mlir_print_ty[OF wf_res assms(4)]
      by (simp add: option.map_comp o_def n_ssa n_id)
  next
    case (IRExtract dst v idx res_t)
    with assms(1) obtain \<alpha>s where wf_dst: "wf_ssa_name dst" and wf_res: "wf_ty res_t"
      and sv: "ssa_tys v = Some (TVec \<alpha>s)"
      by (auto simp: wf_ir_op_step_def fresh_ssa_def split: option.splits ty.splits if_splits)
    from sv assms(2) have wf_v: "wf_ssa_name v" and wf_tv: "wf_ty (lookup_ty ssa_tys v)"
      by (auto simp: lookup_ty_def dom_def)
    show ?thesis
      unfolding IRExtract print_ir_op_def toks_of_ir_op_def
      using lex_mlir_ssa[OF wf_dst] lex_mlir_ws[OF ws] lex_mlir_char_tok lex_mlir_str
        lex_mlir_ssa[OF wf_v] lex_mlir_ident[of "''index''"] lex_mlir_nat[of _ idx]
        lex_mlir_ident[of "''i64''"] lex_mlir_print_ty[OF wf_tv] lex_mlir_arrow
        lex_mlir_print_ty[OF wf_res assms(4)] id_ok
      by (simp add: option.map_comp o_def n_ssa n_id n_dig)
  next
    case (IRInstance dst x)
    with assms(1) have wf_dst: "wf_ssa_name dst" and sx: "ssa_tys x = Some (TScalar TDist)"
      by (auto simp: wf_ir_op_step_def fresh_ssa_def split: option.splits ty.splits scalar_ty.splits if_splits)
    from sx assms(2) have wf_x: "wf_ssa_name x" by (auto simp: dom_def)
    show ?thesis
      unfolding IRInstance print_ir_op_def toks_of_ir_op_def vdist_dist_ty_toks_def
      using lex_mlir_ssa[OF wf_dst] lex_mlir_ws[OF ws] lex_mlir_char_tok lex_mlir_str
        lex_mlir_ssa[OF wf_x] lex_mlir_ident[of "''vdist.dist''"]
        lex_mlir_ident[of "''vdist.real''"] lex_mlir_arrow id_ok
      by (simp add: option.map_comp o_def n_ssa n_id)
  qed
qed

lemma lex_mlir_print_ir_ops:
  assumes "wf_ir_ops (ssa_tys, slot_tys) ops = Some env'"
          "\<forall>x \<in> dom ssa_tys. wf_ssa_name x \<and> (\<exists>t. ssa_tys x = Some t \<and> wf_ty t)"
          "\<forall>x \<in> dom slot_tys. wf_ssa_name x \<and> (\<exists>t. slot_tys x = Some t \<and> wf_ty t)"
          "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (print_ir_ops ssa_tys slot_tys ops @ cs) =
           map_option (\<lambda>ts. toks_of_ir_ops ssa_tys slot_tys ops @ ts) (lex_mlir cs)"
  using assms
proof (induction ops arbitrary: ssa_tys slot_tys)
  case Nil
  then show ?case by (simp add: option.map_ident)
next
  case (Cons op ops')
  from Cons.prems(1) obtain ssa_tys' slot_tys'
    where step: "wf_ir_op_step (ssa_tys, slot_tys) op = Some (ssa_tys', slot_tys')"
      and rest: "wf_ir_ops (ssa_tys', slot_tys') ops' = Some env'"
    by (auto split: option.splits)
  have step_eq: "step_ir_tys (ssa_tys, slot_tys) op = (ssa_tys', slot_tys')"
    using wf_ir_op_step_tys[OF step] by simp
  from wf_ir_op_step_ssa_wf[OF step Cons.prems(2,3)]
  have wf_ssa': "\<forall>x \<in> dom ssa_tys'. wf_ssa_name x \<and> (\<exists>t. ssa_tys' x = Some t \<and> wf_ty t)"
   and wf_slot': "\<forall>x \<in> dom slot_tys'. wf_ssa_name x \<and> (\<exists>t. slot_tys' x = Some t \<and> wf_ty t)"
    by blast+
  have IH: "lex_mlir (print_ir_ops ssa_tys' slot_tys' ops' @ cs) =
            map_option (\<lambda>ts. toks_of_ir_ops ssa_tys' slot_tys' ops' @ ts) (lex_mlir cs)"
    by (rule Cons.IH[OF rest wf_ssa' wf_slot' Cons.prems(4)])
  have ws4: "\<forall>c \<in> set ''    ''. is_ws_char c" by simp
  have ws_nl: "is_ws_char nl_ch" by simp
  have ni_nl: "[nl_ch] @ print_ir_ops ssa_tys' slot_tys' ops' @ cs = [] \<or>
               \<not> is_ident_char (hd ([nl_ch] @ print_ir_ops ssa_tys' slot_tys' ops' @ cs))"
    by simp
  show ?case
    using lex_mlir_ws_str[OF ws4]
      lex_mlir_print_ir_op[OF step Cons.prems(2,3) ni_nl]
      lex_mlir_ws[OF ws_nl] IH step_eq
    by (simp add: option.map_comp o_def)
qed

lemma lex_mlir_print_mlir:
  assumes "wf_typed_ir_prog p"
  shows "lex_mlir (print_mlir p) = Some (toks_of_ir_prog p)"
proof -
  obtain ops ret_ssa ret_ty where p_eq: "p = IRProg ops ret_ssa ret_ty"
    by (cases p) auto
  from assms p_eq obtain ssa_tys slot_tys where
    wf_ty_ret: "wf_ty ret_ty" and
    wf_ret_ssa: "wf_ssa_name ret_ssa" and
    wf_ops: "wf_ir_ops (Map.empty, Map.empty) ops = Some (ssa_tys, slot_tys)"
    unfolding wf_typed_ir_prog_def by (auto split: option.splits)
  have ws_sp: "is_ws_char (CHR '' '')"
   and ws_nl: "is_ws_char nl_ch"
   and ws2: "\<forall>c \<in> set ''  ''. is_ws_char c"
   and ws4: "\<forall>c \<in> set ''    ''. is_ws_char c"
    by simp_all
  have id_ft: "is_valid_mlir_ident ''function_type''"
   and id_sn: "is_valid_mlir_ident ''sym_name''"
    by (auto simp: is_valid_mlir_ident_def is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
  have n_id: "c \<in> {CHR '' '', CHR ''='', CHR '',''} \<Longrightarrow> \<not> is_ident_char c" for c
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  have n_ssa: "\<not> is_ssa_char (CHR '')'')"
    by (auto simp: is_ssa_char_def is_alpha_char_def is_digit_char_def)
  have ni_ops: "''    '' @ quote_mlir_str ''vdist.return'' @ ''(%'' @ ret_ssa @ '') : ('' @
                print_ty ret_ty @ '') -> ()'' @ [nl_ch] @ ''  }) : () -> ()'' @ [nl_ch] @
                ''}) : () -> ()'' @ [nl_ch] = [] \<or>
                \<not> is_ident_char (hd (''    '' @ quote_mlir_str ''vdist.return'' @ ''(%'' @ ret_ssa @ '') : ('' @
                print_ty ret_ty @ '') -> ()'' @ [nl_ch] @ ''  }) : () -> ()'' @ [nl_ch] @
                ''}) : () -> ()'' @ [nl_ch]))"
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  have empty_dom:
    "\<forall>x \<in> dom (Map.empty :: ssa \<Rightarrow> ty option). wf_ssa_name x \<and> (\<exists>t. Map.empty x = Some t \<and> wf_ty t)"
    by simp
  show ?thesis
    unfolding p_eq print_mlir_def toks_of_ir_prog_def mlir_prog_header_toks_def mlir_prog_trailer_toks_def
    using lex_mlir_str lex_mlir_char_tok lex_mlir_ws[OF ws_sp] lex_mlir_ws[OF ws_nl]
      lex_mlir_ws_str[OF ws2] lex_mlir_ws_str[OF ws4]
      lex_mlir_ident[of "''function_type''"] lex_mlir_ident[of "''sym_name''"]
      id_ft id_sn lex_mlir_arrow lex_mlir_print_ty[OF wf_ty_ret]
      lex_mlir_print_ir_ops[OF wf_ops empty_dom empty_dom ni_ops]
      lex_mlir_ssa[OF wf_ret_ssa]
    by (simp add: option.map_comp o_def n_id n_ssa)
qed

end
