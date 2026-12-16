theory SourceLexerProofs
  imports DecimalRatProofs
begin

section \<open>Roadmap\<close>

text \<open>
  Lexer inversion for canonical \<open>SourceSyntax\<close> output:
  \<^item> \<open>safe_token_boundary\<close>: delimiter predicate preventing accidental token merging
    (such as \<open>..\<close> ranges, trailing digits, or exponent letters)
  \<^item> Stepping and whitespace rules for \<open>skip_ws_comments\<close> and \<open>lex_src\<close>
  \<^item> Per-token lexer inversion (\<open>lex_one_print_pos_decimal\<close>, \<open>lex_one_ident\<close>,
    \<open>lex_one_range\<close>, \<open>lex_one_char_punct\<close>, \<open>lex_one_binop_space\<close>, \<open>lex_one_return_space\<close>)
  \<^item> Structural token-stream definitions (\<open>toks_of_expr\<close>, \<open>toks_of_stmt\<close>, \<open>toks_of_prog\<close>)
    and full lexer inversion (\<open>lex_src_print_src\<close>)
\<close>

section \<open>Safe Token Boundary and Lexer Stepping\<close>

definition safe_token_boundary :: "string \<Rightarrow> bool" where
  "safe_token_boundary s \<longleftrightarrow>
     (s = [] \<or> hd s \<in> set '';,)]> '' \<or> hd s = nl_ch) \<and>
     \<not> (\<exists>r. dropWhile is_ws_char s = CHR ''.'' # CHR ''.'' # r)"

lemma safe_token_boundary_nil[simp]: "safe_token_boundary []"
  by (simp add: safe_token_boundary_def)

lemma safe_token_boundary_char:
  assumes "c \<in> set '';,)]>''"
  shows "safe_token_boundary (c # s)"
proof -
  have "\<not> is_ws_char c"
    using assms by (auto simp: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
  then have "dropWhile is_ws_char (c # s) = c # s" by simp
  moreover have "c \<noteq> CHR ''.''" using assms by auto
  ultimately show ?thesis using assms by (auto simp: safe_token_boundary_def)
qed

lemma safe_token_boundary_space_op:
  assumes "c \<in> set ''+-*/''"
  shows "safe_token_boundary (CHR '' '' # c # s)"
proof -
  have "\<not> is_ws_char c"
    using assms by (auto simp: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
  then have "dropWhile is_ws_char (CHR '' '' # c # s) = c # s" by simp
  moreover have "c \<noteq> CHR ''.''" using assms by auto
  ultimately show ?thesis by (auto simp: safe_token_boundary_def)
qed

lemma safe_token_boundary_space_non_dot:
  assumes "c \<noteq> CHR ''.''" "\<not> is_ws_char c"
  shows "safe_token_boundary (CHR '' '' # c # s)"
proof -
  from assms(2) have "dropWhile is_ws_char (CHR '' '' # c # s) = c # s" by simp
  with assms(1) show ?thesis by (auto simp: safe_token_boundary_def)
qed

lemma safe_token_boundary_nl_non_dot:
  assumes "c \<noteq> CHR ''.''" "\<not> is_ws_char c"
  shows "safe_token_boundary (nl_ch # c # s)"
proof -
  from assms(2) have "dropWhile is_ws_char (nl_ch # c # s) = c # s" by simp
  with assms(1) show ?thesis by (auto simp: safe_token_boundary_def)
qed

lemma safe_token_boundary_no_num_cont:
  assumes "safe_token_boundary rest"
  shows "rest = [] \<or> (\<not> is_digit_char (hd rest) \<and> hd rest \<noteq> CHR ''.'' \<and>
                      hd rest \<noteq> CHR ''e'' \<and> hd rest \<noteq> CHR ''E'' \<and> \<not> is_ident_cont (hd rest))"
proof (cases rest)
  case Nil
  then show ?thesis by simp
next
  case (Cons c cs)
  with assms have c_in:
    "c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '')'' \<or> c = CHR '']'' \<or>
     c = CHR ''>'' \<or> c = CHR '' '' \<or> c = nl_ch"
    by (auto simp: safe_token_boundary_def)
  then have "\<not> is_digit_char c \<and> c \<noteq> CHR ''.'' \<and> c \<noteq> CHR ''e'' \<and> c \<noteq> CHR ''E'' \<and> \<not> is_ident_cont c"
    unfolding is_digit_char_def is_ident_cont_def is_ident_start_def is_alpha_char_def nl_ch_def
    by (auto simp: of_char_of of_char_eq_iff[where 'a=nat, symmetric])
  with Cons show ?thesis by simp
qed

lemma skip_ws_comments_nil[simp]: "skip_ws_comments [] = []"
  by (subst skip_ws_comments.simps) simp

lemma skip_ws_comments_ws_head:
  assumes "is_ws_char c"
  shows "skip_ws_comments (c # cs) = skip_ws_comments cs"
  using assms by (subst skip_ws_comments.simps) (cases cs; simp)

lemma skip_ws_comments_non_ws_non_slash:
  assumes "\<not> is_ws_char c" "c \<noteq> CHR ''/''"
  shows "skip_ws_comments (c # cs) = c # cs"
  using assms by (subst skip_ws_comments.simps) (cases cs; simp)

lemma skip_ws_comments_slash_non_slash:
  assumes "cs = [] \<or> hd cs \<noteq> CHR ''/''"
  shows "skip_ws_comments (CHR ''/'' # cs) = CHR ''/'' # cs"
  using assms
  by (subst skip_ws_comments.simps)
     (cases cs; simp add: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)

lemma lex_src_nil[simp]: "lex_src [] = Some []"
  by (subst lex_src.simps) simp

lemma lex_src_step:
  assumes "skip_ws_comments s = s'" "s' \<noteq> []" "lex_one s' = Some (tok, rem)"
  shows "lex_src s = map_option (Cons tok) (lex_src rem)"
  using assms by (subst lex_src.simps) (cases s'; simp)

lemma lex_src_ws_head:
  assumes "is_ws_char c"
  shows "lex_src (c # cs) = lex_src cs"
  using skip_ws_comments_ws_head[OF assms, of cs]
  by (subst (1 2) lex_src.simps) (simp split: list.split option.split)

section \<open>Per-Token Lexer Inversion\<close>

lemma lex_signed_int_digits:
  assumes "ds \<noteq> []" "list_all is_digit_char ds" "rest = [] \<or> \<not> is_digit_char (hd rest)"
  shows "lex_signed_int (ds @ rest) = Some (int (nat_of_digits ds), rest)"
proof -
  from assms(1,2) obtain c cs where ds_parts: "ds = c # cs" "is_digit_char c" by (cases ds) auto
  have not_minus: "c \<noteq> CHR ''-''" using ds_parts(2) by (rule is_digit_char_disjoint)
  from takeWhile_dropWhile_eq[OF assms(2,3)] ds_parts not_minus
  show ?thesis by (simp add: lex_signed_int_def Let_def)
qed

lemma lex_signed_int_neg_digits:
  assumes "ds \<noteq> []" "list_all is_digit_char ds" "rest = [] \<or> \<not> is_digit_char (hd rest)"
  shows "lex_signed_int (CHR ''-'' # ds @ rest) = Some (- int (nat_of_digits ds), rest)"
proof -
  from takeWhile_dropWhile_eq[OF assms(2,3)] assms(1)
  show ?thesis by (simp add: lex_signed_int_def Let_def)
qed

lemma lex_signed_int_print_int:
  assumes "rest = [] \<or> \<not> is_digit_char (hd rest)"
  shows "lex_signed_int (print_int i @ rest) = Some (i, rest)"
proof (cases "i < 0")
  case True
  from lex_signed_int_neg_digits[OF print_nat_nonempty print_nat_digits assms, of "nat (- i)"] True
  show ?thesis by (simp add: print_int_def)
next
  case False
  from lex_signed_int_digits[OF print_nat_nonempty print_nat_digits assms, of "nat i"] False
  show ?thesis by (simp add: print_int_def)
qed

lemma lex_range_print_pos_decimal:
  assumes "safe_token_boundary rest"
  shows "lex_range (print_pos_decimal m k @ rest) = RangeNoMatch"
    and "lex_range (CHR ''-'' # print_pos_decimal m k @ rest) = RangeNoMatch"
proof -
  show "lex_range (print_pos_decimal m k @ rest) = RangeNoMatch"
  proof (cases "k = 0")
    case True
    from safe_token_boundary_no_num_cont[OF assms]
    have nd: "rest = [] \<or> \<not> is_digit_char (hd rest)" by auto
    from lex_signed_int_digits[OF print_nat_nonempty print_nat_digits nd, of m]
         True assms[unfolded safe_token_boundary_def]
    show ?thesis
      by (auto simp: lex_range_def print_pos_decimal_def Let_def split: list.split)
  next
    case False
    then have kp: "k > 0" by simp
    from print_pos_decimal_props(3)[OF kp, of m] obtain I F where
      dec_parts: "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "length F = k"
                 "list_all is_digit_char I" "list_all is_digit_char F" by blast
    have nd: "(CHR ''.'' # F @ rest) = [] \<or> \<not> is_digit_char (hd (CHR ''.'' # F @ rest))"
      by (simp add: is_digit_char_def)
    from lex_signed_int_digits[OF dec_parts(2,4) nd]
    have si: "lex_signed_int (print_pos_decimal m k @ rest) =
              Some (int (nat_of_digits I), CHR ''.'' # F @ rest)"
      using dec_parts(1) by simp
    from dec_parts(3) kp obtain f0 fs where f_parts: "F = f0 # fs" by (cases F) auto
    from f_parts dec_parts(5) have fd: "is_digit_char f0" by simp
    then have fnd: "f0 \<noteq> CHR ''.''" by (rule is_digit_char_disjoint)
    have nws: "\<not> is_ws_char (CHR ''.'')"
      by (simp add: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
    show ?thesis using si f_parts fnd nws
      by (simp add: lex_range_def Let_def)
  qed
  show "lex_range (CHR ''-'' # print_pos_decimal m k @ rest) = RangeNoMatch"
  proof (cases "k = 0")
    case True
    from safe_token_boundary_no_num_cont[OF assms]
    have nd: "rest = [] \<or> \<not> is_digit_char (hd rest)" by auto
    from lex_signed_int_neg_digits[OF print_nat_nonempty print_nat_digits nd, of m]
         True assms[unfolded safe_token_boundary_def]
    show ?thesis
      by (auto simp: lex_range_def print_pos_decimal_def Let_def split: list.split)
  next
    case False
    then have kp: "k > 0" by simp
    from print_pos_decimal_props(3)[OF kp, of m] obtain I F where
      dec_parts: "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "length F = k"
                 "list_all is_digit_char I" "list_all is_digit_char F" by blast
    have nd: "(CHR ''.'' # F @ rest) = [] \<or> \<not> is_digit_char (hd (CHR ''.'' # F @ rest))"
      by (simp add: is_digit_char_def)
    from lex_signed_int_neg_digits[OF dec_parts(2,4) nd]
    have si: "lex_signed_int (CHR ''-'' # print_pos_decimal m k @ rest) =
              Some (- int (nat_of_digits I), CHR ''.'' # F @ rest)"
      using dec_parts(1) by simp
    from dec_parts(3) kp obtain f0 fs where f_parts: "F = f0 # fs" by (cases F) auto
    from f_parts dec_parts(5) have fd: "is_digit_char f0" by simp
    then have fnd: "f0 \<noteq> CHR ''.''" by (rule is_digit_char_disjoint)
    have nws: "\<not> is_ws_char (CHR ''.'')"
      by (simp add: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
    show ?thesis using si f_parts fnd nws
      by (simp add: lex_range_def Let_def)
  qed
qed

lemma lex_number_str_print_pos_decimal:
  assumes "safe_token_boundary rest"
  shows "lex_number_str (print_pos_decimal m k @ rest) = Some (print_pos_decimal m k, rest)"
proof (cases "k = 0")
  case True
  from safe_token_boundary_no_num_cont[OF assms]
  have nr: "rest = [] \<or> (\<not> is_digit_char (hd rest) \<and> hd rest \<noteq> CHR ''.'' \<and> hd rest \<noteq> CHR ''e'' \<and> hd rest \<noteq> CHR ''E'')"
    by auto
  from print_nat_nonempty[of m] print_nat_digits[of m]
  obtain c cs where nat_parts: "print_nat m = c # cs" "is_digit_char c" by (cases "print_nat m") auto
  from print_nat_digits[of m] nat_parts(1) have d_cs: "list_all is_digit_char cs" by simp
  from takeWhile_dropWhile_eq[OF print_nat_digits[of m], of rest] nr
  have tw: "takeWhile is_digit_char (print_nat m @ rest) = print_nat m"
   and dw: "dropWhile is_digit_char (print_nat m @ rest) = rest" by auto
  from d_cs have tw_cs: "takeWhile is_digit_char cs = cs"
    and dw_cs: "dropWhile is_digit_char cs = []"
    by (auto simp: takeWhile_eq_all_conv dropWhile_eq_Nil_conv list_all_iff)
  show ?thesis
  proof (cases rest)
    case Nil
    with True nat_parts show ?thesis
      by (simp add: lex_number_str_def print_pos_decimal_def lex_exp_tail_def Let_def tw_cs dw_cs)
  next
    case (Cons r0 rs)
    with True nat_parts tw dw nr show ?thesis
      by (simp add: lex_number_str_def print_pos_decimal_def lex_exp_tail_def Let_def)
  qed
next
  case False
  then have kp: "k > 0" by simp
  from print_pos_decimal_props(3)[OF kp, of m] obtain I F where
    dec_parts: "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "length F = k"
               "list_all is_digit_char I" "list_all is_digit_char F" by blast
  from dec_parts(2,4) obtain i0 is' where i_parts: "I = i0 # is'" "is_digit_char i0" by (cases I) auto
  have nd_dot: "(CHR ''.'' # F @ rest) = [] \<or> \<not> is_digit_char (hd (CHR ''.'' # F @ rest))"
    by (simp add: is_digit_char_def)
  from takeWhile_dropWhile_eq[OF dec_parts(4) nd_dot]
  have tw1: "takeWhile is_digit_char (I @ [CHR ''.''] @ F @ rest) = I"
   and dw1: "dropWhile is_digit_char (I @ [CHR ''.''] @ F @ rest) = CHR ''.'' # F @ rest" by auto
  from safe_token_boundary_no_num_cont[OF assms]
  have nr: "rest = [] \<or> (\<not> is_digit_char (hd rest) \<and> hd rest \<noteq> CHR ''e'' \<and> hd rest \<noteq> CHR ''E'')" by auto
  from takeWhile_dropWhile_eq[OF dec_parts(5), of rest] nr
  have tw2: "takeWhile is_digit_char (F @ rest) = F"
   and dw2: "dropWhile is_digit_char (F @ rest) = rest" by auto
  from dec_parts(5) have tw2_nil: "takeWhile is_digit_char F = F" and dw2_nil: "dropWhile is_digit_char F = []"
    by (auto simp: takeWhile_eq_all_conv dropWhile_eq_Nil_conv list_all_iff)
  show ?thesis
  proof (cases rest)
    case Nil
    with dec_parts(1) i_parts tw1 dw1 show ?thesis
      by (simp add: lex_number_str_def lex_exp_tail_def Let_def tw2_nil dw2_nil)
  next
    case (Cons r0 rs)
    with dec_parts(1) i_parts tw1 dw1 tw2 dw2 nr show ?thesis
      by (simp add: lex_number_str_def lex_exp_tail_def Let_def)
  qed
qed

lemma lex_one_print_pos_decimal:
  assumes "safe_token_boundary rest"
  shows "lex_one (print_pos_decimal m k @ rest) = Some (TNumber (print_pos_decimal m k), rest)"
    and "lex_one (CHR ''-'' # print_pos_decimal m k @ rest) = Some (TMinus, print_pos_decimal m k @ rest)"
proof -
  from lex_range_print_pos_decimal(1)[OF assms, of m k]
       lex_number_str_print_pos_decimal[OF assms, of m k]
  show "lex_one (print_pos_decimal m k @ rest) = Some (TNumber (print_pos_decimal m k), rest)"
    by (simp add: lex_one_def)
  have hd_dig: "is_digit_char (hd (print_pos_decimal m k))"
  proof (cases "k = 0")
    case True
    with print_nat_nonempty[of m] print_nat_digits[of m]
    show ?thesis by (simp add: print_pos_decimal_def list_all_iff hd_in_set)
  next
    case False
    from print_pos_decimal_props(3)[OF False[THEN neq0_conv[THEN iffD1]], of m]
    obtain I F where "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "list_all is_digit_char I"
      by blast
    then show ?thesis by (simp add: hd_append list_all_iff hd_in_set)
  qed
  from print_pos_decimal_props(1)[of m k] hd_dig
  obtain d ds where dec_head: "print_pos_decimal m k = d # ds" "is_digit_char d"
    by (cases "print_pos_decimal m k") auto
  have d_neq_eq: "d \<noteq> CHR ''=''" using dec_head(2) by (rule is_digit_char_disjoint)
  have ns_m: "lex_number_str (CHR ''-'' # print_pos_decimal m k @ rest) = None"
    by (simp add: lex_number_str_def is_digit_char_def)
  have id_m: "lex_ident (CHR ''-'' # print_pos_decimal m k @ rest) = None"
    by (simp add: lex_ident_def is_ident_start_def is_alpha_char_def)
  have pu_m: "lex_punct (CHR ''-'' # print_pos_decimal m k @ rest) = Some (TMinus, print_pos_decimal m k @ rest)"
    using dec_head(1) d_neq_eq
    by (simp add: lex_punct_def lex_two_char_punct_def lex_single_punct_def)
  show "lex_one (CHR ''-'' # print_pos_decimal m k @ rest) = Some (TMinus, print_pos_decimal m k @ rest)"
    using lex_range_print_pos_decimal(2)[OF assms, of m k] ns_m id_m pu_m
    by (simp add: lex_one_def)
qed

lemma lex_one_ident:
  assumes "is_valid_ident x" "safe_token_boundary rest"
  shows "lex_one (x @ rest) = Some (TIdent x, rest)"
proof -
  from assms(1) obtain c cs where
    ident_parts: "x = c # cs" "is_ident_start c" "list_all is_ident_cont cs" "x \<noteq> ''return''"
    by (cases x) (auto simp: is_valid_ident_def)
  from is_ident_start_disjoint[OF ident_parts(2)]
  have c_props: "\<not> is_digit_char c" "c \<noteq> CHR ''-''" "c \<noteq> CHR ''.''" by simp_all
  have si: "lex_signed_int (x @ rest) = None"
    using ident_parts(1) c_props by (simp add: lex_signed_int_def takeWhile_eq_Nil_iff)
  have lr: "lex_range (x @ rest) = RangeNoMatch" using si by (simp add: lex_range_def)
  have ln: "lex_number_str (x @ rest) = None"
    using ident_parts(1) c_props by (simp add: lex_number_str_def)
  from safe_token_boundary_no_num_cont[OF assms(2)]
  have nr: "rest = [] \<or> \<not> is_ident_cont (hd rest)" by auto
  from takeWhile_dropWhile_eq[OF ident_parts(3) nr] ident_parts
  have li: "lex_ident (x @ rest) = Some (TIdent x, rest)"
    by (simp add: lex_ident_def Let_def)
  show ?thesis using lr ln li by (simp add: lex_one_def)
qed

lemma lex_range_lt:
  assumes "lex_range s = RangeOk (TRange a b) rem"
  shows "a < b"
  using assms unfolding lex_range_def
  by (auto split: option.split_asm list.split_asm if_split_asm)

lemma lex_one_range:
  assumes "is_valid_range_str k" "safe_token_boundary rest"
  shows "\<exists>a b. a < b \<and> k = print_int a @ ''..'' @ print_int b \<and>
               lex_range k = RangeOk (TRange a b) [] \<and>
               lex_one (k @ rest) = Some (TRange a b, rest)"
proof -
  from assms(1) obtain a b where
    ab_raw: "lex_range k = RangeOk (TRange a b) []" "k = print_int a @ ''..'' @ print_int b"
    unfolding is_valid_range_str_def
    by (auto split: range_lex_res.split_asm src_tok.split_asm list.split_asm if_split_asm)
  from lex_range_lt[OF ab_raw(1)] ab_raw
  have ab: "lex_range k = RangeOk (TRange a b) []" "k = print_int a @ ''..'' @ print_int b" "a < b"
    by simp_all
  have nd1: "\<not> is_digit_char (CHR ''.'')" by (simp add: is_digit_char_def)
  from lex_signed_int_print_int[of "''..'' @ print_int b @ rest" a] nd1
  have si1: "lex_signed_int (print_int a @ ''..'' @ print_int b @ rest) = Some (a, ''..'' @ print_int b @ rest)"
    by simp
  have nws: "\<not> is_ws_char (CHR ''.'')"
    by (simp add: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
  from safe_token_boundary_no_num_cont[OF assms(2)]
  have nr: "rest = [] \<or> (\<not> is_digit_char (hd rest) \<and> hd rest \<noteq> CHR ''.'' \<and> hd rest \<noteq> CHR ''e'' \<and> hd rest \<noteq> CHR ''E'')"
    by auto
  have nr': "rest = [] \<or> \<not> is_digit_char (hd rest)" using nr by auto
  from lex_signed_int_print_int[OF nr', of b]
  have si2: "lex_signed_int (print_int b @ rest) = Some (b, rest)" by simp
  have "lex_range (k @ rest) = RangeOk (TRange a b) rest"
    using ab(2,3) si1[simplified] si2[simplified] nws nr
    by (cases rest; auto simp: lex_range_def Let_def)
  then have "lex_one (k @ rest) = Some (TRange a b, rest)"
    by (simp add: lex_one_def)
  with ab show ?thesis by blast
qed

lemma lex_one_char_punct:
  assumes "c \<in> set ''()[],;<>''"
  shows "lex_one (c # rest) =
           Some ((if c = CHR ''('' then TLParen
                  else if c = CHR '')'' then TRParen
                  else if c = CHR ''['' then TLBrack
                  else if c = CHR '']'' then TRBrack
                  else if c = CHR ''<'' then TLAngle
                  else if c = CHR ''>'' then TRAngle
                  else if c = CHR '','' then TComma
                  else TSemi), rest)"
    and "skip_ws_comments (c # rest) = c # rest"
proof -
  have nc: "\<not> is_digit_char c" "c \<noteq> CHR ''-''" "c \<noteq> CHR ''.''" "\<not> is_ident_start c"
    "\<not> is_ws_char c" "c \<noteq> CHR ''/''"
    using assms
    by (auto simp: is_digit_char_def is_ident_start_def is_alpha_char_def
                   is_ws_char_def tab_ch_def nl_ch_def cr_ch_def
                   of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
  show "skip_ws_comments (c # rest) = c # rest"
    using nc(5,6) by (rule skip_ws_comments_non_ws_non_slash)
  have "lex_signed_int (c # rest) = None"
    using nc(1,2) by (simp add: lex_signed_int_def takeWhile_eq_Nil_iff)
  then have lr: "lex_range (c # rest) = RangeNoMatch" by (simp add: lex_range_def)
  have ln: "lex_number_str (c # rest) = None"
    using nc(1,3) by (simp add: lex_number_str_def)
  have li: "lex_ident (c # rest) = None"
    using nc(4) by (simp add: lex_ident_def)
  show "lex_one (c # rest) =
           Some ((if c = CHR ''('' then TLParen
                  else if c = CHR '')'' then TRParen
                  else if c = CHR ''['' then TLBrack
                  else if c = CHR '']'' then TRBrack
                  else if c = CHR ''<'' then TLAngle
                  else if c = CHR ''>'' then TRAngle
                  else if c = CHR '','' then TComma
                  else TSemi), rest)"
    using assms lr ln li
    by (cases rest; auto simp: lex_one_def lex_punct_def lex_two_char_punct_def lex_single_punct_def)
qed

lemma lex_one_binop_space:
  assumes "c \<in> set ''+-*/''"
  shows "lex_one (c # CHR '' '' # rest) =
           Some ((if c = CHR ''+'' then TPlus
                  else if c = CHR ''-'' then TMinus
                  else if c = CHR ''*'' then TMul
                  else TDiv), CHR '' '' # rest)"
    and "skip_ws_comments (c # CHR '' '' # rest) = c # CHR '' '' # rest"
proof -
  have nc: "\<not> is_digit_char c" "c \<noteq> CHR ''.''" "\<not> is_ident_start c" "\<not> is_ws_char c"
    using assms
    by (auto simp: is_digit_char_def is_ident_start_def is_alpha_char_def
                   is_ws_char_def tab_ch_def nl_ch_def cr_ch_def
                   of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
  show "skip_ws_comments (c # CHR '' '' # rest) = c # CHR '' '' # rest"
  proof (cases "c = CHR ''/''")
    case True
    then show ?thesis using skip_ws_comments_slash_non_slash[of "CHR '' '' # rest"] by simp
  next
    case False
    with nc(4) show ?thesis by (rule skip_ws_comments_non_ws_non_slash)
  qed
  have nd_sp: "\<not> is_digit_char (CHR '' '')" by (simp add: is_digit_char_def)
  have si: "lex_signed_int (c # CHR '' '' # rest) = None"
    using nc(1) nd_sp by (cases "c = CHR ''-''") (simp_all add: lex_signed_int_def takeWhile_eq_Nil_iff)
  have lr: "lex_range (c # CHR '' '' # rest) = RangeNoMatch" using si by (simp add: lex_range_def)
  have ln: "lex_number_str (c # CHR '' '' # rest) = None"
    using nc(1,2) by (simp add: lex_number_str_def)
  have li: "lex_ident (c # CHR '' '' # rest) = None"
    using nc(3) by (simp add: lex_ident_def)
  show "lex_one (c # CHR '' '' # rest) =
           Some ((if c = CHR ''+'' then TPlus
                  else if c = CHR ''-'' then TMinus
                  else if c = CHR ''*'' then TMul
                  else TDiv), CHR '' '' # rest)"
    using assms lr ln li
    by (auto simp: lex_one_def lex_punct_def lex_two_char_punct_def lex_single_punct_def)
qed

lemma lex_one_return_space:
  "lex_one (''return '' @ rest) = Some (TKwReturn, CHR '' '' # rest)"
  "skip_ws_comments (''return '' @ rest) = ''return '' @ rest"
proof -
  have "\<not> is_ws_char (CHR ''r'')" "CHR ''r'' \<noteq> CHR ''/''"
    by (auto simp: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
  from skip_ws_comments_non_ws_non_slash[OF this]
  show "skip_ws_comments (''return '' @ rest) = ''return '' @ rest" by simp
  have "takeWhile is_ident_cont (''eturn '' @ rest) = ''eturn''"
   and "dropWhile is_ident_cont (''eturn '' @ rest) = CHR '' '' # rest"
    by (simp_all add: is_ident_cont_def is_ident_start_def is_alpha_char_def is_digit_char_def)
  moreover have "is_ident_start (CHR ''r'')"
    by (simp add: is_ident_start_def is_alpha_char_def)
  ultimately have li: "lex_ident (''return '' @ rest) = Some (TKwReturn, CHR '' '' # rest)"
    by (simp add: lex_ident_def Let_def)
  have si: "lex_signed_int (''return '' @ rest) = None"
    by (simp add: lex_signed_int_def takeWhile_eq_Nil_iff is_digit_char_def)
  have ln: "lex_number_str (''return '' @ rest) = None"
    by (simp add: lex_number_str_def is_digit_char_def)
  show "lex_one (''return '' @ rest) = Some (TKwReturn, CHR '' '' # rest)"
    using si ln li by (simp add: lex_one_def lex_range_def)
qed

section \<open>Canonical Token Streams and Full Lexer Inversion\<close>

fun toks_of_expr :: "nat \<Rightarrow> ast_expr \<Rightarrow> src_tok list" where
  "toks_of_expr _ (AEReal r) =
    (if r < 0 then [TMinus, TNumber (print_src_decimal (- r))]
     else [TNumber (print_src_decimal r)])"
| "toks_of_expr _ (AEVar x) = [TIdent x]"
| "toks_of_expr _ (AEDist k) =
    (case lex_range k of RangeOk tok [] \<Rightarrow> [tok] | _ \<Rightarrow> [])"
| "toks_of_expr _ (AEDistIndep e) = [TLAngle] @ toks_of_expr 0 e @ [TRAngle]"
| "toks_of_expr p (AEOp bop e1 e2) =
    (let (op_prec, r_prec) = (case bop of Add \<Rightarrow> (0, 1) | Sub \<Rightarrow> (0, 1) | Mul \<Rightarrow> (1, 2) | Div \<Rightarrow> (1, 2));
         op_tok = (case bop of Add \<Rightarrow> TPlus | Sub \<Rightarrow> TMinus | Mul \<Rightarrow> TMul | Div \<Rightarrow> TDiv);
         body = toks_of_expr op_prec e1 @ [op_tok] @ toks_of_expr r_prec e2
     in if p > op_prec then [TLParen] @ body @ [TRParen] else body)"
| "toks_of_expr _ (AEVec es) =
    [TLBrack] @ join_sep [TComma] (map (toks_of_expr 0) es) @ [TRBrack]"

fun toks_of_stmt :: "ast_stmt \<Rightarrow> src_tok list" where
  "toks_of_stmt (ASAssign x e) = [TIdent x, TEq] @ toks_of_expr 0 e @ [TSemi]"
| "toks_of_stmt (ASUpdate x bop e) =
    (let utok = (case bop of Add \<Rightarrow> TPlusEq | Sub \<Rightarrow> TMinusEq | Mul \<Rightarrow> TMulEq | Div \<Rightarrow> TDivEq)
     in [TIdent x, utok] @ toks_of_expr 0 e @ [TSemi])"
| "toks_of_stmt (ASExpr e) = toks_of_expr 0 e @ [TSemi]"

fun toks_of_prog :: "ast_prog \<Rightarrow> src_tok list" where
  "toks_of_prog (AProg ss e) = concat (map toks_of_stmt ss) @ [TKwReturn] @ toks_of_expr 0 e @ [TSemi]"

lemma print_expr_prec_head_safe_conj:
  assumes "wf_ast_expr e"
  shows "print_expr_prec p e \<noteq> [] \<and>
         hd (print_expr_prec p e) \<noteq> CHR ''.'' \<and>
         \<not> is_ws_char (hd (print_expr_prec p e)) \<and>
         hd (print_expr_prec p e) \<noteq> CHR ''/''"
  using assms
proof (induction e arbitrary: p)
  case (AEReal r)
  from AEReal have dec: "is_decimal_rat r" by simp
  show ?case
  proof (cases "r < 0")
    case True
    from print_src_decimal_props(2)[OF dec True]
    show ?thesis
      by (simp add: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
  next
    case False
    then have ge0: "r \<ge> 0" by simp
    from print_src_decimal_props(1)[OF dec ge0]
    show ?thesis
      using is_digit_char_disjoint by (auto simp: is_ws_char_def)
  qed
next
  case (AEVar x)
  from AEVar obtain c cs where "x = c # cs" "is_ident_start c"
    by (cases x) (auto simp: is_valid_ident_def)
  then show ?case
    using is_ident_start_disjoint by auto
next
  case (AEDist k)
  from AEDist obtain a b where ab: "k = print_int a @ ''..'' @ print_int b"
    unfolding wf_ast_expr.simps is_valid_range_str_def
    by (auto split: range_lex_res.split_asm src_tok.split_asm list.split_asm if_split_asm)
  from print_int_head_props[of a] ab show ?case
    by (simp_all add: hd_append)
next
  case (AEDistIndep e)
  show ?case
    by (simp_all add: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
next
  case (AEOp bop e1 e2)
  from AEOp.prems have w1: "wf_ast_expr e1" by simp
  have non_ws_lp: "\<not> is_ws_char (CHR ''('')"
    by (simp add: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
  show ?case
  proof (cases bop)
    case Add
    with AEOp.IH(1)[OF w1, of 0] non_ws_lp show ?thesis
      by (auto simp: Let_def hd_append)
  next
    case Sub
    with AEOp.IH(1)[OF w1, of 0] non_ws_lp show ?thesis
      by (auto simp: Let_def hd_append)
  next
    case Mul
    with AEOp.IH(1)[OF w1, of 1] non_ws_lp show ?thesis
      by (auto simp: Let_def hd_append)
  next
    case Div
    with AEOp.IH(1)[OF w1, of 1] non_ws_lp show ?thesis
      by (auto simp: Let_def hd_append)
  qed
next
  case (AEVec es)
  show ?case
    by (simp_all add: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
qed

lemma print_expr_prec_head_safe:
  assumes "wf_ast_expr e"
  shows "print_expr_prec p e \<noteq> []"
    and "hd (print_expr_prec p e) \<noteq> CHR ''.''"
    and "\<not> is_ws_char (hd (print_expr_prec p e))"
    and "hd (print_expr_prec p e) \<noteq> CHR ''/''"
  using print_expr_prec_head_safe_conj[OF assms, of p] by blast+

lemma lex_src_print_expr_prec:
  assumes "wf_ast_expr e" "safe_token_boundary rest"
  shows "lex_src (print_expr_prec p e @ rest) =
         map_option (\<lambda>ts. toks_of_expr p e @ ts) (lex_src rest)"
  using assms
proof (induction e arbitrary: p rest)
  case (AEReal r)
  show ?case
  proof (cases "r < 0")
    case True
    from AEReal(1) obtain is_neg m k where rdp: "rat_to_dec_parts r = Some (is_neg, m, k)"
      unfolding wf_ast_expr.simps is_decimal_rat_def by auto
    from rat_to_dec_parts_sound(1)[OF rdp] True have is_neg by simp
    from rdp \<open>is_neg\<close> have pr: "print_src_decimal r = CHR ''-'' # print_pos_decimal m k"
      by (simp add: print_src_decimal_def)
    from print_src_decimal_props(2)[OF _ True] AEReal(1)
    have pr': "print_src_decimal (- r) = print_pos_decimal m k"
      using pr by simp
    have nws1: "\<not> is_ws_char (CHR ''-'')" "CHR ''-'' \<noteq> CHR ''/''"
      by (auto simp: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
    from print_src_decimal_props(2)[OF _ True] AEReal(1) pr'
    have hd_dig: "is_digit_char (hd (print_pos_decimal m k))" "print_pos_decimal m k \<noteq> []" by auto
    then have nws2: "\<not> is_ws_char (hd (print_pos_decimal m k))" "hd (print_pos_decimal m k) \<noteq> CHR ''/''"
      using is_digit_char_disjoint by auto
    have sk1: "skip_ws_comments (CHR ''-'' # print_pos_decimal m k @ rest) = CHR ''-'' # print_pos_decimal m k @ rest"
      using skip_ws_comments_non_ws_non_slash[OF nws1] by simp
    have sk2: "skip_ws_comments (print_pos_decimal m k @ rest) = print_pos_decimal m k @ rest"
      using hd_dig(2) nws2 skip_ws_comments_non_ws_non_slash
      by (cases "print_pos_decimal m k") auto
    have ne1: "CHR ''-'' # print_pos_decimal m k @ rest \<noteq> []" by simp
    have ne2: "print_pos_decimal m k @ rest \<noteq> []" using hd_dig(2) by simp
    from lex_src_step[OF sk1 ne1 lex_one_print_pos_decimal(2)[OF AEReal(2), of m k]]
         lex_src_step[OF sk2 ne2 lex_one_print_pos_decimal(1)[OF AEReal(2), of m k]]
         True pr pr'
    show ?thesis by (auto simp: option.map_comp o_def)
  next
    case False
    then have ge0: "r \<ge> 0" by simp
    from AEReal(1) obtain is_neg m k where rdp: "rat_to_dec_parts r = Some (is_neg, m, k)"
      unfolding wf_ast_expr.simps is_decimal_rat_def by auto
    from rat_to_dec_parts_sound(1)[OF rdp] False have "\<not> is_neg" by simp
    with rdp have pr: "print_src_decimal r = print_pos_decimal m k" by (simp add: print_src_decimal_def)
    from print_src_decimal_props(1)[OF _ ge0] AEReal(1) pr
    have hd_dig: "is_digit_char (hd (print_pos_decimal m k))" "print_pos_decimal m k \<noteq> []" by auto
    then have nws2: "\<not> is_ws_char (hd (print_pos_decimal m k))" "hd (print_pos_decimal m k) \<noteq> CHR ''/''"
      using is_digit_char_disjoint by auto
    have sk2: "skip_ws_comments (print_pos_decimal m k @ rest) = print_pos_decimal m k @ rest"
      using hd_dig(2) nws2 skip_ws_comments_non_ws_non_slash
      by (cases "print_pos_decimal m k") auto
    have ne2: "print_pos_decimal m k @ rest \<noteq> []" using hd_dig(2) by simp
    from lex_src_step[OF sk2 ne2 lex_one_print_pos_decimal(1)[OF AEReal(2), of m k]] False pr
    show ?thesis by simp
  qed
next
  case (AEVar x)
  from AEVar(1) obtain c cs where ident_parts: "x = c # cs" "is_ident_start c"
    by (cases x) (auto simp: is_valid_ident_def)
  have nws: "\<not> is_ws_char c" "c \<noteq> CHR ''/''"
    using is_ident_start_disjoint[OF ident_parts(2)] by simp_all
  have sk: "skip_ws_comments (x @ rest) = x @ rest"
    using ident_parts(1) skip_ws_comments_non_ws_non_slash[OF nws] by simp
  from lex_src_step[OF sk _ lex_one_ident[OF AEVar(1)[unfolded wf_ast_expr.simps] AEVar(2)]] ident_parts(1)
  show ?case by simp
next
  case (AEDist k)
  from lex_one_range[OF AEDist(1)[unfolded wf_ast_expr.simps] AEDist(2)]
  obtain a b where ab: "a < b" "k = print_int a @ ''..'' @ print_int b"
    "lex_range k = RangeOk (TRange a b) []" "lex_one (k @ rest) = Some (TRange a b, rest)" by blast
  from print_expr_prec_head_safe[OF AEDist(1), of p] ab(2)
  have kne: "k \<noteq> []" and hnw: "\<not> is_ws_char (hd k)" and hns: "hd k \<noteq> CHR ''/''" by simp_all
  then have sk: "skip_ws_comments (k @ rest) = k @ rest"
    using skip_ws_comments_non_ws_non_slash by (cases k) auto
  from lex_src_step[OF sk _ ab(4)] ab(3) kne
  show ?case by (cases k) simp_all
next
  case (AEDistIndep e)
  from AEDistIndep.prems(1) have we: "wf_ast_expr e" by simp
  have ok_ra: "safe_token_boundary (CHR ''>'' # rest)" by (rule safe_token_boundary_char) simp
  have la_in_punct: "CHR ''<'' \<in> set ''()[],;<>''" by simp
  have st1: "lex_src (''<'' @ print_expr_prec 0 e @ ''>'' @ rest) =
             map_option (Cons TLAngle) (lex_src (print_expr_prec 0 e @ ''>'' @ rest))"
    using lex_src_step[OF lex_one_char_punct(2)[OF la_in_punct] _ lex_one_char_punct(1)[OF la_in_punct]]
    by simp
  have ra_in_punct: "CHR ''>'' \<in> set ''()[],;<>''" by simp
  have st3: "lex_src (''>'' @ rest) = map_option (Cons TRAngle) (lex_src rest)"
    using lex_src_step[OF lex_one_char_punct(2)[OF ra_in_punct] _ lex_one_char_punct(1)[OF ra_in_punct]]
    by simp
  from AEDistIndep.IH[OF we ok_ra] st1 st3
  show ?case by (auto simp: option.map_comp o_def)
next
  case (AEOp bop e1 e2)
  from AEOp.prems(1) have w1: "wf_ast_expr e1" and w2: "wf_ast_expr e2" by simp_all
  obtain op_prec r_prec :: nat where prc: "(op_prec, r_prec) = (case bop of Add \<Rightarrow> (0, 1) | Sub \<Rightarrow> (0, 1) | Mul \<Rightarrow> (1, 2) | Div \<Rightarrow> (1, 2))"
    by (cases bop) auto
  obtain op_c op_tok where opc:
    "print_binop bop = [CHR '' '', op_c, CHR '' '']"
    "op_c \<in> set ''+-*/''"
    "op_tok = (case bop of Add \<Rightarrow> TPlus | Sub \<Rightarrow> TMinus | Mul \<Rightarrow> TMul | Div \<Rightarrow> TDiv)"
    by (cases bop) (auto simp: print_binop_def)
  have ws_sp: "is_ws_char (CHR '' '')" by simp
  have body_eq:
    "lex_src (print_expr_prec op_prec e1 @ print_binop bop @ print_expr_prec r_prec e2 @ tail) =
     map_option (\<lambda>ts. (toks_of_expr op_prec e1 @ [op_tok] @ toks_of_expr r_prec e2) @ ts) (lex_src tail)"
    if "safe_token_boundary tail" for tail
  proof -
    have ok1: "safe_token_boundary (print_binop bop @ print_expr_prec r_prec e2 @ tail)"
      using opc(1,2) safe_token_boundary_space_op[OF opc(2)] by simp
    from print_expr_prec_head_safe[OF w2, of r_prec]
    obtain c2 cs2 where e2_hd: "print_expr_prec r_prec e2 = c2 # cs2" "c2 \<noteq> CHR ''.''" "\<not> is_ws_char c2"
      by (cases "print_expr_prec r_prec e2") auto
    have c_in: "op_c \<in> set ''+-*/''" using opc(2) .
    have step_op:
      "lex_src (print_binop bop @ print_expr_prec r_prec e2 @ tail) =
       map_option (Cons op_tok) (lex_src (print_expr_prec r_prec e2 @ tail))"
      using opc(1) opc(3) lex_src_ws_head[OF ws_sp]
            lex_src_step[OF lex_one_binop_space(2)[OF c_in] _ lex_one_binop_space(1)[OF c_in]]
      by (cases bop; auto simp: print_binop_def)
    show ?thesis
      using AEOp.IH(1)[OF w1 ok1] step_op AEOp.IH(2)[OF w2 that]
      by (auto simp: option.map_comp o_def)
  qed
  show ?case
  proof (cases "p > op_prec")
    case True
    have ok_rp: "safe_token_boundary (CHR '')'' # rest)" by (rule safe_token_boundary_char) simp
    have lp_in_punct: "CHR ''('' \<in> set ''()[],;<>''" by simp
    have rp_in_punct: "CHR '')'' \<in> set ''()[],;<>''" by simp
    have st_lp: "lex_src (''('' @ s) = map_option (Cons TLParen) (lex_src s)" for s
      using lex_src_step[OF lex_one_char_punct(2)[OF lp_in_punct] _ lex_one_char_punct(1)[OF lp_in_punct]]
      by simp
    have st_rp: "lex_src ('')'' @ rest) = map_option (Cons TRParen) (lex_src rest)"
      using lex_src_step[OF lex_one_char_punct(2)[OF rp_in_punct] _ lex_one_char_punct(1)[OF rp_in_punct]]
      by simp
    show ?thesis
      using True prc opc(3) body_eq[OF ok_rp] st_lp st_rp
      by (cases bop; simp add: option.map_comp o_def)
  next
    case False
    show ?thesis
      using False prc opc(3) body_eq[OF AEOp.prems(2)]
      by (cases bop; simp)
  qed
next
  case (AEVec es)
  have inner:
    "list_all (\<lambda>e. \<forall>rest. safe_token_boundary rest \<longrightarrow>
       lex_src (print_expr_prec 0 e @ rest) = map_option (\<lambda>ts. toks_of_expr 0 e @ ts) (lex_src rest)) es \<Longrightarrow>
     es \<noteq> [] \<Longrightarrow> safe_token_boundary rest \<Longrightarrow>
     lex_src (join_sep '', '' (map (print_expr_prec 0) es) @ '']'' @ rest) =
     map_option (\<lambda>ts. (join_sep [TComma] (map (toks_of_expr 0) es) @ [TRBrack]) @ ts) (lex_src rest)"
    for es :: "ast_expr list"
  proof (induction es)
    case Nil
    then show ?case by simp
  next
    case (Cons e es')
    show ?case
    proof (cases es')
      case Nil
      have ok_rb: "safe_token_boundary (CHR '']'' # rest)" by (rule safe_token_boundary_char) simp
      have rb_in_punct: "CHR '']'' \<in> set ''()[],;<>''" by simp
      have st_rb: "lex_src ('']'' @ rest) = map_option (Cons TRBrack) (lex_src rest)"
        using lex_src_step[OF lex_one_char_punct(2)[OF rb_in_punct] _ lex_one_char_punct(1)[OF rb_in_punct]]
        by simp
      from Cons.prems(1) Nil ok_rb st_rb
      show ?thesis by (auto simp: option.map_comp o_def)
    next
      case (Cons e2 es2)
      have ok_cm: "safe_token_boundary ('', '' @ join_sep '', '' (map (print_expr_prec 0) es') @ '']'' @ rest)"
        using safe_token_boundary_char[of "CHR '',''"] by simp
      have cm_in_punct: "CHR '','' \<in> set ''()[],;<>''" by simp
      have st_cm: "lex_src ('', '' @ s) = map_option (Cons TComma) (lex_src s)" for s
      proof -
        have "lex_src (CHR '','' # CHR '' '' # s) = map_option (Cons TComma) (lex_src (CHR '' '' # s))"
          using lex_src_step[OF lex_one_char_punct(2)[OF cm_in_punct] _ lex_one_char_punct(1)[OF cm_in_punct]]
          by simp
        also have "lex_src (CHR '' '' # s) = lex_src s"
          by (rule lex_src_ws_head) simp
        finally show ?thesis by simp
      qed
      from Cons.IH Cons.prems Cons ok_cm st_cm
      show ?thesis by (auto simp: option.map_comp o_def)
    qed
  qed
  have lb_in_punct: "CHR ''['' \<in> set ''()[],;<>''" by simp
  have st_lb: "lex_src (''['' @ s) = map_option (Cons TLBrack) (lex_src s)" for s
    using lex_src_step[OF lex_one_char_punct(2)[OF lb_in_punct] _ lex_one_char_punct(1)[OF lb_in_punct]]
    by simp
  from AEVec.prems(1) have es_ne: "es \<noteq> []" and w_es: "list_all wf_ast_expr es" by simp_all
  have ih_all: "list_all (\<lambda>e. \<forall>rest. safe_token_boundary rest \<longrightarrow>
       lex_src (print_expr_prec 0 e @ rest) = map_option (\<lambda>ts. toks_of_expr 0 e @ ts) (lex_src rest)) es"
    using AEVec.IH w_es by (auto simp: list_all_iff)
  from inner[OF ih_all es_ne AEVec.prems(2)] st_lb
  show ?case by (auto simp: option.map_comp o_def)
qed

lemma lex_src_print_stmt:
  assumes "wf_ast_stmt s" "safe_token_boundary rest"
  shows "lex_src (print_stmt s @ rest) =
         map_option (\<lambda>ts. toks_of_stmt s @ ts) (lex_src rest)"
proof -
  have semi_in_punct: "CHR '';'' \<in> set ''()[],;<>''" by simp
  have ok_sm: "safe_token_boundary (CHR '';'' # rest)" by (rule safe_token_boundary_char) simp
  have st_sm: "lex_src (CHR '';'' # rest) = map_option (Cons TSemi) (lex_src rest)"
    using lex_src_step[OF lex_one_char_punct(2)[OF semi_in_punct] _ lex_one_char_punct(1)[OF semi_in_punct]]
    by simp
  have ws_sp: "is_ws_char (CHR '' '')" by simp
  show ?thesis
  proof (cases s)
    case (ASAssign x e)
    with assms(1) have vx: "is_valid_ident x" and we: "wf_ast_expr e" by simp_all
    have ok_eq: "safe_token_boundary ('' = '' @ print_expr e @ '';'' @ rest)"
      using safe_token_boundary_space_non_dot[of "CHR ''=''" "CHR '' '' # print_expr e @ '';'' @ rest"]
      by (simp add: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
    from vx obtain c cs where x_parts: "x = c # cs" "is_ident_start c" by (cases x) (auto simp: is_valid_ident_def)
    from is_ident_start_disjoint[OF x_parts(2)]
    have nws: "\<not> is_ws_char c" "c \<noteq> CHR ''/''" by simp_all
    have sk_x: "skip_ws_comments (x @ '' = '' @ print_expr e @ '';'' @ rest) = x @ '' = '' @ print_expr e @ '';'' @ rest"
      using x_parts(1) skip_ws_comments_non_ws_non_slash[OF nws] by simp
    have st_x: "lex_src (x @ '' = '' @ print_expr e @ '';'' @ rest) =
                map_option (Cons (TIdent x)) (lex_src ('' = '' @ print_expr e @ '';'' @ rest))"
      using lex_src_step[OF sk_x _ lex_one_ident[OF vx ok_eq]] x_parts(1) by simp
    have nws_eq: "\<not> is_ws_char (CHR ''='')" "CHR ''='' \<noteq> CHR ''/''"
      by (auto simp: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
    have sk_eq: "skip_ws_comments (''= '' @ t) = ''= '' @ t" for t
      using skip_ws_comments_non_ws_non_slash[OF nws_eq] by simp
    have lo_eq: "lex_one (''= '' @ t) = Some (TEq, CHR '' '' # t)" for t
      by (simp add: lex_one_def lex_range_def lex_signed_int_def takeWhile_eq_Nil_iff is_digit_char_def
                    lex_number_str_def lex_ident_def is_ident_start_def is_alpha_char_def
                    lex_punct_def lex_two_char_punct_def lex_single_punct_def)
    have st_eq: "lex_src ('' = '' @ print_expr e @ '';'' @ rest) =
                 map_option (Cons TEq) (lex_src (print_expr e @ '';'' @ rest))"
      using lex_src_ws_head[OF ws_sp] lex_src_step[OF sk_eq _ lo_eq] by simp
    from st_x st_eq lex_src_print_expr_prec[OF we ok_sm, of 0] st_sm ASAssign
    show ?thesis by (auto simp: print_expr_def option.map_comp o_def)
  next
    case (ASUpdate x bop e)
    with assms(1) have vx: "is_valid_ident x" and we: "wf_ast_expr e" by simp_all
    obtain uc utok where uop:
      "print_update_op bop = [uc, CHR ''='']"
      "uc \<in> set ''+-*/''"
      "utok = (case bop of Add \<Rightarrow> TPlusEq | Sub \<Rightarrow> TMinusEq | Mul \<Rightarrow> TMulEq | Div \<Rightarrow> TDivEq)"
      by (cases bop) (auto simp: print_update_op_def)
    have ok_up: "safe_token_boundary ('' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest)"
      using uop(1,2)
      by (auto intro!: safe_token_boundary_space_non_dot
               simp: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
    from vx obtain c cs where x_parts: "x = c # cs" "is_ident_start c" by (cases x) (auto simp: is_valid_ident_def)
    from is_ident_start_disjoint[OF x_parts(2)]
    have nws: "\<not> is_ws_char c" "c \<noteq> CHR ''/''" by simp_all
    have sk_x: "skip_ws_comments (x @ '' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest) =
                x @ '' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest"
      using x_parts(1) skip_ws_comments_non_ws_non_slash[OF nws] by simp
    have st_x: "lex_src (x @ '' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest) =
                map_option (Cons (TIdent x)) (lex_src ('' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest))"
      using lex_src_step[OF sk_x _ lex_one_ident[OF vx ok_up]] x_parts(1) by simp
    have sk_up: "skip_ws_comments (uc # CHR ''='' # CHR '' '' # t) = uc # CHR ''='' # CHR '' '' # t" for t
    proof (cases "uc = CHR ''/''")
      case True
      then show ?thesis using skip_ws_comments_slash_non_slash[of "CHR ''='' # CHR '' '' # t"] by simp
    next
      case False
      have nws_uc: "\<not> is_ws_char uc" using uop(2)
        by (auto simp: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
      from nws_uc False show ?thesis by (rule skip_ws_comments_non_ws_non_slash)
    qed
    have uc_nd: "\<not> is_digit_char uc" and uc_ni: "\<not> is_ident_start uc" and uc_np: "uc \<noteq> CHR ''.''"
      and eq_nd: "\<not> is_digit_char (CHR ''='')" and minus_nd: "\<not> is_digit_char (CHR ''-'')" "\<not> is_ident_start (CHR ''-'')"
      using uop(2) by (auto simp: is_digit_char_def is_ident_start_def is_alpha_char_def)
    have lo_up: "lex_one (uc # CHR ''='' # CHR '' '' # t) = Some (utok, CHR '' '' # t)" for t
      using uop
      by (cases bop; auto simp: lex_one_def lex_range_def lex_signed_int_def takeWhile_eq_Nil_iff
                                print_update_op_def uc_nd uc_ni uc_np eq_nd minus_nd
                                lex_number_str_def lex_ident_def lex_punct_def
                                lex_two_char_punct_def lex_single_punct_def)
    have st_up: "lex_src ('' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest) =
                 map_option (Cons utok) (lex_src (print_expr e @ '';'' @ rest))"
      using uop(1) lex_src_ws_head[OF ws_sp] lex_src_step[OF sk_up _ lo_up] by simp
    from st_x st_up lex_src_print_expr_prec[OF we ok_sm, of 0] st_sm ASUpdate uop(3)
    show ?thesis by (auto simp: print_expr_def option.map_comp o_def)
  next
    case (ASExpr e)
    with assms(1) have we: "wf_ast_expr e" by simp
    from lex_src_print_expr_prec[OF we ok_sm, of 0] st_sm ASExpr
    show ?thesis by (auto simp: print_expr_def option.map_comp o_def)
  qed
qed

lemma lex_src_print_src:
  assumes "wf_ast_syntax a"
  shows "lex_src (print_src a) = Some (toks_of_prog a)"
proof (cases a)
  case (AProg ss e)
  with assms have wss: "list_all wf_ast_stmt ss" and we: "wf_ast_expr e" by simp_all
  have semi_in_punct: "CHR '';'' \<in> set ''()[],;<>''" by simp
  have ok_sm: "safe_token_boundary '';''" by (rule safe_token_boundary_char) simp
  have st_sm: "lex_src '';'' = Some [TSemi]"
    using lex_src_step[OF lex_one_char_punct(2)[OF semi_in_punct] _ lex_one_char_punct(1)[OF semi_in_punct], of "[]"]
    by simp
  have ws_sp: "is_ws_char (CHR '' '')" by simp
  have ws_nl: "is_ws_char nl_ch" by simp
  have ret_toks: "lex_src (''return '' @ print_expr e @ '';'') = Some (TKwReturn # toks_of_expr 0 e @ [TSemi])"
    using lex_src_step[OF lex_one_return_space(2) _ lex_one_return_space(1)]
          lex_src_ws_head[OF ws_sp] lex_src_print_expr_prec[OF we ok_sm, of 0] st_sm
    by (simp add: print_expr_def option.map_comp o_def)
  have stmts_toks:
    "list_all wf_ast_stmt ss \<Longrightarrow> ss \<noteq> [] \<Longrightarrow>
     lex_src (join_sep [nl_ch] (map print_stmt ss) @ [nl_ch] @ ''return '' @ print_expr e @ '';'') =
     Some (concat (map toks_of_stmt ss) @ [TKwReturn] @ toks_of_expr 0 e @ [TSemi])"
    for ss
  proof (induction ss)
    case Nil
    then show ?case by simp
  next
    case (Cons s ss')
    show ?case
    proof (cases ss')
      case Nil
      have ok_ret: "safe_token_boundary (nl_ch # ''return '' @ print_expr e @ '';'')"
        using safe_token_boundary_nl_non_dot[of "CHR ''r''" "''eturn '' @ print_expr e @ '';''"]
        by (simp add: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
      from Cons.prems(1) Nil lex_src_print_stmt[OF _ ok_ret, of s] lex_src_ws_head[OF ws_nl] ret_toks
      show ?thesis by simp
    next
      case (Cons s2 ss2)
      with Cons.prems(1) have ws: "wf_ast_stmt s" and ws2: "wf_ast_stmt s2" and wss': "list_all wf_ast_stmt ss'"
        by simp_all
      have ok_s2: "safe_token_boundary (nl_ch # join_sep [nl_ch] (map print_stmt ss') @ [nl_ch] @ ''return '' @ print_expr e @ '';'')"
      proof -
        have "hd (print_stmt s2) \<noteq> CHR ''.'' \<and> \<not> is_ws_char (hd (print_stmt s2))"
        proof (cases s2)
          case (ASAssign x2 e2)
          with ws2 obtain c cs where "x2 = c # cs" "is_ident_start c"
            by (cases x2) (auto simp: is_valid_ident_def)
          with is_ident_start_disjoint ASAssign show ?thesis by auto
        next
          case (ASUpdate x2 bop2 e2)
          with ws2 obtain c cs where "x2 = c # cs" "is_ident_start c"
            by (cases x2) (auto simp: is_valid_ident_def)
          with is_ident_start_disjoint ASUpdate show ?thesis by auto
        next
          case (ASExpr e2)
          with ws2 have we2: "wf_ast_expr e2" by simp
          from print_expr_prec_head_safe[OF we2, of 0] ASExpr
          show ?thesis by (simp add: print_expr_def hd_append)
        qed
        moreover have "print_stmt s2 \<noteq> []"
        proof (cases s2)
          case (ASExpr e2)
          then show ?thesis by simp
        qed simp_all
        ultimately show ?thesis
          using Cons safe_token_boundary_nl_non_dot
          by (cases ss2; cases "print_stmt s2") simp_all
      qed
      from Cons.IH[OF wss'] Cons lex_src_print_stmt[OF ws ok_s2] lex_src_ws_head[OF ws_nl]
      show ?thesis by simp
    qed
  qed
  show ?thesis
  proof (cases ss)
    case Nil
    with AProg ret_toks show ?thesis by simp
  next
    case (Cons s ss')
    with AProg stmts_toks[OF wss] show ?thesis by simp
  qed
qed

end
