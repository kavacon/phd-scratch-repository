theory SyntaxCommon
  imports Main
begin

section \<open>Roadmap\<close>

text \<open>
  Shared lexical, formatting, and list primitives for \<open>SourceSyntax\<close> and \<open>MLIRSyntax\<close>:
  \<^item> ASCII character constants (\<open>tab_ch\<close>, \<open>nl_ch\<close>, \<open>cr_ch\<close>, \<open>quote_ch\<close>, \<open>bslash_ch\<close>) and
    range-based character predicates (\<open>is_ws_char\<close>, \<open>is_digit_char\<close>, \<open>is_alpha_char\<close>,
    \<open>is_ident_start\<close>, \<open>is_printable_ascii\<close>)
  \<^item> Total digit/character conversions (\<open>digit_val\<close>, \<open>digit_char\<close>) via \<open>of_char\<close>/\<open>char_of\<close>
  \<^item> Shared list helpers (\<open>take_while\<close>, \<open>join_sep\<close>)
  \<^item> Natural/integer decimal formatting (\<open>print_nat_pos\<close>, \<open>print_nat\<close>, \<open>print_int\<close>) and
    parsing (\<open>nat_of_digits\<close>), together with shared inversion and disjointness lemmas
\<close>

section \<open>ASCII Characters, Predicates, and Digit Conversions\<close>

definition tab_ch :: char where "tab_ch = char_of (9 :: nat)"
definition nl_ch :: char where "nl_ch = char_of (10 :: nat)"
definition cr_ch :: char where "cr_ch = char_of (13 :: nat)"
definition quote_ch :: char where "quote_ch = char_of (34 :: nat)"
definition bslash_ch :: char where "bslash_ch = char_of (92 :: nat)"

definition is_ws_char :: "char \<Rightarrow> bool" where
  "is_ws_char c \<longleftrightarrow> c = CHR '' '' \<or> c = tab_ch \<or> c = nl_ch \<or> c = cr_ch"

definition is_digit_char :: "char \<Rightarrow> bool" where
  "is_digit_char c \<longleftrightarrow> 48 \<le> (of_char c :: nat) \<and> (of_char c :: nat) \<le> 57"

definition is_alpha_char :: "char \<Rightarrow> bool" where
  "is_alpha_char c \<longleftrightarrow>
     (65 \<le> (of_char c :: nat) \<and> (of_char c :: nat) \<le> 90) \<or>
     (97 \<le> (of_char c :: nat) \<and> (of_char c :: nat) \<le> 122)"

definition is_ident_start :: "char \<Rightarrow> bool" where
  "is_ident_start c \<longleftrightarrow> is_alpha_char c \<or> c = CHR ''_''"

definition is_printable_ascii :: "char \<Rightarrow> bool" where
  "is_printable_ascii c \<longleftrightarrow> 32 \<le> (of_char c :: nat) \<and> (of_char c :: nat) \<le> 126"

definition digit_val :: "char \<Rightarrow> nat" where
  "digit_val c = (of_char c :: nat) - 48"

definition digit_char :: "nat \<Rightarrow> char" where
  "digit_char d = char_of (48 + d)"

lemma of_char_lt_256: "(of_char c :: nat) < 256"
proof -
  have "(of_char (char_of (of_char c :: nat)) :: nat) = (of_char c :: nat) mod 256"
    by (rule of_char_of)
  then show ?thesis by simp
qed

lemma char_neqI: "(of_char a :: nat) \<noteq> of_char b \<Longrightarrow> a \<noteq> b"
  by auto

lemma special_chars_distinct[simp]:
  "quote_ch \<noteq> bslash_ch" "quote_ch \<noteq> nl_ch" "quote_ch \<noteq> tab_ch" "quote_ch \<noteq> cr_ch"
  "bslash_ch \<noteq> nl_ch" "bslash_ch \<noteq> tab_ch" "bslash_ch \<noteq> cr_ch"
  "nl_ch \<noteq> tab_ch" "nl_ch \<noteq> cr_ch" "tab_ch \<noteq> cr_ch"
  "quote_ch \<noteq> CHR ''n''" "quote_ch \<noteq> CHR ''t''" "quote_ch \<noteq> CHR ''r''"
  "bslash_ch \<noteq> CHR ''n''" "bslash_ch \<noteq> CHR ''t''" "bslash_ch \<noteq> CHR ''r''"
  "CHR ''n'' \<noteq> quote_ch" "CHR ''t'' \<noteq> quote_ch" "CHR ''r'' \<noteq> quote_ch"
  "CHR ''n'' \<noteq> bslash_ch" "CHR ''t'' \<noteq> bslash_ch" "CHR ''r'' \<noteq> bslash_ch"
  "nl_ch \<noteq> quote_ch" "tab_ch \<noteq> quote_ch" "cr_ch \<noteq> quote_ch"
  "nl_ch \<noteq> bslash_ch" "tab_ch \<noteq> bslash_ch" "cr_ch \<noteq> bslash_ch"
  "bslash_ch \<noteq> quote_ch"
  by (rule char_neqI, simp add: quote_ch_def bslash_ch_def nl_ch_def tab_ch_def cr_ch_def of_char_of)+

lemma digit_val_digit_char[simp]: "d < 10 \<Longrightarrow> digit_val (digit_char d) = d"
  by (simp add: digit_val_def digit_char_def)

lemma is_digit_digit_char[simp]: "d < 10 \<Longrightarrow> is_digit_char (digit_char d)"
  by (simp add: is_digit_char_def digit_char_def)

lemma digit_char_zero[simp]: "digit_char 0 = CHR ''0''"
proof (rule of_char_eqI)
  show "(of_char (digit_char 0) :: nat) = of_char (CHR ''0'')"
    by (simp add: digit_char_def of_char_of)
qed

lemma is_digit_zero[simp]: "is_digit_char (CHR ''0'')"
  by (simp add: is_digit_char_def)

lemma is_ws_char_simps[simp]:
  "is_ws_char (CHR '' '')"
  "is_ws_char tab_ch"
  "is_ws_char nl_ch"
  "is_ws_char cr_ch"
  by (simp_all add: is_ws_char_def)

lemma is_digit_char_disjoint:
  assumes "is_digit_char c"
  shows "\<not> is_ws_char c" and "\<not> is_alpha_char c" and "\<not> is_ident_start c"
    and "c \<noteq> CHR ''-''" and "c \<noteq> CHR ''.''" and "c \<noteq> CHR ''=''"
    and "c \<noteq> CHR ''/''" and "c \<noteq> CHR ''e''" and "c \<noteq> CHR ''E''"
  using assms
  unfolding is_digit_char_def is_ws_char_def is_alpha_char_def is_ident_start_def
    tab_ch_def nl_ch_def cr_ch_def
  by (auto simp: of_char_of of_char_eq_iff[where 'a=nat, symmetric])

lemma is_ident_start_disjoint:
  assumes "is_ident_start c"
  shows "\<not> is_ws_char c" and "\<not> is_digit_char c"
    and "c \<noteq> CHR ''-''" and "c \<noteq> CHR ''.''" and "c \<noteq> CHR ''/''"
  using assms
  unfolding is_ident_start_def is_alpha_char_def is_ws_char_def is_digit_char_def
    tab_ch_def nl_ch_def cr_ch_def
  by (auto simp: of_char_of of_char_eq_iff[where 'a=nat, symmetric])

section \<open>List Helpers: \<open>take_while\<close> and \<open>join_sep\<close>\<close>

fun take_while :: "('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list \<times> 'a list" where
  "take_while P [] = ([], [])"
| "take_while P (c # cs) =
     (if P c then let (xs, rest) = take_while P cs in (c # xs, rest)
      else ([], c # cs))"

lemma take_while_eq_takeWhile_dropWhile:
  "take_while P xs = (takeWhile P xs, dropWhile P xs)"
  by (induction xs) (auto split: prod.splits)

lemma take_while_len: "length (snd (take_while P xs)) \<le> length xs"
  by (simp add: take_while_eq_takeWhile_dropWhile length_dropWhile_le)

lemma take_while_pair_len: "(a, b) = take_while P xs \<Longrightarrow> length b \<le> length xs"
  by (metis snd_conv take_while_len)

lemma take_while_append:
  assumes "\<forall>c \<in> set xs. P c" "ys = [] \<or> \<not> P (hd ys)"
  shows "take_while P (xs @ ys) = (xs, ys)"
  using assms(1)
proof (induction xs)
  case Nil
  with assms(2) show ?case by (cases ys) simp_all
next
  case (Cons a xs)
  then show ?case by simp
qed

lemma takeWhile_dropWhile_eq:
  assumes "list_all P xs" "ys = [] \<or> \<not> P (hd ys)"
  shows "takeWhile P (xs @ ys) = xs" and "dropWhile P (xs @ ys) = ys"
  using take_while_append[of xs P ys] assms
  by (simp_all add: take_while_eq_takeWhile_dropWhile list_all_iff)

fun join_sep :: "'a list \<Rightarrow> 'a list list \<Rightarrow> 'a list" where
  "join_sep _ [] = []"
| "join_sep _ [s] = s"
| "join_sep sep (s # ss) = s @ sep @ join_sep sep ss"

section \<open>Integer Formatting and Digit Parsing\<close>

definition nat_of_digits :: "string \<Rightarrow> nat" where
  "nat_of_digits ds = foldl (\<lambda>acc c. acc * 10 + digit_val c) 0 ds"

function print_nat_pos :: "nat \<Rightarrow> string" where
  "print_nat_pos n =
     (if n = 0 then ''''
      else print_nat_pos (n div 10) @ [digit_char (n mod 10)])"
  by pat_completeness auto
termination by (relation "Wellfounded.measure id") auto

declare print_nat_pos.simps[simp del]

definition print_nat :: "nat \<Rightarrow> string" where
  "print_nat n = (if n = 0 then ''0'' else print_nat_pos n)"

definition print_int :: "int \<Rightarrow> string" where
  "print_int i =
     (if i < 0 then CHR ''-'' # print_nat (nat (- i)) else print_nat (nat i))"

lemma nat_of_digits_foldl_shift:
  "foldl (\<lambda>acc c. acc * 10 + digit_val c) a ds = a * 10 ^ length ds + nat_of_digits ds"
  unfolding nat_of_digits_def
proof (induction ds arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons c ds)
  have lhs: "foldl (\<lambda>acc c. acc * 10 + digit_val c) a (c # ds) =
             (a * 10 + digit_val c) * 10 ^ length ds +
             foldl (\<lambda>acc c. acc * 10 + digit_val c) 0 ds"
    using Cons.IH[of "a * 10 + digit_val c"] by simp
  have rhs: "foldl (\<lambda>acc c. acc * 10 + digit_val c) 0 (c # ds) =
             digit_val c * 10 ^ length ds +
             foldl (\<lambda>acc c. acc * 10 + digit_val c) 0 ds"
    using Cons.IH[of "digit_val c"] by simp
  show ?case unfolding lhs rhs by (simp add: algebra_simps)
qed

lemma nat_of_digits_append:
  "nat_of_digits (xs @ ys) = nat_of_digits xs * 10 ^ length ys + nat_of_digits ys"
proof -
  have "nat_of_digits (xs @ ys) = foldl (\<lambda>acc c. acc * 10 + digit_val c) (nat_of_digits xs) ys"
    by (simp add: nat_of_digits_def foldl_append)
  also have "... = nat_of_digits xs * 10 ^ length ys + nat_of_digits ys"
    by (rule nat_of_digits_foldl_shift)
  finally show ?thesis .
qed

lemma nat_of_digits_snoc[simp]:
  "nat_of_digits (xs @ [c]) = nat_of_digits xs * 10 + digit_val c"
  by (simp add: nat_of_digits_def)

lemma nat_of_digits_singleton[simp]:
  "nat_of_digits [c] = digit_val c"
  by (simp add: nat_of_digits_def)

lemma nat_of_digits_replicate_zero[simp]:
  "nat_of_digits (replicate k (CHR ''0'')) = 0"
  by (induction k) (simp_all add: nat_of_digits_def digit_val_def)

lemma print_nat_pos_nonempty: "n > 0 \<Longrightarrow> print_nat_pos n \<noteq> []"
  by (induction n rule: print_nat_pos.induct) (subst print_nat_pos.simps, auto)

lemma print_nat_pos_digits: "list_all is_digit_char (print_nat_pos n)"
  by (induction n rule: print_nat_pos.induct)
     (subst print_nat_pos.simps, auto simp: list_all_iff)

lemma print_nat_nonempty[simp]: "print_nat n \<noteq> []"
  by (auto simp: print_nat_def print_nat_pos_nonempty)

lemma print_nat_digits[simp]: "list_all is_digit_char (print_nat n)"
  by (auto simp: print_nat_def print_nat_pos_digits)

lemma nat_of_digits_print_nat_pos[simp]:
  "nat_of_digits (print_nat_pos n) = n"
proof (induction n rule: print_nat_pos.induct)
  case (1 n)
  show ?case
  proof (cases "n = 0")
    case True
    then show ?thesis by (subst print_nat_pos.simps) (simp add: nat_of_digits_def)
  next
    case False
    with 1 have ih: "nat_of_digits (print_nat_pos (n div 10)) = n div 10" by simp
    from False have "print_nat_pos n = print_nat_pos (n div 10) @ [digit_char (n mod 10)]"
      by (subst print_nat_pos.simps) simp
    then have "nat_of_digits (print_nat_pos n) = (n div 10) * 10 + n mod 10"
      using ih by simp
    then show ?thesis by simp
  qed
qed

lemma nat_of_digits_print_nat[simp]:
  "nat_of_digits (print_nat n) = n"
  by (simp add: print_nat_def digit_val_def)

lemma print_int_head_props:
  shows "print_int i \<noteq> []"
    and "\<not> is_ws_char (hd (print_int i))"
    and "hd (print_int i) \<noteq> CHR ''.''"
    and "hd (print_int i) \<noteq> CHR ''/''"
proof -
  have minus_props: "\<not> is_ws_char (CHR ''-'')" "CHR ''-'' \<noteq> CHR ''.''" "CHR ''-'' \<noteq> CHR ''/''"
    by (auto simp: is_ws_char_def tab_ch_def nl_ch_def cr_ch_def
                   of_char_eq_iff[where 'a=nat, symmetric] of_char_of)
  obtain d ds where d_eq: "print_nat (nat i) = d # ds"
    using print_nat_nonempty[of "nat i"] by (cases "print_nat (nat i)") auto
  from print_nat_digits[of "nat i"] d_eq have d_dig: "is_digit_char d" by simp
  from is_digit_char_disjoint[OF d_dig]
  have d_props: "\<not> is_ws_char d" "d \<noteq> CHR ''.''" "d \<noteq> CHR ''/''" by simp_all
  show "print_int i \<noteq> []"
    by (simp add: print_int_def)
  show "\<not> is_ws_char (hd (print_int i))"
    and "hd (print_int i) \<noteq> CHR ''.''"
    and "hd (print_int i) \<noteq> CHR ''/''"
    using minus_props d_eq d_props by (simp_all add: print_int_def)
qed

lemma dropWhile_is_ws_print_int[simp]:
  "dropWhile is_ws_char (print_int i @ rest) = print_int i @ rest"
  using print_int_head_props(1,2)[of i]
  by (cases "print_int i") simp_all

lemma dropWhile_is_ws_print_int_nil[simp]:
  "dropWhile is_ws_char (print_int i) = print_int i"
  using dropWhile_is_ws_print_int[of i "[]"] by simp

end
