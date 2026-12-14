theory MLIRSyntaxProofs
  imports MLIRSyntax
begin

section \<open>Helper Lemmas for Characters, Digits, and Strings\<close>

declare print_nat_pos.simps[simp del]

lemma of_char_lt_256: "(of_char c :: nat) < 256"
proof -
  have "of_char (char_of (of_char c :: nat)) = (of_char c :: nat) mod 256"
    by (rule of_char_of)
  then have "(of_char c :: nat) = (of_char c :: nat) mod 256"
    by simp
  then show ?thesis by simp
qed

lemma take_while_len: "length (snd (take_while P xs)) \<le> length xs"
  by (induction xs) (auto split: if_splits prod.splits)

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

lemma digit_val_digit_char[simp]: "d < 10 \<Longrightarrow> digit_val (digit_char d) = d"
  by (simp add: digit_val_def digit_char_def)

lemma is_digit_digit_char[simp]: "d < 10 \<Longrightarrow> is_digit_char (digit_char d)"
  by (simp add: is_digit_char_def digit_char_def)

lemma hex_val_hex_char[simp]: "d < 16 \<Longrightarrow> hex_val (hex_char d) = Some d"
  by (auto simp: hex_val_def hex_char_def Let_def)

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
  "quote_ch \<noteq> CHR ''%''" "quote_ch \<noteq> CHR ''-''" "quote_ch \<noteq> CHR ''/''"
  "CHR ''%'' \<noteq> quote_ch" "CHR ''-'' \<noteq> quote_ch" "CHR ''/'' \<noteq> quote_ch"
  by (rule char_neqI, simp add: quote_ch_def bslash_ch_def nl_ch_def tab_ch_def cr_ch_def of_char_of)+

lemma special_chars_printable[simp]:
  "is_printable_ascii quote_ch" "is_printable_ascii bslash_ch"
  "\<not> is_printable_ascii nl_ch" "\<not> is_printable_ascii tab_ch" "\<not> is_printable_ascii cr_ch"
  by (simp_all add: quote_ch_def bslash_ch_def nl_ch_def tab_ch_def cr_ch_def
      is_printable_ascii_def of_char_of)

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

lemma print_nat_pos_nonempty: "n > 0 \<Longrightarrow> print_nat_pos n \<noteq> []"
  by (induction n rule: print_nat_pos.induct) (subst print_nat_pos.simps, auto)

lemma print_nat_pos_digits: "\<forall>c \<in> set (print_nat_pos n). is_digit_char c"
  by (induction n rule: print_nat_pos.induct) (subst print_nat_pos.simps, auto)

lemma print_nat_nonempty[simp]: "print_nat n \<noteq> []"
  by (auto simp: print_nat_def print_nat_pos_nonempty)

lemma print_nat_digits: "\<forall>c \<in> set (print_nat n). is_digit_char c"
proof (cases "n = 0")
  case True
  then show ?thesis by (simp add: print_nat_def is_digit_char_def)
next
  case False
  then show ?thesis by (simp add: print_nat_def print_nat_pos_digits)
qed

lemma nat_of_digits_snoc[simp]:
  "nat_of_digits (xs @ [c]) = nat_of_digits xs * 10 + digit_val c"
  by (simp add: nat_of_digits_def)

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
    with 1 have IH: "nat_of_digits (print_nat_pos (n div 10)) = n div 10" by simp
    from False have "print_nat_pos n = print_nat_pos (n div 10) @ [digit_char (n mod 10)]"
      by (subst print_nat_pos.simps) simp
    then have "nat_of_digits (print_nat_pos n) = (n div 10) * 10 + n mod 10"
      using IH by simp
    then show ?thesis by simp
  qed
qed

lemma nat_of_digits_print_nat[simp]:
  "nat_of_digits (print_nat n) = n"
proof (cases "n = 0")
  case True
  then show ?thesis by (simp add: print_nat_def nat_of_digits_def digit_val_def)
next
  case False
  then show ?thesis by (simp add: print_nat_def)
qed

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
          proof (cases "e = quote_ch \<or> e = bslash_ch \<or> e = CHR ''n'' \<or> e = CHR ''t'' \<or> e = CHR ''r''")
            case True_e: True
            from "1.prems" \<open>cs = c # cs1\<close> \<open>cs1 = e # cs2\<close>
            have lsb: "lex_string_body (c # e # cs2) = Some (s, rest)" by simp
            from lsb False True True_e "1.IH"[rule_format, of cs2] \<open>cs = c # cs1\<close> \<open>cs1 = e # cs2\<close>
            show ?thesis by (auto split: if_splits)
          next
            case False_e: False
            show ?thesis
            proof (cases cs2)
              case Nil
              from "1.prems" \<open>cs = c # cs1\<close> \<open>cs1 = e # cs2\<close> Nil False True False_e
              show ?thesis by simp
            next
              case (Cons e2 cs3)
              from "1.prems" \<open>cs = c # cs1\<close> \<open>cs1 = e # cs2\<close> Cons
              have lsb: "lex_string_body (c # e # e2 # cs3) = Some (s, rest)" by simp
              from lsb False True False_e "1.IH"[rule_format, of cs3] \<open>cs = c # cs1\<close> \<open>cs1 = e # cs2\<close> Cons
              show ?thesis by (auto split: option.splits)
            qed
          qed
        qed
      next
        case False_bs: False
        from "1.prems" \<open>cs = c # cs1\<close>
        have lsb: "lex_string_body (c # cs1) = Some (s, rest)" by simp
        from lsb False False_bs "1.IH"[rule_format, of cs1] \<open>cs = c # cs1\<close>
        show ?thesis by (auto split: if_splits)
      qed
    qed
  qed
qed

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
    then show ?thesis
      by (simp add: escape_mlir_char_def)
  next
    case B
    then show ?thesis
      by (simp add: escape_mlir_char_def)
  next
    case N
    then show ?thesis
      by (simp add: escape_mlir_char_def)
  next
    case T
    then show ?thesis
      by (simp add: escape_mlir_char_def)
  next
    case R
    then show ?thesis
      by (simp add: escape_mlir_char_def)
  next
    case P
    then show ?thesis
      by (simp add: escape_mlir_char_def)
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
      by (simp add: escape_mlir_char_def hex_char_not_special eq_c)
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

section \<open>Lexer Fuel Independence and Compositional Lemmas\<close>

lemma lex_mlir_aux_indep:
  "length cs \<le> n \<Longrightarrow> length cs \<le> m \<Longrightarrow> lex_mlir_aux n cs = lex_mlir_aux m cs"
proof (induction n arbitrary: m cs)
  case 0
  then have "cs = []" by simp
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases cs)
    case Nil
    then show ?thesis by simp
  next
    case (Cons c cs')
    from Suc.prems(2) Cons obtain m' where m_eq: "m = Suc m'" by (cases m) auto
    from Suc.prems Cons m_eq have len_n: "length cs' \<le> n" and len_m: "length cs' \<le> m'" by simp_all
    have take_sub: "length (snd (take_while P cs')) \<le> n \<and> length (snd (take_while P cs')) \<le> m'" for P
      using take_while_len[of P cs'] len_n len_m by arith
    have str_sub: "lex_string_body cs' = Some (s, r) \<Longrightarrow> length r \<le> n \<and> length r \<le> m'" for s r
      using lex_string_body_len[of cs' s r] len_n len_m by arith
    show ?thesis
      unfolding Cons m_eq
      apply (simp only: lex_mlir_aux.simps)
      apply (intro if_cong refl)
      subgoal using Suc.IH[OF len_n len_m] .
      subgoal
      proof (cases cs')
        case Nil
        then show ?thesis by simp
      next
        case (Cons c2 cs'')
        have l1: "length (snd (take_while (\<lambda>x. x \<noteq> nl_ch) cs'')) \<le> n"
         and l2: "length (snd (take_while (\<lambda>x. x \<noteq> nl_ch) cs'')) \<le> m'"
          using take_while_len[of "\<lambda>x. x \<noteq> nl_ch" cs''] len_n len_m Cons by simp_all
        show ?thesis
          using Cons Suc.IH[OF l1 l2] by simp
      qed
      subgoal using Suc.IH[OF len_n len_m] by simp
      subgoal
      proof (cases cs')
        case Nil
        then show ?thesis using Suc.IH[of "[]" m'] by simp
      next
        case (Cons c2 cs'')
        have l1: "length cs'' \<le> n" and l2: "length cs'' \<le> m'"
          using len_n len_m Cons by simp_all
        show ?thesis
          using Cons Suc.IH[OF len_n len_m] Suc.IH[OF l1 l2] by simp
      qed
      subgoal
        using Suc.IH[OF take_sub[of is_ssa_char, THEN conjunct1]
                        take_sub[of is_ssa_char, THEN conjunct2]]
        by (cases "take_while is_ssa_char cs'") simp_all
      subgoal
      proof (cases "lex_string_body cs'")
        case None
        then show ?thesis by simp
      next
        case (Some p)
        then obtain s r where sr: "lex_string_body cs' = Some (s, r)" by (cases p) auto
        from str_sub[OF sr] have l1: "length r \<le> n" and l2: "length r \<le> m'" by blast+
        show ?thesis using sr Suc.IH[OF l1 l2] by simp
      qed
      subgoal
        using Suc.IH[OF take_sub[of is_digit_char, THEN conjunct1]
                        take_sub[of is_digit_char, THEN conjunct2]]
        by (cases "take_while is_digit_char cs'") simp_all
      subgoal
        using Suc.IH[OF take_sub[of is_ident_char, THEN conjunct1]
                        take_sub[of is_ident_char, THEN conjunct2]]
        by (cases "take_while is_ident_char cs'") simp_all
      done
  qed
qed

lemma lex_mlir_unfold:
  "lex_mlir (c # cs) = lex_mlir_aux (Suc (length cs)) (c # cs)"
  by (simp add: lex_mlir_def)

lemma lex_mlir_ws:
  "is_ws_char c \<Longrightarrow> lex_mlir (c # cs) = lex_mlir cs"
  by (simp add: lex_mlir_def)

lemma lex_mlir_ws_str:
  "\<forall>c \<in> set ws. is_ws_char c \<Longrightarrow> lex_mlir (ws @ cs) = lex_mlir cs"
  by (induction ws) (simp_all add: lex_mlir_ws)

lemma lex_char_concrete[simp]:
  "is_ws_char (CHR '' '')"
  "is_ws_char tab_ch"
  "is_ws_char nl_ch"
  "is_ws_char cr_ch"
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

lemma lex_mlir_char_tok:
  assumes "is_punct_char c"
  shows "lex_mlir (c # cs) = map_option (Cons (MTPunct c)) (lex_mlir cs)"
proof -
  have "lex_mlir_aux (Suc (length cs)) (c # cs) =
        map_option (Cons (MTPunct c)) (lex_mlir_aux (length cs) cs)"
    using assms lex_punct_disj[OF assms] by simp
  then show ?thesis by (simp add: lex_mlir_def)
qed

lemma lex_mlir_arrow:
  "lex_mlir (''->'' @ cs) = map_option (Cons MTArrow) (lex_mlir cs)"
proof -
  have "lex_mlir_aux (length cs) cs = lex_mlir_aux (Suc (length cs)) cs"
    by (rule lex_mlir_aux_indep) simp_all
  moreover have "lex_mlir_aux (Suc (Suc (length cs))) (CHR ''-'' # CHR ''>'' # cs) =
                 map_option (Cons MTArrow) (lex_mlir_aux (Suc (length cs)) cs)"
    by simp
  ultimately show ?thesis by (simp add: lex_mlir_def)
qed

lemma lex_mlir_minus:
  "cs = [] \<or> hd cs \<noteq> CHR ''>'' \<Longrightarrow>
   lex_mlir (''-'' @ cs) = map_option (Cons MTMinus) (lex_mlir cs)"
proof (cases cs)
  case Nil
  then show ?thesis by (simp add: lex_mlir_def)
next
  case (Cons c cs')
  assume "cs = [] \<or> hd cs \<noteq> CHR ''>''"
  with Cons have ne: "c \<noteq> CHR ''>''" by simp
  have eq1: "lex_mlir_aux (Suc (Suc (length cs'))) (CHR ''-'' # c # cs') =
             map_option (Cons MTMinus) (lex_mlir_aux (Suc (length cs')) (c # cs'))"
    using ne by simp
  show ?thesis using Cons eq1 by (simp add: lex_mlir_def)
qed

lemma lex_mlir_ssa:
  assumes "wf_ssa_name s" "cs = [] \<or> \<not> is_ssa_char (hd cs)"
  shows "lex_mlir (''%'' @ s @ cs) = map_option (Cons (MTSSA s)) (lex_mlir cs)"
proof -
  from assms have s_ne: "s \<noteq> []" and s_ch: "\<forall>c \<in> set s. is_ssa_char c"
    unfolding wf_ssa_name_def by auto
  have tw: "take_while is_ssa_char (s @ cs) = (s, cs)"
    by (rule take_while_append[OF s_ch assms(2)])
  have len_eq: "lex_mlir_aux (length (s @ cs)) cs = lex_mlir_aux (length cs) cs"
    by (rule lex_mlir_aux_indep) simp_all
  have eq1: "lex_mlir_aux (Suc (length (s @ cs))) (CHR ''%'' # s @ cs) =
             map_option (Cons (MTSSA s)) (lex_mlir_aux (length (s @ cs)) cs)"
    using s_ne tw by simp
  show ?thesis using eq1 len_eq by (simp add: lex_mlir_def)
qed

lemma lex_mlir_str:
  "lex_mlir (quote_mlir_str s @ cs) = map_option (Cons (MTString s)) (lex_mlir cs)"
proof -
  have len_le: "length cs \<le> length (escape_mlir_str s @ quote_ch # cs)" by simp
  have indep: "lex_mlir_aux (length (escape_mlir_str s @ quote_ch # cs)) cs = lex_mlir_aux (length cs) cs"
    by (rule lex_mlir_aux_indep[OF len_le]) simp
  have eq1: "lex_mlir_aux (Suc (length (escape_mlir_str s @ quote_ch # cs)))
               (quote_ch # escape_mlir_str s @ quote_ch # cs) =
             map_option (Cons (MTString s)) (lex_mlir_aux (length (escape_mlir_str s @ quote_ch # cs)) cs)"
    using lex_string_body_escape[of s cs] by simp
  show ?thesis using eq1 indep by (simp add: quote_mlir_str_def lex_mlir_def)
qed

lemma lex_mlir_nat:
  assumes "cs = [] \<or> \<not> is_digit_char (hd cs)"
  shows "lex_mlir (print_nat n @ cs) = map_option (Cons (MTNat n)) (lex_mlir cs)"
proof -
  obtain d ds where d_eq: "print_nat n = d # ds"
    using print_nat_nonempty[of n] by (cases "print_nat n") auto
  from print_nat_digits[of n] d_eq have d_dig: "is_digit_char d"
    and ds_dig: "\<forall>c \<in> set ds. is_digit_char c" by simp_all
  have tw: "take_while is_digit_char (ds @ cs) = (ds, cs)"
    by (rule take_while_append[OF ds_dig assms])
  have nat_eq: "nat_of_digits (d # ds) = n"
    using d_eq nat_of_digits_print_nat[of n] by simp
  have indep: "lex_mlir_aux (length (ds @ cs)) cs = lex_mlir_aux (length cs) cs"
    by (rule lex_mlir_aux_indep) simp_all
  have eq1: "lex_mlir_aux (Suc (length (ds @ cs))) (d # ds @ cs) =
             map_option (Cons (MTNat n)) (lex_mlir_aux (length (ds @ cs)) cs)"
    using d_dig lex_digit_disj[OF d_dig] tw nat_eq by simp
  show ?thesis using d_eq eq1 indep by (simp add: lex_mlir_def)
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
  assumes "s \<noteq> []" "is_ident_start (hd s)" "\<forall>c \<in> set s. is_ident_char c"
          "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (s @ cs) = map_option (Cons (MTIdent s)) (lex_mlir cs)"
proof -
  obtain c xs where s_eq: "s = c # xs" using assms(1) by (cases s) auto
  from assms(2) s_eq have c_start: "is_ident_start c" by simp
  from assms(3) s_eq have xs_ch: "\<forall>x \<in> set xs. is_ident_char x" by simp
  have tw: "take_while is_ident_char (xs @ cs) = (xs, cs)"
    by (rule take_while_append[OF xs_ch assms(4)])
  have indep: "lex_mlir_aux (length (xs @ cs)) cs = lex_mlir_aux (length cs) cs"
    by (rule lex_mlir_aux_indep) simp_all
  have eq1: "lex_mlir_aux (Suc (length (xs @ cs))) (c # xs @ cs) =
             map_option (Cons (MTIdent (c # xs))) (lex_mlir_aux (length (xs @ cs)) cs)"
    using c_start lex_ident_disj[OF c_start] tw by simp
  show ?thesis using s_eq eq1 indep by (simp add: lex_mlir_def)
qed

section \<open>Token Representation and Lexer Roundtrip\<close>

fun toks_of_scalar_ty :: "scalar_ty \<Rightarrow> mlir_tok list" where
  "toks_of_scalar_ty TReal = [MTBang, MTIdent ''vdist.real'']"
| "toks_of_scalar_ty TDist =
     [MTBang, MTIdent ''vdist.dist'', MTLAngle, MTBang, MTIdent ''vdist.real'', MTRAngle]"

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
          [MTSSA dst, MTEq, MTString ''memref.alloca'', MTLParen, MTRParen,
           MTLAngle, MTLBrace, MTIdent ''operandSegmentSizes'', MTEq, MTIdent ''array'',
           MTLAngle, MTIdent ''i32'', MTColon, MTNat 0, MTComma, MTNat 0, MTRAngle,
           MTRBrace, MTRAngle, MTColon, MTLParen, MTRParen, MTArrow] @
          toks_of_memref_ty t
      | IRStore val slot \<Rightarrow>
          [MTString ''memref.store'', MTLParen, MTSSA val, MTComma, MTSSA slot, MTRParen,
           MTColon, MTLParen] @ toks_of_ty (lookup_ty ssa_tys val) @ [MTComma] @
          toks_of_memref_ty (lookup_ty slot_tys slot) @
          [MTRParen, MTArrow, MTLParen, MTRParen]
      | IRLoad dst slot t \<Rightarrow>
          [MTSSA dst, MTEq, MTString ''memref.load'', MTLParen, MTSSA slot, MTRParen,
           MTColon, MTLParen] @ toks_of_memref_ty t @ [MTRParen, MTArrow] @ toks_of_ty t
      | IRConst dst r \<Rightarrow>
          [MTSSA dst, MTEq, MTString ''vdist.const'', MTLParen, MTRParen,
           MTLAngle, MTLBrace, MTIdent ''value'', MTEq] @ toks_of_rat r @
          [MTRBrace, MTRAngle, MTColon, MTLParen, MTRParen, MTArrow, MTBang, MTIdent ''vdist.real'']
      | IRDist dst law \<Rightarrow>
          [MTSSA dst, MTEq, MTString ''vdist.dist'', MTLParen, MTRParen,
           MTLAngle, MTLBrace, MTIdent ''law'', MTEq, MTString law,
           MTRBrace, MTRAngle, MTColon, MTLParen, MTRParen, MTArrow,
           MTBang, MTIdent ''vdist.dist'', MTLAngle, MTBang, MTIdent ''vdist.real'', MTRAngle]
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
           MTColon, MTLParen, MTBang, MTIdent ''vdist.dist'', MTLAngle, MTBang,
           MTIdent ''vdist.real'', MTRAngle, MTRParen, MTArrow, MTBang,
           MTIdent ''vdist.dist'', MTLAngle, MTBang, MTIdent ''vdist.real'', MTRAngle])"

fun toks_of_ir_ops :: "(ssa \<Rightarrow> ty option) \<Rightarrow> (ssa \<Rightarrow> ty option) \<Rightarrow> ir_op list \<Rightarrow> mlir_tok list" where
  "toks_of_ir_ops _ _ [] = []"
| "toks_of_ir_ops ssa_tys slot_tys (op # ops) =
     (let (ssa_tys', slot_tys') = step_ir_tys (ssa_tys, slot_tys) op in
      toks_of_ir_op ssa_tys slot_tys op @ toks_of_ir_ops ssa_tys' slot_tys' ops)"

definition toks_of_ir_prog :: "ir_prog \<Rightarrow> mlir_tok list" where
  "toks_of_ir_prog p =
     (case p of
        IRProg ops ret_ssa ret_ty \<Rightarrow>
          [MTString ''builtin.module'', MTLParen, MTRParen, MTLParen, MTLBrace,
           MTString ''func.func'', MTLParen, MTRParen, MTLAngle, MTLBrace,
           MTIdent ''function_type'', MTEq, MTLParen, MTRParen, MTArrow] @
          toks_of_ty ret_ty @
          [MTComma, MTIdent ''sym_name'', MTEq, MTString ''main'',
           MTRBrace, MTRAngle, MTLParen, MTLBrace] @
          toks_of_ir_ops Map.empty Map.empty ops @
          [MTString ''vdist.return'', MTLParen, MTSSA ret_ssa, MTRParen,
           MTColon, MTLParen] @ toks_of_ty ret_ty @
          [MTRParen, MTArrow, MTLParen, MTRParen,
           MTRBrace, MTRParen, MTColon, MTLParen, MTRParen, MTArrow, MTLParen, MTRParen,
           MTRBrace, MTRParen, MTColon, MTLParen, MTRParen, MTArrow, MTLParen, MTRParen])"

lemma map_option_app:
  "map_option (\<lambda>xs. a @ xs) (map_option (\<lambda>xs. b @ xs) x) = map_option (\<lambda>xs. (a @ b) @ xs) x"
  by (cases x) simp_all

lemma map_option_Cons_app:
  "map_option (Cons a) (map_option (\<lambda>xs. b @ xs) x) = map_option (\<lambda>xs. (a # b) @ xs) x"
  by (cases x) simp_all

lemma lex_mlir_ident_lit:
  assumes "s \<noteq> []" "is_ident_start (hd s)" "\<forall>c \<in> set s. is_ident_char c"
          "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (s @ cs) = map_option (Cons (MTIdent s)) (lex_mlir cs)"
  using lex_mlir_ident[OF assms] .

lemma lex_mlir_print_scalar_ty:
  assumes "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (print_scalar_ty st @ cs) =
           map_option (\<lambda>ts. toks_of_scalar_ty st @ ts) (lex_mlir cs)"
proof (cases st)
  case TReal
  have id: "''vdist.real'' \<noteq> []" "is_ident_start (hd ''vdist.real'')"
           "\<forall>c \<in> set ''vdist.real''. is_ident_char c"
    by (auto simp: is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
  show ?thesis
    using TReal lex_mlir_char_tok[of "CHR ''!''"] lex_mlir_ident[OF id assms]
    by (simp add: option.map_comp o_def)
next
  case TDist
  have id1: "''vdist.dist'' \<noteq> []" "is_ident_start (hd ''vdist.dist'')"
            "\<forall>c \<in> set ''vdist.dist''. is_ident_char c"
   and id2: "''vdist.real'' \<noteq> []" "is_ident_start (hd ''vdist.real'')"
            "\<forall>c \<in> set ''vdist.real''. is_ident_char c"
    by (auto simp: is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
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
    by (simp add: option.map_comp o_def)
qed

lemma lex_mlir_join_scalar_tys:
  assumes "sts \<noteq> []" "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (join_comma (map print_scalar_ty sts) @ cs) =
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
    have jc: "join_comma (map print_scalar_ty (st # st2 # sts'')) @ cs =
              print_scalar_ty st @ '', '' @ join_comma (map print_scalar_ty (st2 # sts'')) @ cs"
      by simp
    have ni: "'', '' @ join_comma (map print_scalar_ty (st2 # sts'')) @ cs = [] \<or>
              \<not> is_ident_char (hd ('', '' @ join_comma (map print_scalar_ty (st2 # sts'')) @ cs))"
      by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
    have ws: "is_ws_char (CHR '' '')" by (simp add: is_ws_char_def)
    have IH: "lex_mlir (join_comma (map print_scalar_ty (st2 # sts'')) @ cs) =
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
  have id: "''vdist.vec'' \<noteq> []" "is_ident_start (hd ''vdist.vec'')"
           "\<forall>c \<in> set ''vdist.vec''. is_ident_char c"
    by (auto simp: is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
  have ni1: "''<'' @ join_comma (map print_scalar_ty sts) @ ''>'' @ cs = [] \<or>
             \<not> is_ident_char (hd (''<'' @ join_comma (map print_scalar_ty sts) @ ''>'' @ cs))"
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
  have id: "''memref'' \<noteq> []" "is_ident_start (hd ''memref'')"
           "\<forall>c \<in> set ''memref''. is_ident_char c"
    by (auto simp: is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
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

lemma lex_mlir_print_rat:
  "lex_mlir (print_rat r @ cs) = map_option (\<lambda>ts. toks_of_rat r @ ts) (lex_mlir cs)"
proof -
  obtain n d where nd: "quotient_of r = (n, d)" by (cases "quotient_of r") auto
  have id: "''vdist.rat'' \<noteq> []" "is_ident_start (hd ''vdist.rat'')"
           "\<forall>c \<in> set ''vdist.rat''. is_ident_char c"
    by (auto simp: is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
  have ni1: "''<'' @ print_int n @ '', '' @ print_int d @ ''>'' @ cs = [] \<or>
             \<not> is_ident_char (hd (''<'' @ print_int n @ '', '' @ print_int d @ ''>'' @ cs))"
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  have ndig1: "'', '' @ print_int d @ ''>'' @ cs = [] \<or>
               \<not> is_digit_char (hd ('', '' @ print_int d @ ''>'' @ cs))"
    by (auto simp: is_digit_char_def)
  have ndig2: "''>'' @ cs = [] \<or> \<not> is_digit_char (hd (''>'' @ cs))"
    by (auto simp: is_digit_char_def)
  have ws: "is_ws_char (CHR '' '')" by (simp add: is_ws_char_def)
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
    by (simp add: print_rat_def toks_of_rat_def toks_of_int_def option.map_comp o_def)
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
    by (auto simp: wf_ir_op_step_def split: if_splits)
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
    by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRConst dst r)
  with assms(1) have wfn: "wf_ssa_name dst"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> TScalar TReal)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def split: if_splits)
  have wft: "wf_ty (TScalar TReal)" by simp
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRDist dst law)
  with assms(1) have wfn: "wf_ssa_name dst"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> TScalar TDist)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def split: if_splits)
  have wft: "wf_ty (TScalar TDist)" by simp
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IROp dst bop l r res_\<tau>)
  with assms(1) have wfn: "wf_ssa_name dst" and wft: "wf_ty res_\<tau>"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> res_\<tau>)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRDot dst l r res_\<tau>)
  with assms(1) have wfn: "wf_ssa_name dst" and wft: "wf_ty res_\<tau>"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> res_\<tau>)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def split: option.splits ty.splits if_splits)
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRVec dst elems res_\<tau>)
  with assms(1) have wfn: "wf_ssa_name dst" and wft: "wf_ty res_\<tau>"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> res_\<tau>)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def split: if_splits)
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRExtract dst v idx res_\<tau>)
  with assms(1) have wfn: "wf_ssa_name dst" and wft: "wf_ty res_\<tau>"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> res_\<tau>)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def split: option.splits ty.splits if_splits)
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
next
  case (IRInstance dst src)
  with assms(1) have wfn: "wf_ssa_name dst"
    and eq: "ssa_tys' = ssa_tys(dst \<mapsto> TScalar TDist)" "slot_tys' = slot_tys"
    by (auto simp: wf_ir_op_step_def split: option.splits ty.splits scalar_ty.splits if_splits)
  have wft: "wf_ty (TScalar TDist)" by simp
  show ?thesis unfolding eq using wf_env_upd[OF assms(2) wfn wft] assms(3) by blast
qed

lemma pct_append_eq_Cons[simp]:
  "((@) ''%'') = ((#) (CHR ''%''))"
  by (intro ext) simp

lemma lex_mlir_join_ssa_list:
  assumes "elems \<noteq> []" "\<forall>e \<in> set elems. wf_ssa_name e"
          "cs = [] \<or> \<not> is_ssa_char (hd cs)"
  shows "lex_mlir (join_comma (map (\<lambda>e. ''%'' @ e) elems) @ cs) =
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
    have jc: "join_comma (map (\<lambda>e. ''%'' @ e) (e # e2 # es')) @ cs =
              (''%'' @ e) @ '', '' @ join_comma (map (\<lambda>e. ''%'' @ e) (e2 # es')) @ cs"
      by simp
    have ns: "'', '' @ join_comma (map (\<lambda>e. ''%'' @ e) (e2 # es')) @ cs = [] \<or>
              \<not> is_ssa_char (hd ('', '' @ join_comma (map (\<lambda>e. ''%'' @ e) (e2 # es')) @ cs))"
      by (auto simp: is_ssa_char_def is_alpha_char_def is_digit_char_def)
    have ws: "is_ws_char (CHR '' '')" by (simp add: is_ws_char_def)
    from Cons.prems(2) have wf_e: "wf_ssa_name e" and wf_es: "\<forall>x \<in> set (e2 # es'). wf_ssa_name x"
      using Cons by simp_all
    have IH: "lex_mlir (join_comma (map (\<lambda>e. ''%'' @ e) (e2 # es')) @ cs) =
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
  shows "lex_mlir (join_comma (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) elems) @ cs) =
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
    have jc: "join_comma (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) (e # e2 # es')) @ cs =
              print_ty (lookup_ty ssa_tys e) @ '', '' @
              join_comma (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) (e2 # es')) @ cs"
      by simp
    have ni: "'', '' @ join_comma (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) (e2 # es')) @ cs = [] \<or>
              \<not> is_ident_char (hd ('', '' @ join_comma (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) (e2 # es')) @ cs))"
      by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
    have ws: "is_ws_char (CHR '' '')" by (simp add: is_ws_char_def)
    from Cons.prems(2) have wf_es: "\<forall>x \<in> set (e2 # es'). \<exists>t. ssa_tys x = Some t \<and> wf_ty t"
      using Cons by simp_all
    have IH: "lex_mlir (join_comma (map (\<lambda>e. print_ty (lookup_ty ssa_tys e)) (e2 # es')) @ cs) =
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
  have ws: "is_ws_char (CHR '' '')" by (simp add: is_ws_char_def)
  have n_ssa: "c \<in> {CHR '' '', CHR ''='', CHR '','', CHR '')''} \<Longrightarrow> \<not> is_ssa_char c" for c
    by (auto simp: is_ssa_char_def is_alpha_char_def is_digit_char_def)
  have n_id: "c \<in> {CHR '' '', CHR ''='', CHR ''<'', CHR '':'', CHR ''}'', CHR '')'', CHR '',''} \<Longrightarrow>
              \<not> is_ident_char c" for c
    by (auto simp: is_ident_char_def is_alpha_char_def is_digit_char_def)
  have n_dig: "c \<in> {CHR '' ''} \<Longrightarrow> \<not> is_digit_char c" for c
    by (auto simp: is_digit_char_def)
  have id_ok:
    "''operandSegmentSizes'' \<noteq> [] \<and> is_ident_start (hd ''operandSegmentSizes'') \<and> (\<forall>c \<in> set ''operandSegmentSizes''. is_ident_char c)"
    "''array'' \<noteq> [] \<and> is_ident_start (hd ''array'') \<and> (\<forall>c \<in> set ''array''. is_ident_char c)"
    "''i32'' \<noteq> [] \<and> is_ident_start (hd ''i32'') \<and> (\<forall>c \<in> set ''i32''. is_ident_char c)"
    "''value'' \<noteq> [] \<and> is_ident_start (hd ''value'') \<and> (\<forall>c \<in> set ''value''. is_ident_char c)"
    "''vdist.real'' \<noteq> [] \<and> is_ident_start (hd ''vdist.real'') \<and> (\<forall>c \<in> set ''vdist.real''. is_ident_char c)"
    "''law'' \<noteq> [] \<and> is_ident_start (hd ''law'') \<and> (\<forall>c \<in> set ''law''. is_ident_char c)"
    "''vdist.dist'' \<noteq> [] \<and> is_ident_start (hd ''vdist.dist'') \<and> (\<forall>c \<in> set ''vdist.dist''. is_ident_char c)"
    "''index'' \<noteq> [] \<and> is_ident_start (hd ''index'') \<and> (\<forall>c \<in> set ''index''. is_ident_char c)"
    "''i64'' \<noteq> [] \<and> is_ident_start (hd ''i64'') \<and> (\<forall>c \<in> set ''i64''. is_ident_char c)"
    by (auto simp: is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
  show ?thesis
  proof (cases op)
    case (IRAlloca dst t)
    with assms(1) have wf_dst: "wf_ssa_name dst" and wf_t: "wf_ty t"
      by (auto simp: wf_ir_op_step_def split: if_splits)
    show ?thesis
      unfolding IRAlloca print_ir_op_def toks_of_ir_op_def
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
      unfolding IRStore print_ir_op_def toks_of_ir_op_def
      using lex_mlir_str lex_mlir_char_tok lex_mlir_ssa[OF wf_v] lex_mlir_ssa[OF wf_s]
        lex_mlir_ws[OF ws] lex_mlir_print_ty[OF wf_t1] lex_mlir_print_memref_ty[OF wf_t2]
        lex_mlir_arrow
      by (simp add: option.map_comp o_def n_ssa n_id)
  next
    case (IRLoad dst slot t)
    with assms(1) have wf_dst: "wf_ssa_name dst" and wf_t: "wf_ty t"
      and sl: "slot_tys slot = Some t"
      by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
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
      by (auto simp: wf_ir_op_step_def split: if_splits)
    show ?thesis
      unfolding IRConst print_ir_op_def toks_of_ir_op_def
      using lex_mlir_ssa[OF wf_dst] lex_mlir_ws[OF ws] lex_mlir_char_tok lex_mlir_str
        lex_mlir_ident[of "''value''"] lex_mlir_print_rat lex_mlir_arrow
        lex_mlir_ident[of "''vdist.real''" cs] id_ok assms(4)
      by (simp add: option.map_comp o_def n_ssa n_id)
  next
    case (IRDist dst law)
    with assms(1) have wf_dst: "wf_ssa_name dst"
      by (auto simp: wf_ir_op_step_def split: if_splits)
    show ?thesis
      unfolding IRDist print_ir_op_def toks_of_ir_op_def
      using lex_mlir_ssa[OF wf_dst] lex_mlir_ws[OF ws] lex_mlir_char_tok lex_mlir_str
        lex_mlir_ident[of "''law''"] lex_mlir_arrow
        lex_mlir_ident[of "''vdist.dist''"] lex_mlir_ident[of "''vdist.real''"] id_ok
      by (simp add: option.map_comp o_def n_ssa n_id)
  next
    case (IROp dst bop l r res_t)
    with assms(1) obtain l\<tau> r\<tau> where wf_dst: "wf_ssa_name dst" and wf_res: "wf_ty res_t"
      and sl: "ssa_tys l = Some l\<tau>" and sr: "ssa_tys r = Some r\<tau>"
      by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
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
      by (auto simp: wf_ir_op_step_def split: option.splits ty.splits if_splits)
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
      by (auto simp: wf_ir_op_step_def split: if_splits)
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
      by (auto simp: wf_ir_op_step_def split: option.splits ty.splits if_splits)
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
      by (auto simp: wf_ir_op_step_def split: option.splits ty.splits scalar_ty.splits if_splits)
    from sx assms(2) have wf_x: "wf_ssa_name x" by (auto simp: dom_def)
    show ?thesis
      unfolding IRInstance print_ir_op_def toks_of_ir_op_def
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
  have ws4: "\<forall>c \<in> set ''    ''. is_ws_char c" by (simp add: is_ws_char_def)
  have ws_nl: "is_ws_char nl_ch" by (simp add: is_ws_char_def)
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
  assumes "wf_ir_syntax p"
  shows "lex_mlir (print_mlir p) = Some (toks_of_ir_prog p)"
proof -
  obtain ops ret_ssa ret_ty where p_eq: "p = IRProg ops ret_ssa ret_ty"
    by (cases p) auto
  from assms p_eq obtain ssa_tys slot_tys where
    wf_ty_ret: "wf_ty ret_ty" and
    wf_ret_ssa: "wf_ssa_name ret_ssa" and
    wf_ops: "wf_ir_ops (Map.empty, Map.empty) ops = Some (ssa_tys, slot_tys)"
    unfolding wf_ir_syntax_def by (auto split: option.splits)
  have ws_sp: "is_ws_char (CHR '' '')"
   and ws_nl: "is_ws_char nl_ch"
   and ws2: "\<forall>c \<in> set ''  ''. is_ws_char c"
   and ws4: "\<forall>c \<in> set ''    ''. is_ws_char c"
    by (auto simp: is_ws_char_def)
  have id_ft: "''function_type'' \<noteq> [] \<and> is_ident_start (hd ''function_type'') \<and>
               (\<forall>c \<in> set ''function_type''. is_ident_char c)"
   and id_sn: "''sym_name'' \<noteq> [] \<and> is_ident_start (hd ''sym_name'') \<and>
               (\<forall>c \<in> set ''sym_name''. is_ident_char c)"
    by (auto simp: is_ident_start_def is_ident_char_def is_alpha_char_def is_digit_char_def)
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
  have empty_ws: "lex_mlir '''' = Some []" by (simp add: lex_mlir_def)
  show ?thesis
    unfolding p_eq print_mlir_def toks_of_ir_prog_def
    using lex_mlir_str lex_mlir_char_tok lex_mlir_ws[OF ws_sp] lex_mlir_ws[OF ws_nl]
      lex_mlir_ws_str[OF ws2] lex_mlir_ws_str[OF ws4]
      lex_mlir_ident[of "''function_type''"] lex_mlir_ident[of "''sym_name''"]
      id_ft id_sn lex_mlir_arrow lex_mlir_print_ty[OF wf_ty_ret]
      lex_mlir_print_ir_ops[OF wf_ops empty_dom empty_dom ni_ops]
      lex_mlir_ssa[OF wf_ret_ssa] empty_ws
    by (simp add: option.map_comp o_def n_id n_ssa)
qed

section \<open>Parser Roundtrip on Token Lists\<close>

lemma expect_toks_append[simp]:
  "expect_toks pat (pat @ rest) = Some rest"
  by (induction pat) simp_all

lemma parse_scalar_ty_toks[simp]:
  "parse_scalar_ty (toks_of_scalar_ty st @ rest) = Some (st, rest)"
  by (cases st) (simp_all add: parse_scalar_ty_def)

lemma parse_scalar_tys_tail_aux_toks:
  assumes "length sts \<le> n"
  shows "parse_scalar_tys_tail_aux n
           (concat (map (\<lambda>st. MTComma # toks_of_scalar_ty st) sts) @ MTRAngle # rest) =
           Some (sts, rest)"
  using assms
proof (induction sts arbitrary: n)
  case Nil
  then show ?case by (cases n) simp_all
next
  case (Cons st sts')
  from Cons.prems obtain m where n_eq: "n = Suc m" and len_m: "length sts' \<le> m"
    by (cases n) auto
  show ?case
    unfolding n_eq
    using Cons.IH[OF len_m]
    by simp
qed

lemma parse_scalar_tys_tail_toks:
  "parse_scalar_tys_tail (concat (map (\<lambda>st. MTComma # toks_of_scalar_ty st) sts) @ MTRAngle # rest) =
     Some (sts, rest)"
proof -
  have len_le: "length sts \<le> length (concat (map (\<lambda>st. MTComma # toks_of_scalar_ty st) sts) @ MTRAngle # rest)"
  proof -
    have "length sts \<le> length (concat (map (\<lambda>st. MTComma # toks_of_scalar_ty st) sts))"
      by (induction sts) auto
    then show ?thesis by simp
  qed
  show ?thesis
    using parse_scalar_tys_tail_aux_toks[OF len_le]
    by (simp add: parse_scalar_tys_tail_def)
qed

lemma parse_ty_toks[simp]:
  "wf_ty t \<Longrightarrow> parse_ty (toks_of_ty t @ rest) = Some (t, rest)"
proof (cases t)
  case (TScalar st)
  then show ?thesis
    by (cases st) (simp_all add: parse_ty_def parse_scalar_ty_def)
next
  case (TVec sts)
  assume "wf_ty t"
  with TVec obtain st sts' where sts_eq: "sts = st # sts'" by (cases sts) auto
  show ?thesis
    using TVec sts_eq parse_scalar_tys_tail_toks[of sts' rest]
    by (simp add: parse_ty_def)
qed

lemma parse_memref_ty_toks[simp]:
  "wf_ty t \<Longrightarrow> parse_memref_ty (toks_of_memref_ty t @ rest) = Some (t, rest)"
  by (simp add: parse_memref_ty_def toks_of_memref_ty_def)

lemma parse_int_tok_toks[simp]:
  "parse_int_tok (toks_of_int i @ rest) = Some (i, rest)"
  by (auto simp: parse_int_tok_def toks_of_int_def)

lemma parse_rat_attr_toks[simp]:
  "parse_rat_attr (toks_of_rat r @ rest) = Some (r, rest)"
proof -
  obtain n d where nd: "quotient_of r = (n, d)" by (cases "quotient_of r") auto
  from quotient_of_denom_pos[OF nd] have d_pos: "d > 0" .
  have frac_eq: "Rat.Fract n d = r"
  proof (cases r)
    case (Fract a b)
    with nd quotient_of_eq[of a b n d] show ?thesis by simp
  qed
  show ?thesis
    using nd d_pos frac_eq
    by (simp add: parse_rat_attr_def toks_of_rat_def)
qed

lemma parse_ssa_list_tail_toks:
  "parse_ssa_list_tail (concat (map (\<lambda>e. [MTComma, MTSSA e]) es) @ MTRParen # rest) =
     Some (es, rest)"
  by (induction es) simp_all

lemma parse_ssa_list_toks:
  assumes "es \<noteq> []"
  shows "parse_ssa_list (tl (concat (map (\<lambda>e. [MTComma, MTSSA e]) es)) @ MTRParen # rest) =
           Some (es, rest)"
  using assms
proof (cases es)
  case Nil
  with assms show ?thesis by simp
next
  case (Cons e es')
  then show ?thesis using parse_ssa_list_tail_toks[of es' rest] by simp
qed

lemma parse_ty_list_tail_aux_toks:
  assumes "\<forall>t \<in> set ts. wf_ty t" "length ts \<le> n"
  shows "parse_ty_list_tail_aux n
           (concat (map (\<lambda>t. MTComma # toks_of_ty t) ts) @ MTRParen # rest) =
           Some (ts, rest)"
  using assms
proof (induction ts arbitrary: n)
  case Nil
  then show ?case by (cases n) simp_all
next
  case (Cons t ts')
  from Cons.prems(2) obtain m where n_eq: "n = Suc m" and len_m: "length ts' \<le> m"
    by (cases n) auto
  from Cons.prems(1) have wf_t: "wf_ty t" and wf_ts': "\<forall>x \<in> set ts'. wf_ty x" by simp_all
  show ?case
    unfolding n_eq
    using wf_t Cons.IH[OF wf_ts' len_m]
    by simp
qed

lemma parse_ty_list_toks:
  assumes "ts \<noteq> []" "\<forall>t \<in> set ts. wf_ty t"
  shows "parse_ty_list (tl (concat (map (\<lambda>t. MTComma # toks_of_ty t) ts)) @ MTRParen # rest) =
           Some (ts, rest)"
proof -
  from assms(1) obtain t ts' where ts_eq: "ts = t # ts'" by (cases ts) auto
  from assms(2) ts_eq have wf_t: "wf_ty t" and wf_ts': "\<forall>x \<in> set ts'. wf_ty x" by simp_all
  have len_le: "length ts' \<le> length (concat (map (\<lambda>t. MTComma # toks_of_ty t) ts') @ MTRParen # rest)"
  proof -
    have "length ts' \<le> length (concat (map (\<lambda>t. MTComma # toks_of_ty t) ts'))"
      by (induction ts') auto
    then show ?thesis by simp
  qed
  show ?thesis
    unfolding ts_eq
    using wf_t parse_ty_list_tail_aux_toks[OF wf_ts' len_le]
    by (simp add: parse_ty_list_def)
qed

lemma parse_binop_print_binop[simp]:
  "parse_binop_name (print_binop_name bop) = Some bop"
  by (cases bop) (simp_all add: parse_binop_name_def)

lemma print_binop_not_other[simp]:
  "print_binop_name bop \<noteq> ''memref.alloca''"
  "print_binop_name bop \<noteq> ''memref.load''"
  "print_binop_name bop \<noteq> ''vdist.const''"
  "print_binop_name bop \<noteq> ''vdist.dist''"
  "print_binop_name bop \<noteq> ''vdist.dot''"
  "print_binop_name bop \<noteq> ''vdist.vec''"
  "print_binop_name bop \<noteq> ''vdist.extract''"
  "print_binop_name bop \<noteq> ''vdist.instance''"
  "print_binop_name bop \<noteq> ''vdist.return''"
  by (cases bop; simp)+

lemma parse_mlir_op_toks:
  assumes "wf_ir_op_step (ssa_tys, slot_tys) op = Some env'"
          "\<forall>x \<in> dom ssa_tys. \<exists>t. ssa_tys x = Some t \<and> wf_ty t"
          "\<forall>x \<in> dom slot_tys. \<exists>t. slot_tys x = Some t \<and> wf_ty t"
  shows "parse_mlir_op (toks_of_ir_op ssa_tys slot_tys op @ rest) = Some (op, rest)"
proof (cases op)
  case (IRAlloca dst t)
  with assms(1) have wf_t: "wf_ty t" by (auto simp: wf_ir_op_step_def split: if_splits)
  show ?thesis
    using IRAlloca wf_t
    by (simp add: parse_mlir_op_def toks_of_ir_op_def parse_alloca_attrs_def)
next
  case (IRStore val slot)
  with assms(1) obtain \<tau> where s1: "ssa_tys val = Some \<tau>" and s2: "slot_tys slot = Some \<tau>"
    by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
  from s1 assms(2) have wf_t: "wf_ty \<tau>" by (auto simp: dom_def)
  from s1 s2 have lk1: "lookup_ty ssa_tys val = \<tau>" and lk2: "lookup_ty slot_tys slot = \<tau>"
    by (simp_all add: lookup_ty_def)
  show ?thesis
    using IRStore wf_t lk1 lk2
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRLoad dst slot t)
  with assms(1) have wf_t: "wf_ty t" by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
  show ?thesis
    using IRLoad wf_t
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRConst dst r)
  show ?thesis
    using IRConst
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRDist dst law)
  show ?thesis
    using IRDist
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IROp dst bop l r res_t)
  with assms(1) obtain l\<tau> r\<tau> where wf_res: "wf_ty res_t"
    and sl: "ssa_tys l = Some l\<tau>" and sr: "ssa_tys r = Some r\<tau>"
    by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
  from sl assms(2) have wf_tl: "wf_ty (lookup_ty ssa_tys l)" by (auto simp: lookup_ty_def dom_def)
  from sr assms(2) have wf_tr: "wf_ty (lookup_ty ssa_tys r)" by (auto simp: lookup_ty_def dom_def)
  show ?thesis
    using IROp wf_res wf_tl wf_tr
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRDot dst l r res_t)
  with assms(1) obtain ls rs where wf_res: "wf_ty res_t"
    and sl: "ssa_tys l = Some (TVec ls)" and sr: "ssa_tys r = Some (TVec rs)"
    by (auto simp: wf_ir_op_step_def split: option.splits ty.splits if_splits)
  from sl assms(2) have wf_tl: "wf_ty (lookup_ty ssa_tys l)" by (auto simp: lookup_ty_def dom_def)
  from sr assms(2) have wf_tr: "wf_ty (lookup_ty ssa_tys r)" by (auto simp: lookup_ty_def dom_def)
  show ?thesis
    using IRDot wf_res wf_tl wf_tr
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRVec dst elems res_t)
  with assms(1) have elems_ne: "elems \<noteq> []" and wf_res: "wf_ty res_t"
    and all_e: "\<forall>e \<in> set elems. \<exists>\<alpha>. ssa_tys e = Some (TScalar \<alpha>)"
    by (auto simp: wf_ir_op_step_def split: if_splits)
  have wf_tys: "\<forall>t \<in> set (map (\<lambda>e. lookup_ty ssa_tys e) elems). wf_ty t"
    using all_e by (auto simp: lookup_ty_def)
  have map_concat:
    "concat (map (\<lambda>e. MTComma # toks_of_ty (lookup_ty ssa_tys e)) elems) =
     concat (map (\<lambda>t. MTComma # toks_of_ty t) (map (\<lambda>e. lookup_ty ssa_tys e) elems))"
    by (simp add: comp_def)
  have tl_concat:
    "tl (concat (map (\<lambda>e. MTComma # toks_of_ty (lookup_ty ssa_tys e)) elems)) =
     tl (concat (map (\<lambda>t. MTComma # toks_of_ty t) (map (\<lambda>e. lookup_ty ssa_tys e) elems)))"
    using map_concat by simp
  have map_ne: "map (\<lambda>e. lookup_ty ssa_tys e) elems \<noteq> []" using elems_ne by simp
  show ?thesis
    using IRVec wf_res parse_ssa_list_toks[OF elems_ne]
      parse_ty_list_toks[OF map_ne wf_tys] tl_concat
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRExtract dst v idx res_t)
  with assms(1) obtain \<alpha>s where wf_res: "wf_ty res_t" and sv: "ssa_tys v = Some (TVec \<alpha>s)"
    by (auto simp: wf_ir_op_step_def split: option.splits ty.splits if_splits)
  from sv assms(2) have wf_tv: "wf_ty (lookup_ty ssa_tys v)" by (auto simp: lookup_ty_def dom_def)
  show ?thesis
    using IRExtract wf_res wf_tv
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRInstance dst x)
  show ?thesis
    using IRInstance
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
qed

lemma toks_of_ir_op_head:
  "(\<exists>s r. toks_of_ir_op ssa_tys slot_tys op = MTString s # r \<and> s \<noteq> ''vdist.return'') \<or>
   (\<exists>d r. toks_of_ir_op ssa_tys slot_tys op = MTSSA d # r)"
  by (cases op) (auto simp: toks_of_ir_op_def)

lemma parse_mlir_ops_toks:
  assumes "wf_ir_ops (ssa_tys, slot_tys) ops = Some env'"
          "\<forall>x \<in> dom ssa_tys. wf_ssa_name x \<and> (\<exists>t. ssa_tys x = Some t \<and> wf_ty t)"
          "\<forall>x \<in> dom slot_tys. wf_ssa_name x \<and> (\<exists>t. slot_tys x = Some t \<and> wf_ty t)"
          "length ops \<le> n"
  shows "parse_mlir_ops_aux n
           (toks_of_ir_ops ssa_tys slot_tys ops @ MTString ''vdist.return'' # rest) =
           Some (ops, MTString ''vdist.return'' # rest)"
  using assms
proof (induction ops arbitrary: n ssa_tys slot_tys)
  case Nil
  then show ?case by (cases n) simp_all
next
  case (Cons op ops')
  from Cons.prems(1) obtain ssa_tys' slot_tys'
    where step: "wf_ir_op_step (ssa_tys, slot_tys) op = Some (ssa_tys', slot_tys')"
      and rest_wf: "wf_ir_ops (ssa_tys', slot_tys') ops' = Some env'"
    by (auto split: option.splits)
  from Cons.prems(4) obtain m where n_eq: "n = Suc m" and len_m: "length ops' \<le> m"
    by (cases n) auto
  have step_eq: "step_ir_tys (ssa_tys, slot_tys) op = (ssa_tys', slot_tys')"
    using wf_ir_op_step_tys[OF step] by simp
  have dom_ok:
    "\<forall>x \<in> dom ssa_tys'. wf_ssa_name x \<and> (\<exists>t. ssa_tys' x = Some t \<and> wf_ty t)"
    "\<forall>x \<in> dom slot_tys'. wf_ssa_name x \<and> (\<exists>t. slot_tys' x = Some t \<and> wf_ty t)"
    using wf_ir_op_step_ssa_wf[OF step Cons.prems(2,3)]
    by blast+
  have dom_ty:
    "\<forall>x \<in> dom ssa_tys. \<exists>t. ssa_tys x = Some t \<and> wf_ty t"
    "\<forall>x \<in> dom slot_tys. \<exists>t. slot_tys x = Some t \<and> wf_ty t"
    using Cons.prems(2,3) by blast+
  have IH: "parse_mlir_ops_aux m
              (toks_of_ir_ops ssa_tys' slot_tys' ops' @ MTString ''vdist.return'' # rest) =
              Some (ops', MTString ''vdist.return'' # rest)"
    by (rule Cons.IH[OF rest_wf dom_ok len_m])
  have pop: "parse_mlir_op
               (toks_of_ir_op ssa_tys slot_tys op @
                toks_of_ir_ops ssa_tys' slot_tys' ops' @ MTString ''vdist.return'' # rest) =
               Some (op, toks_of_ir_ops ssa_tys' slot_tys' ops' @ MTString ''vdist.return'' # rest)"
    by (rule parse_mlir_op_toks[OF step dom_ty])
  show ?case
    using toks_of_ir_op_head[of ssa_tys slot_tys op] pop IH step_eq
    unfolding n_eq
    by auto
qed

lemma toks_of_ir_op_nonempty:
  "length (toks_of_ir_op ssa_tys slot_tys op) \<ge> 1"
  by (cases op) (auto simp: toks_of_ir_op_def)

lemma toks_of_ir_ops_len:
  "length ops \<le> length (toks_of_ir_ops ssa_tys slot_tys ops)"
proof (induction ops arbitrary: ssa_tys slot_tys)
  case Nil
  then show ?case by simp
next
  case (Cons op ops')
  obtain s' sl' where st: "step_ir_tys (ssa_tys, slot_tys) op = (s', sl')"
    by (cases "step_ir_tys (ssa_tys, slot_tys) op") auto
  from Cons.IH[of s' sl'] toks_of_ir_op_nonempty[of ssa_tys slot_tys op] st
  show ?case by simp
qed

lemma parse_mlir_toks_roundtrip:
  assumes "wf_ir_syntax p"
  shows "parse_mlir_toks (toks_of_ir_prog p) = Some p"
proof -
  obtain ops ret_ssa ret_ty where p_eq: "p = IRProg ops ret_ssa ret_ty"
    by (cases p) auto
  from assms p_eq obtain ssa_tys slot_tys where
    wf_ty_ret: "wf_ty ret_ty" and
    wf_ops: "wf_ir_ops (Map.empty, Map.empty) ops = Some (ssa_tys, slot_tys)"
    unfolding wf_ir_syntax_def by (auto split: option.splits)
  have len_le: "length ops \<le> length (toks_of_ir_ops Map.empty Map.empty ops @
                                    [MTString ''vdist.return'', MTLParen, MTSSA ret_ssa, MTRParen,
                                     MTColon, MTLParen] @ toks_of_ty ret_ty @
                                    [MTRParen, MTArrow, MTLParen, MTRParen,
                                     MTRBrace, MTRParen, MTColon, MTLParen, MTRParen, MTArrow, MTLParen, MTRParen,
                                     MTRBrace, MTRParen, MTColon, MTLParen, MTRParen, MTArrow, MTLParen, MTRParen])"
    using toks_of_ir_ops_len[of ops Map.empty Map.empty] by simp
  show ?thesis
    unfolding p_eq parse_mlir_toks_def toks_of_ir_prog_def
    using wf_ty_ret
      parse_mlir_ops_toks[OF wf_ops _ _ len_le]
    by (simp add: parse_func_attrs_def)
qed

theorem parse_print_mlir_roundtrip:
  assumes "wf_ir_syntax p"
  shows "parse_mlir (print_mlir p) = Some p"
  using lex_mlir_print_mlir[OF assms] parse_mlir_toks_roundtrip[OF assms]
  by (simp add: parse_mlir_def)

end
