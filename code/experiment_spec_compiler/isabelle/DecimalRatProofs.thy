theory DecimalRatProofs
  imports SourceSyntax
begin

section \<open>Roadmap\<close>

text \<open>
  Exact base-10 decimal and rational literal soundness/completeness proofs for \<open>SourceSyntax\<close>:
  \<^item> \<open>parse_num_lit\<close> correctness (\<open>parse_num_lit_correct_no_dot\<close>, \<open>parse_num_lit_correct_with_dot\<close>)
    and exact real-valued soundness (\<open>parse_num_lit_sound_real\<close>)
  \<^item> Prime-factor stripping (\<open>strip_factor_correct\<close>) and decimal decomposition (\<open>rat_to_dec_parts_sound\<close>)
  \<^item> Round-trip properties of \<open>print_pos_decimal\<close> and \<open>print_src_decimal\<close>
\<close>

lemma parse_exp_part_head:
  assumes "parse_exp_part s = Some E"
  shows "s = [] \<or> hd s = CHR ''e'' \<or> hd s = CHR ''E''"
  using assms unfolding parse_exp_part_def by (cases s) (auto split: if_split_asm)

lemma scale_pow10_rat_eq:
  "scale_pow10 m k =
     (if k \<ge> 0 then of_nat m * (10 :: rat) ^ nat k
      else of_nat m / (10 :: rat) ^ nat (- k))"
  by (simp add: scale_pow10_def Fract_of_int_quotient of_int_power of_int_numeral)

theorem parse_num_lit_correct_no_dot:
  assumes "I \<noteq> []" "list_all is_digit_char I" "parse_exp_part E_str = Some E"
  shows "parse_num_lit (I @ E_str) =
           Some (if E \<ge> 0 then of_nat (nat_of_digits I) * (10 :: rat) ^ nat E
                 else of_nat (nat_of_digits I) / (10 :: rat) ^ nat (- E))"
proof -
  from parse_exp_part_head[OF assms(3)]
  have e_hd: "E_str = [] \<or> (\<not> is_digit_char (hd E_str) \<and> hd E_str \<noteq> CHR ''.'')"
    by (auto simp: is_digit_char_def)
  from takeWhile_dropWhile_eq[OF assms(2), of E_str] e_hd
  have tw: "takeWhile is_digit_char (I @ E_str) = I"
   and dw: "dropWhile is_digit_char (I @ E_str) = E_str" by auto
  show ?thesis
  proof (cases E_str)
    case Nil
    have tw0: "takeWhile is_digit_char I = I" and dw0: "dropWhile is_digit_char I = []"
      using assms(2) by (simp_all add: takeWhile_eq_all_conv dropWhile_eq_Nil_conv list_all_iff)
    from assms(1,3) Nil show ?thesis
      by (simp add: parse_num_lit_def parse_exp_part_def scale_pow10_rat_eq tw0 dw0)
  next
    case (Cons c cs)
    from tw Cons have twc: "takeWhile is_digit_char (I @ c # cs) = I" by simp
    from dw Cons have dwc: "dropWhile is_digit_char (I @ c # cs) = c # cs" by simp
    with e_hd Cons have "c \<noteq> CHR ''.''" by auto
    with Cons assms(1,3) show ?thesis
      by (simp add: parse_num_lit_def scale_pow10_rat_eq twc dwc)
  qed
qed

theorem parse_num_lit_correct_with_dot:
  assumes "list_all is_digit_char I" "list_all is_digit_char F" "I \<noteq> [] \<or> F \<noteq> []"
    "parse_exp_part E_str = Some E"
  shows "parse_num_lit (I @ [CHR ''.''] @ F @ E_str) =
           Some (let M = nat_of_digits (I @ F); k = E - int (length F)
                 in if k \<ge> 0 then of_nat M * (10 :: rat) ^ nat k
                    else of_nat M / (10 :: rat) ^ nat (- k))"
proof -
  have dot_nd: "\<not> is_digit_char (CHR ''.'')" by (simp add: is_digit_char_def)
  have tw1: "takeWhile is_digit_char (I @ CHR ''.'' # F @ E_str) = I"
   and dw1: "dropWhile is_digit_char (I @ CHR ''.'' # F @ E_str) = CHR ''.'' # F @ E_str"
    using takeWhile_dropWhile_eq[OF assms(1), of "CHR ''.'' # F @ E_str"] dot_nd by simp_all
  from parse_exp_part_head[OF assms(4)]
  have e_nd: "E_str = [] \<or> \<not> is_digit_char (hd E_str)" by (auto simp: is_digit_char_def)
  from takeWhile_dropWhile_eq[OF assms(2) e_nd]
  have tw2: "takeWhile is_digit_char (F @ E_str) = F"
   and dw2: "dropWhile is_digit_char (F @ E_str) = E_str" by auto
  show ?thesis
    using assms(3,4)
    by (simp add: parse_num_lit_def Let_def scale_pow10_rat_eq tw1 dw1 tw2 dw2)
qed

lemma powi_rat_real:
  "of_rat (if k \<ge> 0 then of_nat M * (10 :: rat) ^ nat k
           else of_nat M / (10 :: rat) ^ nat (- k)) =
   real M * (10 :: real) powi k"
proof (cases "k \<ge> 0")
  case True
  then show ?thesis
    by (simp add: of_rat_mult of_rat_power power_int_def)
next
  case False
  then show ?thesis
    by (simp add: of_rat_divide of_rat_power power_int_def power_divide)
qed

theorem parse_num_lit_sound_real:
  assumes "parse_num_lit s = Some r"
  shows "\<exists>I F E. list_all is_digit_char I \<and> list_all is_digit_char F \<and> (I \<noteq> [] \<or> F \<noteq> []) \<and>
                 r = (let M = nat_of_digits (I @ F); k = E - int (length F)
                      in if k \<ge> 0 then of_nat M * (10 :: rat) ^ nat k
                         else of_nat M / (10 :: rat) ^ nat (- k)) \<and>
                 of_rat r = real (nat_of_digits (I @ F)) * (10 :: real) powi (E - int (length F))"
proof -
  let ?I = "takeWhile is_digit_char s"
  let ?r1 = "dropWhile is_digit_char s"
  have d_I: "list_all is_digit_char ?I" by (auto simp: list_all_iff dest: set_takeWhileD)
  show ?thesis
  proof (cases ?r1)
    case Nil
    with assms have ne: "?I \<noteq> []" and r_eq: "r = scale_pow10 (nat_of_digits ?I) 0"
      by (auto simp: parse_num_lit_def Let_def split: if_split_asm)
    have r_rat: "r = (let M = nat_of_digits (?I @ []); k = 0 - int (length ([] :: string))
                      in if k \<ge> 0 then of_nat M * (10 :: rat) ^ nat k
                         else of_nat M / (10 :: rat) ^ nat (- k))"
      using r_eq by (simp add: scale_pow10_rat_eq)
    have d_nil: "list_all is_digit_char []" by simp
    from powi_rat_real[of "0 - int (length ([] :: string))" "nat_of_digits (?I @ [])"] r_rat d_I d_nil ne
    show ?thesis
      apply (rule_tac x="?I" in exI)
      apply (rule_tac x="[]" in exI)
      apply (rule_tac x="0" in exI)
      by auto
  next
    case (Cons c r1')
    show ?thesis
    proof (cases "c = CHR ''.''")
      case True
      let ?F = "takeWhile is_digit_char r1'"
      let ?r2 = "dropWhile is_digit_char r1'"
      have d_F: "list_all is_digit_char ?F" by (auto simp: list_all_iff dest: set_takeWhileD)
      from assms Cons True obtain E where
        ne: "?I \<noteq> [] \<or> ?F \<noteq> []" and pe: "parse_exp_part ?r2 = Some E"
        and r_eq: "r = scale_pow10 (nat_of_digits (?I @ ?F)) (E - int (length ?F))"
        by (auto simp: parse_num_lit_def Let_def split: if_split_asm option.split_asm)
      have r_rat: "r = (let M = nat_of_digits (?I @ ?F); k = E - int (length ?F)
                        in if k \<ge> 0 then of_nat M * (10 :: rat) ^ nat k
                           else of_nat M / (10 :: rat) ^ nat (- k))"
        using r_eq by (simp add: Let_def scale_pow10_rat_eq)
      from powi_rat_real[of "E - int (length ?F)" "nat_of_digits (?I @ ?F)"] r_rat d_I d_F ne
      show ?thesis by (auto simp: Let_def)
    next
      case False
      with assms Cons obtain E where
        ne: "?I \<noteq> []" and pe: "parse_exp_part ?r1 = Some E"
        and r_eq: "r = scale_pow10 (nat_of_digits ?I) E"
        by (auto simp: parse_num_lit_def Let_def split: if_split_asm option.split_asm)
      have r_rat: "r = (let M = nat_of_digits (?I @ []); k = E - int (length ([] :: string))
                        in if k \<ge> 0 then of_nat M * (10 :: rat) ^ nat k
                           else of_nat M / (10 :: rat) ^ nat (- k))"
        using r_eq by (simp add: Let_def scale_pow10_rat_eq)
      have d_nil: "list_all is_digit_char []" by simp
      from powi_rat_real[of "E - int (length ([] :: string))" "nat_of_digits (?I @ [])"] r_rat d_I d_nil ne
      show ?thesis
        apply (rule_tac x="?I" in exI)
        apply (rule_tac x="[]" in exI)
        apply (rule_tac x="E" in exI)
        by (auto simp: Let_def)
    qed
  qed
qed

lemma strip_factor_correct:
  assumes "p > 1" "d > 0"
  shows "case strip_factor p d of (c, d') \<Rightarrow> d = p ^ c * d' \<and> d' > 0 \<and> \<not> p dvd d'"
  using assms
proof (induction p d rule: strip_factor.induct)
  case (1 p d)
  show ?case
  proof (cases "d mod p = 0")
    case True
    with "1.prems" have dvd: "p dvd d" by auto
    from dvd "1.prems" have d_ge: "d \<ge> p" by (auto elim!: dvdE)
    from "1.prems" d_ge have pos': "d div p > 0" by (simp add: div_greater_zero_iff)
    from "1.IH"[OF _ "1.prems"(1) pos'] "1.prems" True
    obtain c d' where ih:
      "strip_factor p (d div p) = (c, d')" "d div p = p ^ c * d'" "d' > 0" "\<not> p dvd d'"
      by auto
    have eq: "d = p ^ Suc c * d'"
      using dvd ih(2) by (metis mult_div_mod_eq mod_0_imp_dvd power_Suc mult.assoc dvd_mult_div_cancel)
    from "1.prems" True ih(1,3,4) eq show ?thesis
      by (subst strip_factor.simps) simp
  next
    case False
    then have "\<not> p dvd d" by auto
    with False "1.prems"(2) show ?thesis
      by (subst strip_factor.simps) simp
  qed
qed

lemma rat_to_dec_parts_sound:
  assumes "rat_to_dec_parts r = Some (is_neg, m, k)"
  shows "is_neg \<longleftrightarrow> r < 0"
    and "r = (if is_neg then - (of_nat m / (10 :: rat) ^ k) else of_nat m / (10 :: rat) ^ k)"
proof -
  obtain n d where q: "quotient_of r = (n, d)" by (cases "quotient_of r")
  from quotient_of_denom_pos[OF q] have d_pos: "d > 0" .
  from quotient_of_div[OF q] have r_eq: "r = of_int n / of_int d" .
  have dn_pos: "nat d > 0" using d_pos by simp
  obtain a d1 where s1_eq: "strip_factor 2 (nat d) = (a, d1)"
    by (cases "strip_factor 2 (nat d)") auto
  from strip_factor_correct[of 2 "nat d", OF _ dn_pos] s1_eq
  have s1: "strip_factor 2 (nat d) = (a, d1)" "nat d = 2 ^ a * d1" "d1 > 0" by auto
  obtain b d2 where s2_eq: "strip_factor 5 d1 = (b, d2)"
    by (cases "strip_factor 5 d1") auto
  from strip_factor_correct[of 5 d1, OF _ s1(3)] s2_eq
  have s2: "strip_factor 5 d1 = (b, d2)" "d1 = 5 ^ b * d2" "d2 > 0" by auto
  from assms q s1(1) s2(1) d_pos
  have d2_1: "d2 = 1" and neg_eq: "is_neg \<longleftrightarrow> n < 0"
   and k_eq: "k = max a b" and m_eq: "m = nat \<bar>n\<bar> * 2 ^ (k - a) * 5 ^ (k - b)"
    by (auto simp: rat_to_dec_parts_def Let_def split: if_split_asm)
  from s1(2) s2(2) d2_1 have dn_eq: "nat d = 2 ^ a * 5 ^ b" by simp
  have d_int: "d = int (2 ^ a * 5 ^ b)" using dn_eq d_pos by arith
  have a_le: "a \<le> k" and b_le: "b \<le> k" using k_eq by auto
  have pow_eq: "(2::nat) ^ a * 5 ^ b * (2 ^ (k - a) * 5 ^ (k - b)) = 10 ^ k"
  proof -
    have h2: "(2::nat) ^ a * 2 ^ (k - a) = 2 ^ k"
      using a_le by (simp flip: power_add)
    have h5: "(5::nat) ^ b * 5 ^ (k - b) = 5 ^ k"
      using b_le by (simp flip: power_add)
    have "(2::nat) ^ a * 5 ^ b * (2 ^ (k - a) * 5 ^ (k - b)) = (2 ^ a * 2 ^ (k - a)) * (5 ^ b * 5 ^ (k - b))"
      by (simp add: ac_simps)
    also have "... = 2 ^ k * 5 ^ k" using h2 h5 by simp
    also have "... = (2 * 5 :: nat) ^ k" by (simp flip: power_mult_distrib)
    finally show ?thesis by simp
  qed
  have pow_rat: "(of_int d :: rat) * (of_nat (2 ^ (k - a) * 5 ^ (k - b))) = (10 :: rat) ^ k"
  proof -
    from pow_eq[THEN arg_cong[where f="of_nat :: nat \<Rightarrow> rat"]]
    have "(of_nat (2 ^ a * 5 ^ b * (2 ^ (k - a) * 5 ^ (k - b))) :: rat) = of_nat (10 ^ k)" .
    then show ?thesis using d_int by (simp add: of_nat_mult of_nat_power)
  qed
  have cof_pos: "(of_nat (2 ^ (k - a) * 5 ^ (k - b)) :: rat) > 0" by simp
  show neg_iff: "is_neg \<longleftrightarrow> r < 0"
    using r_eq d_pos neg_eq by (simp add: divide_less_0_iff)
  have "of_nat m / (10 :: rat) ^ k =
        (of_nat (nat \<bar>n\<bar>) * of_nat (2 ^ (k - a) * 5 ^ (k - b))) /
        (of_int d * of_nat (2 ^ (k - a) * 5 ^ (k - b)))"
    using m_eq pow_rat by (simp add: ac_simps)
  also have "... = of_nat (nat \<bar>n\<bar>) / of_int d"
    using cof_pos by simp
  finally have abs_eq: "of_nat m / (10 :: rat) ^ k = of_int \<bar>n\<bar> / of_int d" by simp
  show "r = (if is_neg then - (of_nat m / (10 :: rat) ^ k) else of_nat m / (10 :: rat) ^ k)"
  proof (cases is_neg)
    case True
    then have "n < 0" using neg_eq by simp
    then have "\<bar>n\<bar> = - n" by simp
    with True r_eq abs_eq show ?thesis by simp
  next
    case False
    then have "n \<ge> 0" using neg_eq by simp
    then have "\<bar>n\<bar> = n" by simp
    with False r_eq abs_eq show ?thesis by simp
  qed
qed

lemma print_pos_decimal_props:
  shows "print_pos_decimal m k \<noteq> []"
    and "k = 0 \<Longrightarrow> print_pos_decimal m k = print_nat m"
    and "k > 0 \<Longrightarrow> \<exists>I F. print_pos_decimal m k = I @ [CHR ''.''] @ F \<and>
                          I \<noteq> [] \<and> length F = k \<and> list_all is_digit_char I \<and> list_all is_digit_char F \<and>
                          nat_of_digits (I @ F) = m"
proof -
  show "k = 0 \<Longrightarrow> print_pos_decimal m k = print_nat m"
    by (simp add: print_pos_decimal_def)
  show ex: "\<exists>I F. print_pos_decimal m k = I @ [CHR ''.''] @ F \<and>
                  I \<noteq> [] \<and> length F = k \<and> list_all is_digit_char I \<and> list_all is_digit_char F \<and>
                  nat_of_digits (I @ F) = m" if "k > 0"
  proof (cases "length (print_nat m) \<le> k")
    case True
    let ?pad = "k + 1 - length (print_nat m)"
    let ?padded = "replicate ?pad (CHR ''0'') @ print_nat m"
    have len_p: "length ?padded = k + 1" using True by simp
    let ?I = "take 1 ?padded"
    let ?F = "drop 1 ?padded"
    have split_eq: "length ?padded - k = 1" using len_p by simp
    have pp: "print_pos_decimal m k = ?I @ [CHR ''.''] @ ?F"
    proof -
      have "print_pos_decimal m k = take (length ?padded - k) ?padded @ [CHR ''.''] @ drop (length ?padded - k) ?padded"
        using that True by (simp add: print_pos_decimal_def Let_def)
      also have "... = ?I @ [CHR ''.''] @ ?F"
        using split_eq by simp
      finally show ?thesis .
    qed
    have i_ne: "?I \<noteq> []" using len_p by (auto simp: take_eq_Nil)
    have len_f: "length ?F = k" using len_p by simp
    have d_p: "list_all is_digit_char ?padded"
      using print_nat_digits[of m] by (auto simp: list_all_iff in_set_replicate)
    have d_i: "list_all is_digit_char ?I" using d_p by (auto simp: list_all_iff dest: in_set_takeD)
    have d_f: "list_all is_digit_char ?F" using d_p by (auto simp: list_all_iff dest: in_set_dropD)
    have pad_eq2: "?I @ ?F = ?padded" by (rule append_take_drop_id)
    have nat_if: "nat_of_digits (?I @ ?F) = m"
      unfolding pad_eq2 by (simp add: nat_of_digits_append)
    show ?thesis using pp i_ne len_f d_i d_f nat_if by blast
  next
    case False
    let ?ds = "print_nat m"
    let ?sp = "length ?ds - k"
    let ?I = "take ?sp ?ds"
    let ?F = "drop ?sp ?ds"
    have pp: "print_pos_decimal m k = ?I @ [CHR ''.''] @ ?F"
      using that False by (simp add: print_pos_decimal_def Let_def)
    have sp_pos: "?sp > 0" using False by simp
    have i_ne: "?I \<noteq> []" using sp_pos by simp
    have len_f: "length ?F = k" using False by simp
    have d_i: "list_all is_digit_char ?I" using print_nat_digits by (auto simp: list_all_iff dest: in_set_takeD)
    have d_f: "list_all is_digit_char ?F" using print_nat_digits by (auto simp: list_all_iff dest: in_set_dropD)
    have nat_if: "nat_of_digits (?I @ ?F) = m" by simp
    show ?thesis using pp i_ne len_f d_i d_f nat_if by blast
  qed
  show "print_pos_decimal m k \<noteq> []"
  proof (cases "k = 0")
    case True
    then show ?thesis using print_nat_nonempty[of m] by (simp add: print_pos_decimal_def)
  next
    case False
    then have "k > 0" by simp
    from ex[OF this] show ?thesis by auto
  qed
qed

lemma parse_num_lit_print_pos_decimal:
  "parse_num_lit (print_pos_decimal m k) = Some (of_nat m / (10 :: rat) ^ k)"
proof (cases "k = 0")
  case True
  have pe: "parse_exp_part [] = Some 0" by (simp add: parse_exp_part_def)
  from parse_num_lit_correct_no_dot[OF print_nat_nonempty print_nat_digits pe] True
  show ?thesis by (simp add: print_pos_decimal_def)
next
  case False
  then have kp: "k > 0" by simp
  from print_pos_decimal_props(3)[OF kp] obtain I F where
    hf: "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "length F = k"
        "list_all is_digit_char I" "list_all is_digit_char F" "nat_of_digits (I @ F) = m" by blast
  have pe: "parse_exp_part [] = Some 0" by (simp add: parse_exp_part_def)
  from hf(2) have i_or_f: "I \<noteq> [] \<or> F \<noteq> []" by simp
  from parse_num_lit_correct_with_dot[OF hf(4,5) i_or_f pe] hf(1,2,3,6) kp
  show ?thesis by simp
qed

lemma quotient_of_uminus:
  assumes "quotient_of r = (n, d)"
  shows "quotient_of (- r) = (- n, d)"
proof -
  from quotient_of_denom_pos[OF assms] have dp: "d > 0" .
  from quotient_of_coprime[OF assms] have cp: "coprime n d" .
  from quotient_of_div[OF assms] have "r = of_int n / of_int d" .
  then have "- r = Fract (- n) d" by (simp add: Fract_of_int_quotient)
  moreover have "coprime (- n) d" using cp by simp
  ultimately show ?thesis using dp by (simp add: quotient_of_Fract)
qed

lemma rat_to_dec_parts_uminus:
  assumes "rat_to_dec_parts r = Some (is_neg, m, k)" "r \<noteq> 0"
  shows "rat_to_dec_parts (- r) = Some (\<not> is_neg, m, k)"
proof -
  obtain n d where q: "quotient_of r = (n, d)" by (cases "quotient_of r")
  from quotient_of_div[OF q] assms(2) have n_nz: "n \<noteq> 0" by auto
  from quotient_of_uminus[OF q] have q': "quotient_of (- r) = (- n, d)" .
  have abs_eq: "\<bar>- n\<bar> = \<bar>n\<bar>" by simp
  have neg_iff: "(- n < 0) \<longleftrightarrow> \<not> (n < 0)" using n_nz by arith
  show ?thesis
    using assms(1) q q' abs_eq neg_iff
    by (auto simp add: rat_to_dec_parts_def Let_def split: prod.split_asm if_split_asm)
qed

lemma print_src_decimal_props:
  assumes "is_decimal_rat r"
  shows "r \<ge> 0 \<Longrightarrow> parse_num_lit (print_src_decimal r) = Some r \<and>
                   print_src_decimal r \<noteq> [] \<and> is_digit_char (hd (print_src_decimal r))"
    and "r < 0 \<Longrightarrow> print_src_decimal r = CHR ''-'' # print_src_decimal (- r) \<and>
                   parse_num_lit (print_src_decimal (- r)) = Some (- r) \<and>
                   print_src_decimal (- r) \<noteq> [] \<and> is_digit_char (hd (print_src_decimal (- r)))"
proof -
  from assms obtain is_neg m k where rdp: "rat_to_dec_parts r = Some (is_neg, m, k)"
    unfolding is_decimal_rat_def by auto
  from rat_to_dec_parts_sound[OF rdp]
  have neg_iff: "is_neg \<longleftrightarrow> r < 0"
   and r_eq: "r = (if is_neg then - (of_nat m / (10 :: rat) ^ k) else of_nat m / (10 :: rat) ^ k)" .
  have pos_dec_hd: "is_digit_char (hd (print_pos_decimal m k))" for m k
  proof (cases "k = 0")
    case True
    with print_nat_digits[of m] print_nat_nonempty[of m]
    show ?thesis by (simp add: print_pos_decimal_def list_all_iff hd_in_set)
  next
    case False
    from print_pos_decimal_props(3)[OF False[THEN neq0_conv[THEN iffD1]], of m]
    obtain I F where "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "list_all is_digit_char I"
      by blast
    then show ?thesis by (simp add: hd_append list_all_iff hd_in_set)
  qed
  show "r \<ge> 0 \<Longrightarrow> parse_num_lit (print_src_decimal r) = Some r \<and>
                   print_src_decimal r \<noteq> [] \<and> is_digit_char (hd (print_src_decimal r))"
  proof -
    assume ge0: "r \<ge> 0"
    with neg_iff have nf: "\<not> is_neg" by auto
    with rdp have pr: "print_src_decimal r = print_pos_decimal m k"
      by (simp add: print_src_decimal_def)
    show ?thesis
      using pr nf r_eq parse_num_lit_print_pos_decimal[of m k]
            print_pos_decimal_props(1)[of m k] pos_dec_hd[of m k]
      by simp
  qed
  show "r < 0 \<Longrightarrow> print_src_decimal r = CHR ''-'' # print_src_decimal (- r) \<and>
                   parse_num_lit (print_src_decimal (- r)) = Some (- r) \<and>
                   print_src_decimal (- r) \<noteq> [] \<and> is_digit_char (hd (print_src_decimal (- r)))"
  proof -
    assume lt0: "r < 0"
    with neg_iff have it: "is_neg" and r_nz: "r \<noteq> 0" by auto
    from rat_to_dec_parts_uminus[OF rdp r_nz] it
    have rdp': "rat_to_dec_parts (- r) = Some (False, m, k)" by simp
    have pr: "print_src_decimal r = CHR ''-'' # print_pos_decimal m k"
     and pr': "print_src_decimal (- r) = print_pos_decimal m k"
      using rdp rdp' it by (simp_all add: print_src_decimal_def)
    show ?thesis
      using pr pr' it r_eq parse_num_lit_print_pos_decimal[of m k]
            print_pos_decimal_props(1)[of m k] pos_dec_hd[of m k]
      by simp
  qed
qed

end
