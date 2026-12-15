theory SourceSyntaxProofs
  imports SourceSyntax
begin

section \<open>Character and Parser Simplification Rules\<close>

lemma ch_ws_defs[simp]:
  "ch_tab = Char True False False True False False False False"
  "ch_nl  = Char False True False True False False False False"
  "ch_cr  = Char True False True True False False False False"
proof -
  have "of_char ch_tab = (of_char (Char True False False True False False False False) :: nat)"
    by (simp add: ch_tab_def)
  then show "ch_tab = Char True False False True False False False False" by (rule of_char_eqI)
  have "of_char ch_nl = (of_char (Char False True False True False False False False) :: nat)"
    by (simp add: ch_nl_def)
  then show "ch_nl = Char False True False True False False False False" by (rule of_char_eqI)
  have "of_char ch_cr = (of_char (Char True False True True False False False False) :: nat)"
    by (simp add: ch_cr_def)
  then show "ch_cr = Char True False True True False False False False" by (rule of_char_eqI)
qed

lemma is_digit_neq:
  assumes "is_digit c"
  shows "c \<noteq> CHR ''-''" "c \<noteq> CHR ''.''" "c \<noteq> CHR ''=''" "c \<noteq> CHR '' ''"
    "c \<noteq> ch_tab" "c \<noteq> ch_nl" "c \<noteq> ch_cr" "c \<noteq> CHR ''/''"
    "c \<noteq> CHR ''e''" "c \<noteq> CHR ''E''" "\<not> is_ascii_ws c"
  using assms by (auto simp: is_digit_def is_ascii_ws_def)

lemma parse_fuel_simps_wrapped[simp]:
  "parse_sum_fuel 0 ts = None"
  "parse_sum_tail_fuel 0 acc ts = None"
  "parse_product_fuel 0 ts = None"
  "parse_prod_tail_fuel 0 acc ts = None"
  "parse_atom_fuel 0 ts = None"
  "parse_vec_tail_fuel 0 ts = None"
  by (simp_all add: parse_sum_fuel_def parse_sum_tail_fuel_def parse_product_fuel_def
                    parse_prod_tail_fuel_def parse_atom_fuel_def parse_vec_tail_fuel_def)

lemma parse_sum_fuel_Suc[simp]:
  "parse_sum_fuel (Suc n) ts =
     (case parse_product_fuel n ts of
        None \<Rightarrow> None
      | Some (e1, ts1) \<Rightarrow> parse_sum_tail_fuel n e1 ts1)"
  by (auto simp: parse_sum_fuel_def parse_product_fuel_def parse_sum_tail_fuel_def
           split: option.split p_res.split)

lemma parse_sum_tail_TPlus[simp]:
  "parse_sum_tail_fuel (Suc n) acc (TPlus # ts') =
     (case parse_product_fuel n ts' of
        None \<Rightarrow> None
      | Some (e2, ts1) \<Rightarrow> parse_sum_tail_fuel n (AEOp Add acc e2) ts1)"
  by (auto simp: parse_sum_tail_fuel_def parse_product_fuel_def
           split: option.split p_res.split)

lemma parse_sum_tail_TMinus[simp]:
  "parse_sum_tail_fuel (Suc n) acc (TMinus # ts') =
     (case parse_product_fuel n ts' of
        None \<Rightarrow> None
      | Some (e2, ts1) \<Rightarrow> parse_sum_tail_fuel n (AEOp Sub acc e2) ts1)"
  by (auto simp: parse_sum_tail_fuel_def parse_product_fuel_def
           split: option.split p_res.split)

lemma parse_sum_tail_other[simp]:
  "ts = [] \<or> (hd ts \<noteq> TPlus \<and> hd ts \<noteq> TMinus) \<Longrightarrow>
   parse_sum_tail_fuel (Suc n) acc ts = Some (acc, ts)"
  by (cases ts; cases "hd ts"; simp add: parse_sum_tail_fuel_def)

lemma parse_product_fuel_Suc[simp]:
  "parse_product_fuel (Suc n) ts =
     (case parse_atom_fuel n ts of
        None \<Rightarrow> None
      | Some (e1, ts1) \<Rightarrow> parse_prod_tail_fuel n e1 ts1)"
  by (auto simp: parse_product_fuel_def parse_atom_fuel_def parse_prod_tail_fuel_def
           split: option.split p_res.split)

lemma parse_prod_tail_TMul[simp]:
  "parse_prod_tail_fuel (Suc n) acc (TMul # ts') =
     (case parse_atom_fuel n ts' of
        None \<Rightarrow> None
      | Some (e2, ts1) \<Rightarrow> parse_prod_tail_fuel n (AEOp Mul acc e2) ts1)"
  by (auto simp: parse_prod_tail_fuel_def parse_atom_fuel_def
           split: option.split p_res.split)

lemma parse_prod_tail_TDiv[simp]:
  "parse_prod_tail_fuel (Suc n) acc (TDiv # ts') =
     (case parse_atom_fuel n ts' of
        None \<Rightarrow> None
      | Some (e2, ts1) \<Rightarrow> parse_prod_tail_fuel n (AEOp Div acc e2) ts1)"
  by (auto simp: parse_prod_tail_fuel_def parse_atom_fuel_def
           split: option.split p_res.split)

lemma parse_prod_tail_other[simp]:
  "ts = [] \<or> (hd ts \<noteq> TMul \<and> hd ts \<noteq> TDiv) \<Longrightarrow>
   parse_prod_tail_fuel (Suc n) acc ts = Some (acc, ts)"
  by (cases ts; cases "hd ts"; simp add: parse_prod_tail_fuel_def)

lemma parse_atom_TNumber[simp]:
  "parse_atom_fuel (Suc n) (TNumber s # ts') =
     map_option (\<lambda>r. (AEReal r, ts')) (parse_num_lit s)"
  by (auto simp: parse_atom_fuel_def split: option.split)

lemma parse_atom_TMinus_TNumber[simp]:
  "parse_atom_fuel (Suc n) (TMinus # TNumber s # ts'') =
     map_option (\<lambda>r. (AEReal (- r), ts'')) (parse_num_lit s)"
  by (auto simp: parse_atom_fuel_def split: option.split)

lemma parse_atom_TRange[simp]:
  "parse_atom_fuel (Suc n) (TRange a b # ts') =
     (if a < b then Some (AEDist (print_int a @ ''..'' @ print_int b), ts') else None)"
  by (simp add: parse_atom_fuel_def)

lemma parse_atom_TKwDist[simp]:
  "parse_atom_fuel (Suc n) (TKwDist # TLParen # ts'') =
     (case parse_sum_fuel n ts'' of
        Some (e, TRParen # ts''') \<Rightarrow> Some (ADistIndep e, ts''')
      | _ \<Rightarrow> None)"
proof (cases "parse_fuel n MSum ts''")
  case None
  then show ?thesis by (simp add: parse_atom_fuel_def parse_sum_fuel_def)
next
  case (Some pr)
  show ?thesis
  proof (cases pr)
    case (PExpr e rest)
    show ?thesis
    proof (cases rest)
      case Nil
      then show ?thesis using Some PExpr by (simp add: parse_atom_fuel_def parse_sum_fuel_def)
    next
      case (Cons t ts3)
      then show ?thesis using Some PExpr by (cases t; simp add: parse_atom_fuel_def parse_sum_fuel_def)
    qed
  next
    case (PExprs es rest)
    then show ?thesis using Some by (simp add: parse_atom_fuel_def parse_sum_fuel_def)
  qed
qed

lemma parse_atom_TLBrack[simp]:
  "parse_atom_fuel (Suc n) (TLBrack # ts') =
     (case parse_sum_fuel n ts' of
        Some (e0, ts1) \<Rightarrow>
          (case parse_vec_tail_fuel n ts1 of
             Some (es, ts2) \<Rightarrow> Some (AEVec (e0 # es), ts2)
           | None \<Rightarrow> None)
      | None \<Rightarrow> None)"
  by (auto simp: parse_atom_fuel_def parse_sum_fuel_def parse_vec_tail_fuel_def
           split: option.split p_res.split)

lemma parse_atom_TIdent[simp]:
  "parse_atom_fuel (Suc n) (TIdent x # ts') = Some (AEVar x, ts')"
  by (simp add: parse_atom_fuel_def)

lemma parse_atom_TLParen[simp]:
  "parse_atom_fuel (Suc n) (TLParen # ts') =
     (case parse_sum_fuel n ts' of
        Some (e, TRParen # ts'') \<Rightarrow> Some (e, ts'')
      | _ \<Rightarrow> None)"
proof (cases "parse_fuel n MSum ts'")
  case None
  then show ?thesis by (simp add: parse_atom_fuel_def parse_sum_fuel_def)
next
  case (Some pr)
  show ?thesis
  proof (cases pr)
    case (PExpr e rest)
    show ?thesis
    proof (cases rest)
      case Nil
      then show ?thesis using Some PExpr by (simp add: parse_atom_fuel_def parse_sum_fuel_def)
    next
      case (Cons t ts2)
      then show ?thesis using Some PExpr by (cases t; simp add: parse_atom_fuel_def parse_sum_fuel_def)
    qed
  next
    case (PExprs es rest)
    then show ?thesis using Some by (simp add: parse_atom_fuel_def parse_sum_fuel_def)
  qed
qed

lemma parse_vec_tail_TComma[simp]:
  "parse_vec_tail_fuel (Suc n) (TComma # ts') =
     (case parse_sum_fuel n ts' of
        Some (e, ts1) \<Rightarrow>
          (case parse_vec_tail_fuel n ts1 of
             Some (es, ts2) \<Rightarrow> Some (e # es, ts2)
           | None \<Rightarrow> None)
      | None \<Rightarrow> None)"
  by (auto simp: parse_vec_tail_fuel_def parse_sum_fuel_def
           split: option.split p_res.split)

lemma parse_vec_tail_TRBrack[simp]:
  "parse_vec_tail_fuel (Suc n) (TRBrack # ts') = Some ([], ts')"
  by (simp add: parse_vec_tail_fuel_def)

section \<open>Digit and Rational Literal Proofs\<close>

lemma digit_to_char_props:
  assumes "d < 10"
  shows "is_digit (digit_to_char d)" and "nat_of_digit (digit_to_char d) = d"
proof -
  have "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7 \<or> d = 8 \<or> d = 9"
    using assms by arith
  then show "is_digit (digit_to_char d)" and "nat_of_digit (digit_to_char d) = d"
    unfolding digit_to_char_def nat_of_digit_def is_digit_def by auto
qed

lemma nat_of_digits_foldl_shift:
  "foldl (\<lambda>acc c. 10 * acc + nat_of_digit c) a ds = a * 10 ^ length ds + nat_of_digits ds"
  unfolding nat_of_digits_def
proof (induction ds arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons c ds)
  have lhs: "foldl (\<lambda>acc c. 10 * acc + nat_of_digit c) a (c # ds) =
             (10 * a + nat_of_digit c) * 10 ^ length ds +
             foldl (\<lambda>acc c. 10 * acc + nat_of_digit c) 0 ds"
    using Cons.IH[of "10 * a + nat_of_digit c"] by simp
  have rhs: "foldl (\<lambda>acc c. 10 * acc + nat_of_digit c) 0 (c # ds) =
             nat_of_digit c * 10 ^ length ds +
             foldl (\<lambda>acc c. 10 * acc + nat_of_digit c) 0 ds"
    using Cons.IH[of "nat_of_digit c"] by simp
  show ?case unfolding lhs rhs by (simp add: algebra_simps)
qed

lemma nat_of_digits_append:
  "nat_of_digits (xs @ ys) = nat_of_digits xs * 10 ^ length ys + nat_of_digits ys"
proof -
  have "nat_of_digits (xs @ ys) = foldl (\<lambda>acc c. 10 * acc + nat_of_digit c) (nat_of_digits xs) ys"
    by (simp add: nat_of_digits_def foldl_append)
  also have "... = nat_of_digits xs * 10 ^ length ys + nat_of_digits ys"
    by (rule nat_of_digits_foldl_shift)
  finally show ?thesis .
qed

lemma nat_of_digits_singleton[simp]:
  "nat_of_digits [c] = nat_of_digit c"
  by (simp add: nat_of_digits_def)

lemma nat_of_digits_replicate_zero[simp]:
  "nat_of_digits (replicate k (CHR ''0'')) = 0"
  by (induction k) (simp_all add: nat_of_digits_def nat_of_digit_def)

lemma nat_to_digits_rev_props:
  "n < fuel \<Longrightarrow>
   nat_to_digits_rev fuel n \<noteq> [] \<and>
   list_all is_digit (nat_to_digits_rev fuel n) \<and>
   nat_of_digits (rev (nat_to_digits_rev fuel n)) = n"
proof (induction fuel arbitrary: n)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "n < 10")
    case True
    from digit_to_char_props[OF True] True show ?thesis by simp
  next
    case False
    with Suc.prems have lt: "n div 10 < fuel" by arith
    have m10: "n mod 10 < 10" by simp
    from Suc.IH[OF lt] digit_to_char_props[OF m10] False show ?thesis
      by (simp add: nat_of_digits_append)
  qed
qed

lemma nat_to_str_nonempty[simp]: "nat_to_str n \<noteq> []"
  using nat_to_digits_rev_props[of n "Suc n"] by (simp add: nat_to_str_def)

lemma nat_to_str_digits[simp]: "list_all is_digit (nat_to_str n)"
  using nat_to_digits_rev_props[of n "Suc n"]
  by (simp add: nat_to_str_def list_all_iff)

lemma nat_of_digits_nat_to_str[simp]: "nat_of_digits (nat_to_str n) = n"
  using nat_to_digits_rev_props[of n "Suc n"] by (simp add: nat_to_str_def)

lemma takeWhile_dropWhile_eq:
  assumes "list_all P xs" "ys = [] \<or> \<not> P (hd ys)"
  shows "takeWhile P (xs @ ys) = xs" and "dropWhile P (xs @ ys) = ys"
  using assms by (induction xs; cases ys; simp)+

lemma parse_exp_part_head:
  assumes "parse_exp_part s = Some E"
  shows "s = [] \<or> hd s = CHR ''e'' \<or> hd s = CHR ''E''"
  using assms unfolding parse_exp_part_def by (cases s) (auto split: if_split_asm)

theorem parse_num_lit_correct_no_dot:
  assumes "I \<noteq> []" "list_all is_digit I" "parse_exp_part E_str = Some E"
  shows "parse_num_lit (I @ E_str) =
           Some (if E \<ge> 0 then of_nat (nat_of_digits I) * (10 :: rat) ^ nat E
                 else of_nat (nat_of_digits I) / (10 :: rat) ^ nat (- E))"
proof -
  from parse_exp_part_head[OF assms(3)]
  have e_hd: "E_str = [] \<or> (\<not> is_digit (hd E_str) \<and> hd E_str \<noteq> CHR ''.'')"
    by (auto simp: is_digit_def)
  from takeWhile_dropWhile_eq[OF assms(2), of E_str] e_hd
  have tw: "takeWhile is_digit (I @ E_str) = I"
   and dw: "dropWhile is_digit (I @ E_str) = E_str" by auto
  show ?thesis
  proof (cases E_str)
    case Nil
    have tw0: "takeWhile is_digit I = I" and dw0: "dropWhile is_digit I = []"
      using assms(2) by (simp_all add: takeWhile_eq_all_conv dropWhile_eq_Nil_conv list_all_iff)
    from assms(1,3) Nil show ?thesis
      by (simp add: parse_num_lit_def parse_exp_part_def Fract_of_int_quotient tw0 dw0)
  next
    case (Cons c cs)
    from tw Cons have twc: "takeWhile is_digit (I @ c # cs) = I" by simp
    from dw Cons have dwc: "dropWhile is_digit (I @ c # cs) = c # cs" by simp
    with e_hd Cons have "c \<noteq> CHR ''.''" by auto
    with Cons assms(1,3) show ?thesis
      by (simp add: parse_num_lit_def Fract_of_int_quotient twc dwc)
  qed
qed

theorem parse_num_lit_correct_with_dot:
  assumes "list_all is_digit I" "list_all is_digit F" "I \<noteq> [] \<or> F \<noteq> []"
    "parse_exp_part E_str = Some E"
  shows "parse_num_lit (I @ [CHR ''.''] @ F @ E_str) =
           Some (let M = nat_of_digits (I @ F); k = E - int (length F)
                 in if k \<ge> 0 then of_nat M * (10 :: rat) ^ nat k
                    else of_nat M / (10 :: rat) ^ nat (- k))"
proof -
  have dot_nd: "\<not> is_digit (CHR ''.'')" by (simp add: is_digit_def)
  have tw1: "takeWhile is_digit (I @ CHR ''.'' # F @ E_str) = I"
   and dw1: "dropWhile is_digit (I @ CHR ''.'' # F @ E_str) = CHR ''.'' # F @ E_str"
    using takeWhile_dropWhile_eq[OF assms(1), of "CHR ''.'' # F @ E_str"] dot_nd by simp_all
  from parse_exp_part_head[OF assms(4)]
  have e_nd: "E_str = [] \<or> \<not> is_digit (hd E_str)" by (auto simp: is_digit_def)
  from takeWhile_dropWhile_eq[OF assms(2) e_nd]
  have tw2: "takeWhile is_digit (F @ E_str) = F"
   and dw2: "dropWhile is_digit (F @ E_str) = E_str" by auto
  show ?thesis
    using assms(3,4)
    by (simp add: parse_num_lit_def Let_def Fract_of_int_quotient of_int_power of_int_numeral tw1 dw1 tw2 dw2)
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
  shows "\<exists>I F E. list_all is_digit I \<and> list_all is_digit F \<and> (I \<noteq> [] \<or> F \<noteq> []) \<and>
                 r = (let M = nat_of_digits (I @ F); k = E - int (length F)
                      in if k \<ge> 0 then of_nat M * (10 :: rat) ^ nat k
                         else of_nat M / (10 :: rat) ^ nat (- k)) \<and>
                 of_rat r = real (nat_of_digits (I @ F)) * (10 :: real) powi (E - int (length F))"
proof -
  let ?I = "takeWhile is_digit s"
  let ?r1 = "dropWhile is_digit s"
  have d_I: "list_all is_digit ?I" by (auto simp: list_all_iff dest: set_takeWhileD)
  show ?thesis
  proof (cases ?r1)
    case Nil
    with assms have ne: "?I \<noteq> []" and r_eq: "r = Rat.Fract (int (nat_of_digits ?I)) 1"
      by (auto simp: parse_num_lit_def Let_def split: if_split_asm)
    have r_rat: "r = (let M = nat_of_digits (?I @ []); k = 0 - int (length ([] :: string))
                      in if k \<ge> 0 then of_nat M * (10 :: rat) ^ nat k
                         else of_nat M / (10 :: rat) ^ nat (- k))"
      using r_eq by (simp add: Fract_of_int_quotient)
    have d_nil: "list_all is_digit []" by simp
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
      let ?F = "takeWhile is_digit r1'"
      let ?r2 = "dropWhile is_digit r1'"
      have d_F: "list_all is_digit ?F" by (auto simp: list_all_iff dest: set_takeWhileD)
      from assms Cons True obtain E where
        ne: "?I \<noteq> [] \<or> ?F \<noteq> []" and pe: "parse_exp_part ?r2 = Some E"
        and r_eq: "r = (let M = nat_of_digits (?I @ ?F); k = E - int (length ?F)
                        in if k \<ge> 0 then Rat.Fract (int M * 10 ^ nat k) 1
                           else Rat.Fract (int M) (10 ^ nat (- k)))"
        by (auto simp: parse_num_lit_def Let_def split: if_split_asm option.split_asm)
      have r_rat: "r = (let M = nat_of_digits (?I @ ?F); k = E - int (length ?F)
                        in if k \<ge> 0 then of_nat M * (10 :: rat) ^ nat k
                           else of_nat M / (10 :: rat) ^ nat (- k))"
        using r_eq by (simp add: Let_def Fract_of_int_quotient of_int_power of_int_numeral)
      from powi_rat_real[of "E - int (length ?F)" "nat_of_digits (?I @ ?F)"] r_rat d_I d_F ne
      show ?thesis
        apply (rule_tac x="?I" in exI)
        apply (rule_tac x="?F" in exI)
        apply (rule_tac x="E" in exI)
        by (auto simp: Let_def)
    next
      case False
      with assms Cons obtain E where
        ne: "?I \<noteq> []" and pe: "parse_exp_part ?r1 = Some E"
        and r_eq: "r = (if E \<ge> 0 then Rat.Fract (int (nat_of_digits ?I) * 10 ^ nat E) 1
                        else Rat.Fract (int (nat_of_digits ?I)) (10 ^ nat (- E)))"
        by (auto simp: parse_num_lit_def Let_def split: if_split_asm option.split_asm)
      have r_rat: "r = (let M = nat_of_digits (?I @ []); k = E - int (length ([] :: string))
                        in if k \<ge> 0 then of_nat M * (10 :: rat) ^ nat k
                           else of_nat M / (10 :: rat) ^ nat (- k))"
        using r_eq by (simp add: Let_def Fract_of_int_quotient of_int_power of_int_numeral)
      have d_nil: "list_all is_digit []" by simp
      from powi_rat_real[of "E - int (length ([] :: string))" "nat_of_digits (?I @ [])"] r_rat d_I d_nil ne
      show ?thesis
        apply (rule_tac x="?I" in exI)
        apply (rule_tac x="[]" in exI)
        apply (rule_tac x="E" in exI)
        by (auto simp: Let_def)
    qed
  qed
qed

lemma strip_div_correct:
  assumes "p > 1" "d > 0"
  shows "case strip_div fuel p d of (c, d') \<Rightarrow> d = p ^ c * d' \<and> d' > 0 \<and> (fuel \<ge> d \<longrightarrow> \<not> p dvd d')"
  using assms
proof (induction fuel arbitrary: d)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "d mod p = 0")
    case True
    with Suc.prems have dvd: "p dvd d" by auto
    from dvd Suc.prems have d_ge: "d \<ge> p" by (auto elim!: dvdE)
    from Suc.prems d_ge have pos': "d div p > 0" by (simp add: div_greater_zero_iff)
    have lt: "d div p < d"
      using Suc.prems d_ge by (metis div_less_dividend One_nat_def)
    from Suc.IH[OF Suc.prems(1) pos'] obtain c d' where
      ih: "strip_div fuel p (d div p) = (c, d')" "d div p = p ^ c * d'" "d' > 0"
      "fuel \<ge> d div p \<longrightarrow> \<not> p dvd d'" by auto
    have "d = p * (d div p)" using dvd by simp
    also have "... = p ^ Suc c * d'" using ih(2) by simp
    finally have eq: "d = p ^ Suc c * d'" .
    have not_dvd: "Suc fuel \<ge> d \<longrightarrow> \<not> p dvd d'"
      using lt ih(4) by auto
    show ?thesis using Suc.prems True ih(1,3) eq not_dvd by simp
  next
    case False
    then have "\<not> p dvd d" by auto
    with False Suc.prems(2) show ?thesis by simp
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
  obtain a d1 where s1_eq: "strip_div (nat d) 2 (nat d) = (a, d1)"
    by (cases "strip_div (nat d) 2 (nat d)") auto
  from strip_div_correct[of 2 "nat d" "nat d", OF _ dn_pos] s1_eq
  have s1: "strip_div (nat d) 2 (nat d) = (a, d1)" "nat d = 2 ^ a * d1" "d1 > 0" by auto
  obtain b d2 where s2_eq: "strip_div d1 5 d1 = (b, d2)"
    by (cases "strip_div d1 5 d1") auto
  from strip_div_correct[of 5 d1 d1, OF _ s1(3)] s2_eq
  have s2: "strip_div d1 5 d1 = (b, d2)" "d1 = 5 ^ b * d2" "d2 > 0" by auto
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
  have d_nz: "(of_int d :: rat) \<noteq> 0" using d_pos by simp
  show neg_iff: "is_neg \<longleftrightarrow> r < 0"
    using r_eq d_pos neg_eq by (simp add: divide_less_0_iff)
  have "of_nat m / (10 :: rat) ^ k = (of_nat (nat \<bar>n\<bar>) * of_nat (2 ^ (k - a) * 5 ^ (k - b))) / (of_int d * of_nat (2 ^ (k - a) * 5 ^ (k - b)))"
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
    and "k = 0 \<Longrightarrow> print_pos_decimal m k = nat_to_str m"
    and "k > 0 \<Longrightarrow> \<exists>I F. print_pos_decimal m k = I @ [CHR ''.''] @ F \<and>
                          I \<noteq> [] \<and> length F = k \<and> list_all is_digit I \<and> list_all is_digit F \<and>
                          nat_of_digits (I @ F) = m"
proof -
  show "k = 0 \<Longrightarrow> print_pos_decimal m k = nat_to_str m"
    by (simp add: print_pos_decimal_def)
  show ex: "\<exists>I F. print_pos_decimal m k = I @ [CHR ''.''] @ F \<and>
                  I \<noteq> [] \<and> length F = k \<and> list_all is_digit I \<and> list_all is_digit F \<and>
                  nat_of_digits (I @ F) = m" if "k > 0"
  proof (cases "length (nat_to_str m) \<le> k")
    case True
    let ?pad = "k + 1 - length (nat_to_str m)"
    let ?padded = "replicate ?pad (CHR ''0'') @ nat_to_str m"
    have len_p: "length ?padded = k + 1" using True by simp
    let ?I = "take 1 ?padded"
    let ?F = "drop 1 ?padded"
    have pad_eq: "k + 1 - length (nat_to_str m) = Suc (k - length (nat_to_str m))"
      using True by arith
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
    have d_z: "is_digit (CHR ''0'')" by (simp add: is_digit_def)
    have d_p: "list_all is_digit ?padded"
      using d_z nat_to_str_digits[of m] by (auto simp: list_all_iff in_set_replicate)
    have d_i: "list_all is_digit ?I" using d_p by (auto simp: list_all_iff dest: in_set_takeD)
    have d_f: "list_all is_digit ?F" using d_p by (auto simp: list_all_iff dest: in_set_dropD)
    have pad_eq2: "?I @ ?F = ?padded" by (rule append_take_drop_id)
    have nat_if: "nat_of_digits (?I @ ?F) = m"
      unfolding pad_eq2 by (simp add: nat_of_digits_append)
    show ?thesis using pp i_ne len_f d_i d_f nat_if by blast
  next
    case False
    let ?ds = "nat_to_str m"
    let ?sp = "length ?ds - k"
    let ?I = "take ?sp ?ds"
    let ?F = "drop ?sp ?ds"
    have pp: "print_pos_decimal m k = ?I @ [CHR ''.''] @ ?F"
      using that False by (simp add: print_pos_decimal_def Let_def)
    have sp_pos: "?sp > 0" using False by simp
    have i_ne: "?I \<noteq> []" using sp_pos by simp
    have len_f: "length ?F = k" using False by simp
    have d_i: "list_all is_digit ?I" using nat_to_str_digits by (auto simp: list_all_iff dest: in_set_takeD)
    have d_f: "list_all is_digit ?F" using nat_to_str_digits by (auto simp: list_all_iff dest: in_set_dropD)
    have nat_if: "nat_of_digits (?I @ ?F) = m" by simp
    show ?thesis using pp i_ne len_f d_i d_f nat_if by blast
  qed
  show "print_pos_decimal m k \<noteq> []"
  proof (cases "k = 0")
    case True
    then show ?thesis using nat_to_str_nonempty[of m] by (simp add: print_pos_decimal_def)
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
  from parse_num_lit_correct_no_dot[OF nat_to_str_nonempty nat_to_str_digits pe] True
  show ?thesis by (simp add: print_pos_decimal_def)
next
  case False
  then have kp: "k > 0" by simp
  from print_pos_decimal_props(3)[OF kp] obtain I F where
    hf: "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "length F = k"
        "list_all is_digit I" "list_all is_digit F" "nat_of_digits (I @ F) = m" by blast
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

lemma print_rat_props:
  assumes "is_decimal_rat r"
  shows "r \<ge> 0 \<Longrightarrow> parse_num_lit (print_rat r) = Some r \<and>
                   print_rat r \<noteq> [] \<and> is_digit (hd (print_rat r))"
    and "r < 0 \<Longrightarrow> print_rat r = CHR ''-'' # print_rat (- r) \<and>
                   parse_num_lit (print_rat (- r)) = Some (- r) \<and>
                   print_rat (- r) \<noteq> [] \<and> is_digit (hd (print_rat (- r)))"
proof -
  from assms obtain is_neg m k where rdp: "rat_to_dec_parts r = Some (is_neg, m, k)"
    unfolding is_decimal_rat_def by auto
  from rat_to_dec_parts_sound[OF rdp]
  have neg_iff: "is_neg \<longleftrightarrow> r < 0"
   and r_eq: "r = (if is_neg then - (of_nat m / (10 :: rat) ^ k) else of_nat m / (10 :: rat) ^ k)" .
  have pos_dec_hd: "is_digit (hd (print_pos_decimal m k))" for m k
  proof (cases "k = 0")
    case True
    with nat_to_str_digits[of m] nat_to_str_nonempty[of m]
    show ?thesis by (simp add: print_pos_decimal_def list_all_iff hd_in_set)
  next
    case False
    from print_pos_decimal_props(3)[OF False[THEN neq0_conv[THEN iffD1]], of m]
    obtain I F where "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "list_all is_digit I"
      by blast
    then show ?thesis by (simp add: hd_append list_all_iff hd_in_set)
  qed
  show "r \<ge> 0 \<Longrightarrow> parse_num_lit (print_rat r) = Some r \<and>
                   print_rat r \<noteq> [] \<and> is_digit (hd (print_rat r))"
  proof -
    assume ge0: "r \<ge> 0"
    with neg_iff have nf: "\<not> is_neg" by auto
    with rdp have pr: "print_rat r = print_pos_decimal m k"
      by (simp add: print_rat_def)
    show ?thesis
      using pr nf r_eq parse_num_lit_print_pos_decimal[of m k]
            print_pos_decimal_props(1)[of m k] pos_dec_hd[of m k]
      by simp
  qed
  show "r < 0 \<Longrightarrow> print_rat r = CHR ''-'' # print_rat (- r) \<and>
                   parse_num_lit (print_rat (- r)) = Some (- r) \<and>
                   print_rat (- r) \<noteq> [] \<and> is_digit (hd (print_rat (- r)))"
  proof -
    assume lt0: "r < 0"
    with neg_iff have it: "is_neg" and r_nz: "r \<noteq> 0" by auto
    from rat_to_dec_parts_uminus[OF rdp r_nz] it
    have rdp': "rat_to_dec_parts (- r) = Some (False, m, k)" by simp
    have pr: "print_rat r = CHR ''-'' # print_pos_decimal m k"
     and pr': "print_rat (- r) = print_pos_decimal m k"
      using rdp rdp' it by (simp_all add: print_rat_def)
    show ?thesis
      using pr pr' it r_eq parse_num_lit_print_pos_decimal[of m k]
            print_pos_decimal_props(1)[of m k] pos_dec_hd[of m k]
      by simp
  qed
qed

section \<open>Lexer Inversion on Printed Terms\<close>

definition ok_after :: "string \<Rightarrow> bool" where
  "ok_after s \<longleftrightarrow>
     (s = [] \<or> hd s \<in> set '';,)] '' \<or> hd s = ch_nl) \<and>
     \<not> (\<exists>r. dropWhile is_ascii_ws s = CHR ''.'' # CHR ''.'' # r)"

lemma ok_after_nil[simp]: "ok_after []"
  by (simp add: ok_after_def)

lemma ok_after_char:
  assumes "c \<in> set '';,)]''"
  shows "ok_after (c # s)"
proof -
  have "\<not> is_ascii_ws c"
    using assms by (auto simp: is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
  then have "dropWhile is_ascii_ws (c # s) = c # s" by simp
  moreover have "c \<noteq> CHR ''.''" using assms by auto
  ultimately show ?thesis using assms by (auto simp: ok_after_def)
qed

lemma ok_after_space_op:
  assumes "c \<in> set ''+-*/''"
  shows "ok_after (CHR '' '' # c # s)"
proof -
  have "is_ascii_ws (CHR '' '')" by (simp add: is_ascii_ws_def)
  moreover have "\<not> is_ascii_ws c"
    using assms by (auto simp: is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
  ultimately have "dropWhile is_ascii_ws (CHR '' '' # c # s) = c # s" by simp
  moreover have "c \<noteq> CHR ''.''" using assms by auto
  ultimately show ?thesis by (auto simp: ok_after_def)
qed

lemma ok_after_space_non_dot:
  assumes "c \<noteq> CHR ''.''" "\<not> is_ascii_ws c"
  shows "ok_after (CHR '' '' # c # s)"
proof -
  have "is_ascii_ws (CHR '' '')" by (simp add: is_ascii_ws_def)
  with assms(2) have "dropWhile is_ascii_ws (CHR '' '' # c # s) = c # s" by simp
  with assms(1) show ?thesis by (auto simp: ok_after_def)
qed

lemma ok_after_nl_non_dot:
  assumes "c \<noteq> CHR ''.''" "\<not> is_ascii_ws c"
  shows "ok_after (ch_nl # c # s)"
proof -
  have "is_ascii_ws ch_nl" by (simp add: is_ascii_ws_def ch_nl_def)
  with assms(2) have "dropWhile is_ascii_ws (ch_nl # c # s) = c # s" by simp
  with assms(1) show ?thesis by (auto simp: ok_after_def)
qed

lemma skip_ws_comments_aux_len:
  "n \<ge> length s \<Longrightarrow> length (skip_ws_comments_aux n s) \<le> length s"
proof (induction n arbitrary: s)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases s)
    case Nil
    then show ?thesis by simp
  next
    case (Cons c1 cs1)
    show ?thesis
    proof (cases cs1)
      case Nil
      then show ?thesis using Cons by simp
    next
      case (Cons c2 cs2)
      show ?thesis
      proof (cases "is_ascii_ws c1")
        case True
        have "length (c2 # cs2) \<le> n" using Suc.prems \<open>s = c1 # cs1\<close> Cons by simp
        from Suc.IH[OF this] True \<open>s = c1 # cs1\<close> Cons show ?thesis by simp
      next
        case False
        show ?thesis
        proof (cases "c1 = CHR ''/'' \<and> c2 = CHR ''/''")
          case True
          have l1: "length (dropWhile (\<lambda>c. c \<noteq> ch_nl) cs2) \<le> length cs2"
            by (rule length_dropWhile_le)
          with Suc.prems \<open>s = c1 # cs1\<close> Cons
          have "length (dropWhile (\<lambda>c. c \<noteq> ch_nl) cs2) \<le> n" by simp
          from Suc.IH[OF this] l1 False True \<open>s = c1 # cs1\<close> Cons
          show ?thesis by simp
        next
          case False2: False
          then show ?thesis using False \<open>s = c1 # cs1\<close> Cons by auto
        qed
      qed
    qed
  qed
qed

lemma skip_ws_comments_aux_enough:
  assumes "n \<ge> length s"
  shows "skip_ws_comments_aux n s = skip_ws_comments s"
  using assms unfolding skip_ws_comments_def
proof (induction "length s" arbitrary: s n rule: nat_less_induct)
  case 1
  show ?case
  proof (cases s)
    case Nil
    then show ?thesis using "1.prems" by (cases n) simp_all
  next
    case (Cons c1 cs1)
    obtain m where nm: "n = Suc m" using "1.prems" Cons by (cases n) auto
    obtain k where lk: "length s = Suc k" using Cons by auto
    show ?thesis
    proof (cases cs1)
      case Nil
      then show ?thesis using Cons nm lk by simp
    next
      case (Cons c2 cs2)
      show ?thesis
      proof (cases "is_ascii_ws c1")
        case True
        have lt: "length (c2 # cs2) < length s" using \<open>s = c1 # cs1\<close> Cons by simp
        have mn: "m \<ge> length (c2 # cs2)" and kn: "k \<ge> length (c2 # cs2)"
          using "1.prems" nm lk \<open>s = c1 # cs1\<close> Cons by simp_all
        have h1: "skip_ws_comments_aux m (c2 # cs2) = skip_ws_comments_aux (length (c2 # cs2)) (c2 # cs2)"
          by (rule "1.hyps"[rule_format, OF lt refl mn])
        have h2: "skip_ws_comments_aux k (c2 # cs2) = skip_ws_comments_aux (length (c2 # cs2)) (c2 # cs2)"
          by (rule "1.hyps"[rule_format, OF lt refl kn])
        have lhs: "skip_ws_comments_aux n s = skip_ws_comments_aux (length (c2 # cs2)) (c2 # cs2)"
          using True nm \<open>s = c1 # cs1\<close> Cons h1 by simp
        have rhs: "skip_ws_comments_aux (length s) s = skip_ws_comments_aux (length (c2 # cs2)) (c2 # cs2)"
          using True \<open>s = c1 # cs1\<close> Cons by simp
        show ?thesis using lhs rhs by simp
      next
        case False
        show ?thesis
        proof (cases "c1 = CHR ''/'' \<and> c2 = CHR ''/''")
          case True
          let ?d = "dropWhile (\<lambda>c. c \<noteq> ch_nl) cs2"
          have l1: "length ?d \<le> length cs2" by (rule length_dropWhile_le)
          have lt: "length ?d < length s" using l1 \<open>s = c1 # cs1\<close> Cons by simp
          have mn: "m \<ge> length ?d" and kn: "k \<ge> length ?d"
            using "1.prems" nm lk l1 \<open>s = c1 # cs1\<close> Cons by simp_all
          have h1: "skip_ws_comments_aux m ?d = skip_ws_comments_aux (length ?d) ?d"
            by (rule "1.hyps"[rule_format, OF lt refl mn])
          have h2: "skip_ws_comments_aux k ?d = skip_ws_comments_aux (length ?d) ?d"
            by (rule "1.hyps"[rule_format, OF lt refl kn])
          have lhs: "skip_ws_comments_aux n s = skip_ws_comments_aux (length ?d) ?d"
            using False True nm \<open>s = c1 # cs1\<close> Cons h1 by simp
          have rhs: "skip_ws_comments_aux (length s) s = skip_ws_comments_aux (length ?d) ?d"
            using False True lk \<open>s = c1 # cs1\<close> Cons h2 by simp
          show ?thesis using lhs rhs by simp
        next
          case False2: False
          then show ?thesis using False False2 nm lk \<open>s = c1 # cs1\<close> Cons by auto
        qed
      qed
    qed
  qed
qed

lemma skip_ws_comments_ws_head:
  assumes "is_ascii_ws c"
  shows "skip_ws_comments (c # cs) = skip_ws_comments cs"
proof -
  have "skip_ws_comments (c # cs) = skip_ws_comments_aux (Suc (length cs)) (c # cs)"
    by (simp add: skip_ws_comments_def)
  also have "... = skip_ws_comments_aux (length cs) cs"
    using assms by (cases cs) simp_all
  also have "... = skip_ws_comments cs"
    by (simp add: skip_ws_comments_def)
  finally show ?thesis .
qed

lemma skip_ws_comments_non_ws_non_slash:
  assumes "\<not> is_ascii_ws c" "c \<noteq> CHR ''/''"
  shows "skip_ws_comments (c # cs) = c # cs"
  using assms by (cases cs) (simp_all add: skip_ws_comments_def)

lemma skip_ws_comments_slash_non_slash:
  assumes "cs = [] \<or> hd cs \<noteq> CHR ''/''"
  shows "skip_ws_comments (CHR ''/'' # cs) = CHR ''/'' # cs"
  using assms by (cases cs) (simp_all add: skip_ws_comments_def is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)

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
    and d1: "dropWhile is_ascii_ws r1 = CHR ''.'' # CHR ''.'' # r3"
    and si2: "lex_signed_int (dropWhile is_ascii_ws r3) = Some (stop, rem)"
    unfolding lex_range_def
    by (auto split: option.split_asm list.split_asm if_split_asm)
  from lex_signed_int_len[OF si] have l1: "length r1 < length s" .
  from length_dropWhile_le[of is_ascii_ws r1] d1 have l2: "length r3 < length r1" by auto
  from lex_signed_int_len[OF si2] length_dropWhile_le[of is_ascii_ws r3]
  have "length rem < length r3" by arith
  with l1 l2 show ?thesis by arith
qed

definition lex_exp_tail :: "string \<Rightarrow> string \<Rightarrow> (string \<times> string) option" where
  "lex_exp_tail mant r2 =
    (case r2 of
       e # r2' \<Rightarrow> if e = CHR ''e'' \<or> e = CHR ''E'' then
                    (case r2' of
                       sg # r2'' \<Rightarrow> if sg = CHR ''+'' \<or> sg = CHR ''-'' then
                                      if takeWhile is_digit r2'' \<noteq> [] then Some (mant @ [e, sg] @ takeWhile is_digit r2'', dropWhile is_digit r2'')
                                      else Some (mant, r2)
                                    else if takeWhile is_digit r2' \<noteq> [] then Some (mant @ [e] @ takeWhile is_digit r2', dropWhile is_digit r2')
                                    else Some (mant, r2)
                     | [] \<Rightarrow> Some (mant, r2))
                  else Some (mant, r2)
     | [] \<Rightarrow> Some (mant, []))"

lemma lex_exp_tail_len:
  "lex_exp_tail mant r2 = Some (num_str, rem) \<Longrightarrow> length rem \<le> length r2"
  unfolding lex_exp_tail_def
  by (auto split: list.split_asm if_split_asm)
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
    proof (cases "is_digit c")
      case True
      let ?i_part = "takeWhile is_digit (c # cs)"
      let ?r1 = "dropWhile is_digit (c # cs)"
      have lr1: "length ?r1 \<le> length cs" using True dw_le[of is_digit cs] by simp
      show ?thesis
      proof (cases ?r1)
        case Nil
        with True have d_cs: "list_all is_digit cs" by (simp add: list_all_iff dropWhile_eq_Nil_conv)
        from d_cs have dw_cs: "dropWhile is_digit cs = []"
          by (auto simp: dropWhile_eq_Nil_conv list_all_iff)
        from H Cons True show ?thesis
          by (simp add: lex_number_str_def Let_def dw_cs)
      next
        case (Cons d r1')
        show ?thesis
        proof (cases "d = CHR ''.''")
          case d_eq: True
          from H Cons True \<open>?r1 = d # r1'\<close> d_eq
          have "lex_exp_tail (c # takeWhile is_digit cs @ CHR ''.'' # takeWhile is_digit r1') (dropWhile is_digit r1') = Some (num_str, rem)"
            unfolding \<open>s = c # cs\<close> lex_number_str_def Let_def lex_exp_tail_def
            by simp
          from lex_exp_tail_len[OF this] dw_le[of is_digit r1'] lr1 \<open>?r1 = d # r1'\<close> Cons
          show ?thesis unfolding \<open>s = c # cs\<close> by auto
        next
          case d_ne: False
          from H Cons True \<open>?r1 = d # r1'\<close> d_ne
          have "lex_exp_tail (c # takeWhile is_digit cs) (d # r1') = Some (num_str, rem)"
            unfolding \<open>s = c # cs\<close> lex_number_str_def Let_def lex_exp_tail_def
            by simp
          from lex_exp_tail_len[OF this] lr1 \<open>?r1 = d # r1'\<close> Cons
          show ?thesis unfolding \<open>s = c # cs\<close> by auto
        qed
      qed
    next
      case False
      with H Cons obtain d ds where
        dd: "c = CHR ''.''" "cs = d # ds" "is_digit d"
        by (auto simp: lex_number_str_def Let_def split: if_split_asm list.split_asm)
      from H Cons False dd
      have "lex_exp_tail (CHR ''.'' # d # takeWhile is_digit ds) (dropWhile is_digit ds) = Some (num_str, rem)"
        unfolding \<open>s = c # cs\<close> lex_number_str_def Let_def lex_exp_tail_def
        by simp
      from lex_exp_tail_len[OF this] dw_le[of is_digit ds] dd Cons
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
  by (cases s) (auto split: list.split_asm if_split_asm)

lemma lex_one_len:
  "lex_one s = Some (tok, rem) \<Longrightarrow> length rem < length s"
  unfolding lex_one_def
  by (auto dest: lex_range_len lex_number_str_len lex_ident_len lex_punct_len
      split: range_lex_res.split_asm option.split_asm)

lemma lex_v3_aux_enough:
  assumes "n \<ge> length s"
  shows "lex_v3_aux n s = lex_v3 s"
  using assms unfolding lex_v3_def
proof (induction "length s" arbitrary: s n rule: nat_less_induct)
  case 1
  show ?case
  proof (cases "skip_ws_comments s")
    case Nil
    then show ?thesis using "1.prems" by (cases n; cases "length s") simp_all
  next
    case (Cons c cs)
    obtain m where nm: "n = Suc m" using "1.prems" Cons
      by (cases n) (auto simp: skip_ws_comments_def)
    obtain k where lk: "length s = Suc k"
      using Cons skip_ws_comments_aux_len[OF order_refl, of s]
      by (cases s) (auto simp: skip_ws_comments_def)
    show ?thesis
    proof (cases "lex_one (c # cs)")
      case None
      then show ?thesis using Cons nm lk by simp
    next
      case (Some p)
      obtain tok rem where pr: "p = (tok, rem)" by (cases p)
      from lex_one_len[OF Some[unfolded pr]]
           skip_ws_comments_aux_len[OF order_refl, of s, folded skip_ws_comments_def] Cons
      have lt: "length rem < length s" by simp
      have mn: "m \<ge> length rem" and kn: "k \<ge> length rem"
        using lt "1.prems" nm lk by arith+
      from "1.hyps"[rule_format, OF lt refl mn] "1.hyps"[rule_format, OF lt refl kn]
           Cons Some pr nm lk
      show ?thesis by simp
    qed
  qed
qed

lemma lex_v3_step:
  assumes "skip_ws_comments s = s'" "s' \<noteq> []" "lex_one s' = Some (tok, rem)"
  shows "lex_v3 s = map_option (Cons tok) (lex_v3 rem)"
proof -
  from assms(1,2) skip_ws_comments_aux_len[OF order_refl, of s, folded skip_ws_comments_def]
  have ls_pos: "length s > 0" by (cases s) auto
  then obtain k where lk: "length s = Suc k" by (cases "length s") auto
  from lex_one_len[OF assms(3)] assms(1)
       skip_ws_comments_aux_len[OF order_refl, of s, folded skip_ws_comments_def]
  have lr: "length rem < length s" by simp
  with lk have kr: "k \<ge> length rem" by simp
  show ?thesis
    using assms lk lex_v3_aux_enough[OF kr]
    by (cases s') (simp_all add: lex_v3_def)
qed

lemma lex_v3_nil[simp]: "lex_v3 [] = Some []"
  by (simp add: lex_v3_def skip_ws_comments_def)

lemma lex_v3_ws_head:
  assumes "is_ascii_ws c"
  shows "lex_v3 (c # cs) = lex_v3 cs"
proof (cases "skip_ws_comments cs")
  case Nil
  with skip_ws_comments_ws_head[OF assms, of cs]
  have "skip_ws_comments (c # cs) = []" by simp
  then show ?thesis using Nil
    by (cases "length cs"; simp add: lex_v3_def)
next
  case (Cons c' cs')
  from skip_ws_comments_ws_head[OF assms, of cs] Cons
  have s1: "skip_ws_comments (c # cs) = c' # cs'" by simp
  show ?thesis
  proof (cases "lex_one (c' # cs')")
    case None
    then show ?thesis using s1 Cons
      by (cases "length cs"; simp add: lex_v3_def)
  next
    case (Some p)
    obtain tok rem where pr: "p = (tok, rem)" by (cases p)
    from lex_v3_step[OF s1 _ Some[unfolded pr]]
         lex_v3_step[OF Cons _ Some[unfolded pr]]
    show ?thesis by simp
  qed
qed

lemma ok_after_no_num_cont:
  assumes "ok_after rest"
  shows "rest = [] \<or> (\<not> is_digit (hd rest) \<and> hd rest \<noteq> CHR ''.'' \<and>
                      hd rest \<noteq> CHR ''e'' \<and> hd rest \<noteq> CHR ''E'' \<and> \<not> is_ident_cont (hd rest))"
proof (cases rest)
  case Nil
  then show ?thesis by simp
next
  case (Cons c cs)
  with assms have c_in: "c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '')'' \<or> c = CHR '']'' \<or> c = CHR '' '' \<or> c = ch_nl"
    by (auto simp: ok_after_def)
  then have "\<not> is_digit c \<and> c \<noteq> CHR ''.'' \<and> c \<noteq> CHR ''e'' \<and> c \<noteq> CHR ''E'' \<and> \<not> is_ident_cont c"
    unfolding is_digit_def is_ident_cont_def is_ident_start_def is_alpha_def
    by auto
  with Cons show ?thesis by simp
qed

lemma lex_signed_int_digits:
  assumes "ds \<noteq> []" "list_all is_digit ds" "rest = [] \<or> \<not> is_digit (hd rest)"
  shows "lex_signed_int (ds @ rest) = Some (int (nat_of_digits ds), rest)"
proof -
  from assms(1,2) obtain c cs where ccs: "ds = c # cs" "is_digit c" by (cases ds) auto
  have nc: "c \<noteq> CHR ''-''" using ccs(2) by (rule is_digit_neq)
  from takeWhile_dropWhile_eq[OF assms(2,3)] ccs nc
  show ?thesis by (simp add: lex_signed_int_def Let_def)
qed

lemma lex_signed_int_neg_digits:
  assumes "ds \<noteq> []" "list_all is_digit ds" "rest = [] \<or> \<not> is_digit (hd rest)"
  shows "lex_signed_int (CHR ''-'' # ds @ rest) = Some (- int (nat_of_digits ds), rest)"
proof -
  from takeWhile_dropWhile_eq[OF assms(2,3)] assms(1)
  show ?thesis by (simp add: lex_signed_int_def Let_def)
qed

lemma lex_signed_int_print_int:
  assumes "rest = [] \<or> \<not> is_digit (hd rest)"
  shows "lex_signed_int (print_int i @ rest) = Some (i, rest)"
proof (cases "i < 0")
  case True
  from lex_signed_int_neg_digits[OF nat_to_str_nonempty nat_to_str_digits assms, of "nat (- i)"] True
  show ?thesis by (simp add: print_int_def)
next
  case False
  from lex_signed_int_digits[OF nat_to_str_nonempty nat_to_str_digits assms, of "nat i"] False
  show ?thesis by (simp add: print_int_def)
qed

lemma lex_range_print_pos_decimal:
  assumes "ok_after rest"
  shows "lex_range (print_pos_decimal m k @ rest) = RangeNoMatch"
    and "lex_range (CHR ''-'' # print_pos_decimal m k @ rest) = RangeNoMatch"
proof -
  show "lex_range (print_pos_decimal m k @ rest) = RangeNoMatch"
  proof (cases "k = 0")
    case True
    from ok_after_no_num_cont[OF assms]
    have nd: "rest = [] \<or> \<not> is_digit (hd rest)" by auto
    from lex_signed_int_digits[OF nat_to_str_nonempty nat_to_str_digits nd, of m]
         True assms[unfolded ok_after_def]
    show ?thesis
      by (auto simp: lex_range_def print_pos_decimal_def Let_def split: list.split)
  next
    case False
    then have kp: "k > 0" by simp
    from print_pos_decimal_props(3)[OF kp, of m] obtain I F where
      hf: "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "length F = k"
          "list_all is_digit I" "list_all is_digit F" by blast
    have nd: "(CHR ''.'' # F @ rest) = [] \<or> \<not> is_digit (hd (CHR ''.'' # F @ rest))"
      by (simp add: is_digit_def)
    from lex_signed_int_digits[OF hf(2,4) nd]
    have si: "lex_signed_int (print_pos_decimal m k @ rest) =
              Some (int (nat_of_digits I), CHR ''.'' # F @ rest)"
      using hf(1) by simp
    from hf(3) kp obtain f0 fs where ff: "F = f0 # fs" by (cases F) auto
    from ff hf(5) have fd: "is_digit f0" by simp
    then have fnd: "f0 \<noteq> CHR ''.''" by (rule is_digit_neq)
    have nws: "\<not> is_ascii_ws (CHR ''.'')"
      by (simp add: is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
    show ?thesis using si ff fnd nws
      by (simp add: lex_range_def Let_def)
  qed
  show "lex_range (CHR ''-'' # print_pos_decimal m k @ rest) = RangeNoMatch"
  proof (cases "k = 0")
    case True
    from ok_after_no_num_cont[OF assms]
    have nd: "rest = [] \<or> \<not> is_digit (hd rest)" by auto
    from lex_signed_int_neg_digits[OF nat_to_str_nonempty nat_to_str_digits nd, of m]
         True assms[unfolded ok_after_def]
    show ?thesis
      by (auto simp: lex_range_def print_pos_decimal_def Let_def split: list.split)
  next
    case False
    then have kp: "k > 0" by simp
    from print_pos_decimal_props(3)[OF kp, of m] obtain I F where
      hf: "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "length F = k"
          "list_all is_digit I" "list_all is_digit F" by blast
    have nd: "(CHR ''.'' # F @ rest) = [] \<or> \<not> is_digit (hd (CHR ''.'' # F @ rest))"
      by (simp add: is_digit_def)
    from lex_signed_int_neg_digits[OF hf(2,4) nd]
    have si: "lex_signed_int (CHR ''-'' # print_pos_decimal m k @ rest) =
              Some (- int (nat_of_digits I), CHR ''.'' # F @ rest)"
      using hf(1) by simp
    from hf(3) kp obtain f0 fs where ff: "F = f0 # fs" by (cases F) auto
    from ff hf(5) have fd: "is_digit f0" by simp
    then have fnd: "f0 \<noteq> CHR ''.''" by (rule is_digit_neq)
    have nws: "\<not> is_ascii_ws (CHR ''.'')"
      by (simp add: is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
    show ?thesis using si ff fnd nws
      by (simp add: lex_range_def Let_def)
  qed
qed

lemma lex_number_str_print_pos_decimal:
  assumes "ok_after rest"
  shows "lex_number_str (print_pos_decimal m k @ rest) = Some (print_pos_decimal m k, rest)"
proof (cases "k = 0")
  case True
  from ok_after_no_num_cont[OF assms]
  have nr: "rest = [] \<or> (\<not> is_digit (hd rest) \<and> hd rest \<noteq> CHR ''.'' \<and> hd rest \<noteq> CHR ''e'' \<and> hd rest \<noteq> CHR ''E'')"
    by auto
  from nat_to_str_nonempty[of m] nat_to_str_digits[of m]
  obtain c cs where ccs: "nat_to_str m = c # cs" "is_digit c" by (cases "nat_to_str m") auto
  from nat_to_str_digits[of m] ccs(1) have d_cs: "list_all is_digit cs" by simp
  from takeWhile_dropWhile_eq[OF nat_to_str_digits[of m], of rest] nr
  have tw: "takeWhile is_digit (nat_to_str m @ rest) = nat_to_str m"
   and dw: "dropWhile is_digit (nat_to_str m @ rest) = rest" by auto
  from d_cs have tw_cs: "takeWhile is_digit cs = cs"
    and dw_cs: "dropWhile is_digit cs = []"
    by (auto simp: takeWhile_eq_all_conv dropWhile_eq_Nil_conv list_all_iff)
  show ?thesis
  proof (cases rest)
    case Nil
    with True ccs show ?thesis
      by (simp add: lex_number_str_def print_pos_decimal_def Let_def tw_cs dw_cs)
  next
    case (Cons r0 rs)
    with True ccs tw dw nr show ?thesis
      by (simp add: lex_number_str_def print_pos_decimal_def Let_def)
  qed
next
  case False
  then have kp: "k > 0" by simp
  from print_pos_decimal_props(3)[OF kp, of m] obtain I F where
    hf: "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "length F = k"
        "list_all is_digit I" "list_all is_digit F" by blast
  from hf(2,4) obtain i0 is' where ii: "I = i0 # is'" "is_digit i0" by (cases I) auto
  have nd_dot: "(CHR ''.'' # F @ rest) = [] \<or> \<not> is_digit (hd (CHR ''.'' # F @ rest))"
    by (simp add: is_digit_def)
  from takeWhile_dropWhile_eq[OF hf(4) nd_dot]
  have tw1: "takeWhile is_digit (I @ [CHR ''.''] @ F @ rest) = I"
   and dw1: "dropWhile is_digit (I @ [CHR ''.''] @ F @ rest) = CHR ''.'' # F @ rest" by auto
  from ok_after_no_num_cont[OF assms]
  have nr: "rest = [] \<or> (\<not> is_digit (hd rest) \<and> hd rest \<noteq> CHR ''e'' \<and> hd rest \<noteq> CHR ''E'')" by auto
  from takeWhile_dropWhile_eq[OF hf(5), of rest] nr
  have tw2: "takeWhile is_digit (F @ rest) = F"
   and dw2: "dropWhile is_digit (F @ rest) = rest" by auto
  from hf(5) have tw2_nil: "takeWhile is_digit F = F" and dw2_nil: "dropWhile is_digit F = []"
    by (auto simp: takeWhile_eq_all_conv dropWhile_eq_Nil_conv list_all_iff)
  show ?thesis
  proof (cases rest)
    case Nil
    with hf(1) ii tw1 dw1 show ?thesis
      by (simp add: lex_number_str_def Let_def tw2_nil dw2_nil)
  next
    case (Cons r0 rs)
    with hf(1) ii tw1 dw1 tw2 dw2 nr show ?thesis
      by (simp add: lex_number_str_def Let_def)
  qed
qed

lemma lex_one_print_pos_decimal:
  assumes "ok_after rest"
  shows "lex_one (print_pos_decimal m k @ rest) = Some (TNumber (print_pos_decimal m k), rest)"
    and "lex_one (CHR ''-'' # print_pos_decimal m k @ rest) = Some (TMinus, print_pos_decimal m k @ rest)"
proof -
  from lex_range_print_pos_decimal(1)[OF assms, of m k]
       lex_number_str_print_pos_decimal[OF assms, of m k]
  show "lex_one (print_pos_decimal m k @ rest) = Some (TNumber (print_pos_decimal m k), rest)"
    by (simp add: lex_one_def)
  have hd_dig: "is_digit (hd (print_pos_decimal m k))"
  proof (cases "k = 0")
    case True
    with nat_to_str_nonempty[of m] nat_to_str_digits[of m]
    show ?thesis by (simp add: print_pos_decimal_def list_all_iff hd_in_set)
  next
    case False
    from print_pos_decimal_props(3)[OF False[THEN neq0_conv[THEN iffD1]], of m]
    obtain I F where "print_pos_decimal m k = I @ [CHR ''.''] @ F" "I \<noteq> []" "list_all is_digit I"
      by blast
    then show ?thesis by (simp add: hd_append list_all_iff hd_in_set)
  qed
  from print_pos_decimal_props(1)[of m k] hd_dig
  obtain d ds where dds: "print_pos_decimal m k = d # ds" "is_digit d"
    by (cases "print_pos_decimal m k") auto
  have d_neq_eq: "d \<noteq> CHR ''=''" using dds(2) by (rule is_digit_neq)
  have ns_m: "lex_number_str (CHR ''-'' # print_pos_decimal m k @ rest) = None"
    by (simp add: lex_number_str_def is_digit_def)
  have id_m: "lex_ident (CHR ''-'' # print_pos_decimal m k @ rest) = None"
    by (simp add: lex_ident_def is_ident_start_def is_alpha_def)
  have pu_m: "lex_punct (CHR ''-'' # print_pos_decimal m k @ rest) = Some (TMinus, print_pos_decimal m k @ rest)"
    using dds(1) d_neq_eq by (simp add: lex_punct_def)
  show "lex_one (CHR ''-'' # print_pos_decimal m k @ rest) = Some (TMinus, print_pos_decimal m k @ rest)"
    using lex_range_print_pos_decimal(2)[OF assms, of m k] ns_m id_m pu_m
    by (simp add: lex_one_def)
qed

lemma lex_one_ident:
  assumes "is_valid_ident x" "ok_after rest"
  shows "lex_one (x @ rest) = Some (TIdent x, rest)"
proof -
  from assms(1) obtain c cs where
    ccs: "x = c # cs" "is_ident_start c" "list_all is_ident_cont cs" "x \<noteq> ''return''" "x \<noteq> ''dist''"
    by (cases x) (auto simp: is_valid_ident_def)
  have c_props: "\<not> is_digit c" "c \<noteq> CHR ''-''" "c \<noteq> CHR ''.''"
    using ccs(2) by (auto simp: is_ident_start_def is_alpha_def is_digit_def)
  have si: "lex_signed_int (x @ rest) = None"
    using ccs(1) c_props by (simp add: lex_signed_int_def takeWhile_eq_Nil_iff)
  have lr: "lex_range (x @ rest) = RangeNoMatch" using si by (simp add: lex_range_def)
  have ln: "lex_number_str (x @ rest) = None"
    using ccs(1) c_props by (simp add: lex_number_str_def)
  from ok_after_no_num_cont[OF assms(2)]
  have nr: "rest = [] \<or> \<not> is_ident_cont (hd rest)" by auto
  from takeWhile_dropWhile_eq[OF ccs(3) nr] ccs
  have li: "lex_ident (x @ rest) = Some (TIdent x, rest)"
    by (simp add: lex_ident_def Let_def)
  show ?thesis using lr ln li by (simp add: lex_one_def)
qed

lemma lex_range_lt:
  assumes "lex_range s = RangeOk (TRange a b) rem"
  shows "a < b"
  using assms unfolding lex_range_def
  by (auto split: option.split_asm list.split_asm if_split_asm)

lemma dropWhile_is_ascii_ws_print_int[simp]:
  "dropWhile is_ascii_ws (print_int i @ rest) = print_int i @ rest"
proof (cases "i < 0")
  case True
  then show ?thesis
    by (simp add: print_int_def is_ascii_ws_def)
next
  case False
  from nat_to_str_nonempty[of "nat i"] nat_to_str_digits[of "nat i"]
  obtain d ds where dds: "nat_to_str (nat i) = d # ds" "is_digit d"
    by (cases "nat_to_str (nat i)") auto
  have "\<not> is_ascii_ws d" using dds(2)
    by (auto simp: is_digit_def is_ascii_ws_def)
  with False dds(1) show ?thesis by (simp add: print_int_def)
qed

lemma dropWhile_is_ascii_ws_print_int_nil[simp]:
  "dropWhile is_ascii_ws (print_int i) = print_int i"
  using dropWhile_is_ascii_ws_print_int[of i "[]"] by simp

lemma lex_one_range:
  assumes "is_valid_range_str k" "ok_after rest"
  shows "\<exists>a b. a < b \<and> k = print_int a @ ''..'' @ print_int b \<and>
               lex_range k = RangeOk (TRange a b) [] \<and>
               lex_one (k @ rest) = Some (TRange a b, rest)"
proof -
  from assms(1) obtain a b where
    ab1: "lex_range k = RangeOk (TRange a b) []" "k = print_int a @ ''..'' @ print_int b"
    unfolding is_valid_range_str_def
    by (auto split: range_lex_res.split_asm v3_tok.split_asm list.split_asm if_split_asm)
  from lex_range_lt[OF ab1(1)] ab1 have ab: "lex_range k = RangeOk (TRange a b) []" "k = print_int a @ ''..'' @ print_int b" "a < b"
    by simp_all
  have nd1: "\<not> is_digit (CHR ''.'')" by (simp add: is_digit_def)
  from lex_signed_int_print_int[of "''..'' @ print_int b @ rest" a] nd1
  have si1: "lex_signed_int (print_int a @ ''..'' @ print_int b @ rest) = Some (a, ''..'' @ print_int b @ rest)"
    by simp
  have nws: "\<not> is_ascii_ws (CHR ''.'')"
    by (simp add: is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
  from ok_after_no_num_cont[OF assms(2)]
  have nr: "rest = [] \<or> (\<not> is_digit (hd rest) \<and> hd rest \<noteq> CHR ''.'' \<and> hd rest \<noteq> CHR ''e'' \<and> hd rest \<noteq> CHR ''E'')"
    by auto
  have nr': "rest = [] \<or> \<not> is_digit (hd rest)" using nr by auto
  from lex_signed_int_print_int[OF nr', of b]
  have si2: "lex_signed_int (print_int b @ rest) = Some (b, rest)" by simp
  have "lex_range (k @ rest) = RangeOk (TRange a b) rest"
    using ab(2,3) si1 si2 nws nr
    by (cases rest; simp add: lex_range_def Let_def)
  then have "lex_one (k @ rest) = Some (TRange a b, rest)"
    by (simp add: lex_one_def)
  with ab show ?thesis by blast
qed

lemma lex_one_char_punct:
  assumes "c \<in> set ''()[],;''"
  shows "lex_one (c # rest) =
           Some ((if c = CHR ''('' then TLParen
                  else if c = CHR '')'' then TRParen
                  else if c = CHR ''['' then TLBrack
                  else if c = CHR '']'' then TRBrack
                  else if c = CHR '','' then TComma
                  else TSemi), rest)"
    and "skip_ws_comments (c # rest) = c # rest"
proof -
  have nc: "\<not> is_digit c" "c \<noteq> CHR ''-''" "c \<noteq> CHR ''.''" "\<not> is_ident_start c"
    "\<not> is_ascii_ws c" "c \<noteq> CHR ''/''"
    using assms
    by (auto simp: is_digit_def is_ident_start_def is_alpha_def is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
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
                  else if c = CHR '','' then TComma
                  else TSemi), rest)"
    using assms lr ln li by (cases rest; auto simp: lex_one_def lex_punct_def)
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
  have nc: "\<not> is_digit c" "c \<noteq> CHR ''.''" "\<not> is_ident_start c" "\<not> is_ascii_ws c"
    using assms
    by (auto simp: is_digit_def is_ident_start_def is_alpha_def is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
  show "skip_ws_comments (c # CHR '' '' # rest) = c # CHR '' '' # rest"
  proof (cases "c = CHR ''/''")
    case True
    then show ?thesis using skip_ws_comments_slash_non_slash[of "CHR '' '' # rest"] by simp
  next
    case False
    with nc(4) show ?thesis by (rule skip_ws_comments_non_ws_non_slash)
  qed
  have nd_sp: "\<not> is_digit (CHR '' '')" by (simp add: is_digit_def)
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
    using assms lr ln li by (auto simp: lex_one_def lex_punct_def)
qed

lemma lex_one_dist_lparen:
  "lex_one (''dist('' @ rest) = Some (TKwDist, CHR ''('' # rest)"
  "skip_ws_comments (''dist('' @ rest) = ''dist('' @ rest"
proof -
  have "\<not> is_ascii_ws (CHR ''d'')" "CHR ''d'' \<noteq> CHR ''/''"
    by (auto simp: is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
  from skip_ws_comments_non_ws_non_slash[OF this]
  show "skip_ws_comments (''dist('' @ rest) = ''dist('' @ rest" by simp
  have "takeWhile is_ident_cont (''ist('' @ rest) = ''ist''"
   and "dropWhile is_ident_cont (''ist('' @ rest) = CHR ''('' # rest"
    by (simp_all add: is_ident_cont_def is_ident_start_def is_alpha_def is_digit_def)
  moreover have "is_ident_start (CHR ''d'')"
    by (simp add: is_ident_start_def is_alpha_def)
  ultimately have li: "lex_ident (''dist('' @ rest) = Some (TKwDist, CHR ''('' # rest)"
    by (simp add: lex_ident_def Let_def)
  have si: "lex_signed_int (''dist('' @ rest) = None"
    by (simp add: lex_signed_int_def takeWhile_eq_Nil_iff is_digit_def)
  have ln: "lex_number_str (''dist('' @ rest) = None"
    by (simp add: lex_number_str_def is_digit_def)
  show "lex_one (''dist('' @ rest) = Some (TKwDist, CHR ''('' # rest)"
    using si ln li by (simp add: lex_one_def lex_range_def)
qed

lemma lex_one_return_space:
  "lex_one (''return '' @ rest) = Some (TKwReturn, CHR '' '' # rest)"
  "skip_ws_comments (''return '' @ rest) = ''return '' @ rest"
proof -
  have "\<not> is_ascii_ws (CHR ''r'')" "CHR ''r'' \<noteq> CHR ''/''"
    by (auto simp: is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
  from skip_ws_comments_non_ws_non_slash[OF this]
  show "skip_ws_comments (''return '' @ rest) = ''return '' @ rest" by simp
  have "takeWhile is_ident_cont (''eturn '' @ rest) = ''eturn''"
   and "dropWhile is_ident_cont (''eturn '' @ rest) = CHR '' '' # rest"
    by (simp_all add: is_ident_cont_def is_ident_start_def is_alpha_def is_digit_def)
  moreover have "is_ident_start (CHR ''r'')"
    by (simp add: is_ident_start_def is_alpha_def)
  ultimately have li: "lex_ident (''return '' @ rest) = Some (TKwReturn, CHR '' '' # rest)"
    by (simp add: lex_ident_def Let_def)
  have si: "lex_signed_int (''return '' @ rest) = None"
    by (simp add: lex_signed_int_def takeWhile_eq_Nil_iff is_digit_def)
  have ln: "lex_number_str (''return '' @ rest) = None"
    by (simp add: lex_number_str_def is_digit_def)
  show "lex_one (''return '' @ rest) = Some (TKwReturn, CHR '' '' # rest)"
    using si ln li by (simp add: lex_one_def lex_range_def)
qed

fun expr_toks :: "nat \<Rightarrow> ast_expr \<Rightarrow> v3_tok list" where
  "expr_toks _ (AEReal r) =
    (if r < 0 then [TMinus, TNumber (print_rat (- r))]
     else [TNumber (print_rat r)])"
| "expr_toks _ (AEVar x) = [TIdent x]"
| "expr_toks _ (AEDist k) =
    (case lex_range k of RangeOk tok [] \<Rightarrow> [tok] | _ \<Rightarrow> [])"
| "expr_toks _ (ADistIndep e) = [TKwDist, TLParen] @ expr_toks 0 e @ [TRParen]"
| "expr_toks p (AEOp bop e1 e2) =
    (let (op_prec, r_prec) = (case bop of Add \<Rightarrow> (0, 1) | Sub \<Rightarrow> (0, 1) | Mul \<Rightarrow> (1, 2) | Div \<Rightarrow> (1, 2));
         op_tok = (case bop of Add \<Rightarrow> TPlus | Sub \<Rightarrow> TMinus | Mul \<Rightarrow> TMul | Div \<Rightarrow> TDiv);
         body = expr_toks op_prec e1 @ [op_tok] @ expr_toks r_prec e2
     in if p > op_prec then [TLParen] @ body @ [TRParen] else body)"
| "expr_toks _ (AEVec es) =
    [TLBrack] @ join_sep [TComma] (map (expr_toks 0) es) @ [TRBrack]"

lemma print_expr_prec_head_safe_conj:
  assumes "wf_ast_expr e"
  shows "print_expr_prec p e \<noteq> [] \<and>
         hd (print_expr_prec p e) \<noteq> CHR ''.'' \<and>
         \<not> is_ascii_ws (hd (print_expr_prec p e)) \<and>
         hd (print_expr_prec p e) \<noteq> CHR ''/''"
  using assms
proof (induction e arbitrary: p)
  case (AEReal r)
  from AEReal have dec: "is_decimal_rat r" by simp
  show ?case
  proof (cases "r < 0")
    case True
    from print_rat_props(2)[OF dec True]
    show ?thesis
      by (simp add: is_ascii_ws_def)
  next
    case False
    then have ge0: "r \<ge> 0" by simp
    from print_rat_props(1)[OF dec ge0]
    show ?thesis
      by (auto simp: is_digit_def is_ascii_ws_def)
  qed
next
  case (AEVar x)
  from AEVar obtain c cs where "x = c # cs" "is_ident_start c"
    by (cases x) (auto simp: is_valid_ident_def)
  then show ?case
    by (auto simp: is_ident_start_def is_alpha_def is_ascii_ws_def)
next
  case (AEDist k)
  from AEDist obtain a b where ab: "k = print_int a @ ''..'' @ print_int b"
    unfolding wf_ast_expr.simps is_valid_range_str_def
    by (auto split: range_lex_res.split_asm v3_tok.split_asm list.split_asm if_split_asm)
  have "print_int a \<noteq> [] \<and> hd (print_int a) \<noteq> CHR ''.'' \<and> \<not> is_ascii_ws (hd (print_int a)) \<and> hd (print_int a) \<noteq> CHR ''/''"
  proof (cases "a < 0")
    case True
    then show ?thesis by (simp add: print_int_def is_ascii_ws_def)
  next
    case False
    from nat_to_str_nonempty[of "nat a"] nat_to_str_digits[of "nat a"]
    obtain c cs where ccs: "nat_to_str (nat a) = c # cs" "is_digit c"
      by (cases "nat_to_str (nat a)") auto
    have "\<not> is_ascii_ws c" "c \<noteq> CHR ''.''" "c \<noteq> CHR ''/''"
      using ccs(2) by (auto simp: is_digit_def is_ascii_ws_def)
    with False ccs(1) show ?thesis by (simp add: print_int_def)
  qed
  with ab show ?case
    by (simp_all add: hd_append)
next
  case (ADistIndep e)
  show ?case
    by (simp_all add: is_ascii_ws_def)
next
  case (AEOp bop e1 e2)
  from AEOp.prems have w1: "wf_ast_expr e1" by simp
  show ?case
  proof (cases bop)
    case Add
    with AEOp.IH(1)[OF w1, of 0] show ?thesis
      by (auto simp: Let_def hd_append is_ascii_ws_def)
  next
    case Sub
    with AEOp.IH(1)[OF w1, of 0] show ?thesis
      by (auto simp: Let_def hd_append is_ascii_ws_def)
  next
    case Mul
    with AEOp.IH(1)[OF w1, of 1] show ?thesis
      by (auto simp: Let_def hd_append is_ascii_ws_def)
  next
    case Div
    with AEOp.IH(1)[OF w1, of 1] show ?thesis
      by (auto simp: Let_def hd_append is_ascii_ws_def)
  qed
next
  case (AEVec es)
  show ?case
    by (simp_all add: is_ascii_ws_def)
qed

lemma print_expr_prec_head_safe:
  assumes "wf_ast_expr e"
  shows "print_expr_prec p e \<noteq> []"
    and "hd (print_expr_prec p e) \<noteq> CHR ''.''"
    and "\<not> is_ascii_ws (hd (print_expr_prec p e))"
    and "hd (print_expr_prec p e) \<noteq> CHR ''/''"
  using print_expr_prec_head_safe_conj[OF assms, of p] by blast+

lemma lex_v3_print_expr_prec:
  assumes "wf_ast_expr e" "ok_after rest"
  shows "lex_v3 (print_expr_prec p e @ rest) =
         map_option (\<lambda>ts. expr_toks p e @ ts) (lex_v3 rest)"
  using assms
proof (induction e arbitrary: p rest)
  case (AEReal r)
  show ?case
  proof (cases "r < 0")
    case True
    from AEReal(1) obtain is_neg m k where rdp: "rat_to_dec_parts r = Some (is_neg, m, k)"
      unfolding wf_ast_expr.simps is_decimal_rat_def by auto
    from rat_to_dec_parts_sound(1)[OF rdp] True have is_neg by simp
    from rdp \<open>is_neg\<close> have pr: "print_rat r = CHR ''-'' # print_pos_decimal m k"
      by (simp add: print_rat_def)
    from print_rat_props(2)[OF _ True] AEReal(1)
    have pr': "print_rat (- r) = print_pos_decimal m k"
      using pr by simp
    have nws1: "\<not> is_ascii_ws (CHR ''-'')" "CHR ''-'' \<noteq> CHR ''/''"
      by (auto simp: is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
    from print_rat_props(2)[OF _ True] AEReal(1) pr'
    have hd_dig: "is_digit (hd (print_pos_decimal m k))" "print_pos_decimal m k \<noteq> []" by auto
    then have nws2: "\<not> is_ascii_ws (hd (print_pos_decimal m k))" "hd (print_pos_decimal m k) \<noteq> CHR ''/''"
      by (auto simp: is_digit_def is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
    have sk1: "skip_ws_comments (CHR ''-'' # print_pos_decimal m k @ rest) = CHR ''-'' # print_pos_decimal m k @ rest"
      using skip_ws_comments_non_ws_non_slash[OF nws1] by simp
    have sk2: "skip_ws_comments (print_pos_decimal m k @ rest) = print_pos_decimal m k @ rest"
      using hd_dig(2) nws2 skip_ws_comments_non_ws_non_slash
      by (cases "print_pos_decimal m k") auto
    have ne1: "CHR ''-'' # print_pos_decimal m k @ rest \<noteq> []" by simp
    have ne2: "print_pos_decimal m k @ rest \<noteq> []" using hd_dig(2) by simp
    from lex_v3_step[OF sk1 ne1 lex_one_print_pos_decimal(2)[OF AEReal(2), of m k]]
         lex_v3_step[OF sk2 ne2 lex_one_print_pos_decimal(1)[OF AEReal(2), of m k]]
         True pr pr'
    show ?thesis by (auto simp: option.map_comp o_def)
  next
    case False
    then have ge0: "r \<ge> 0" by simp
    from AEReal(1) obtain is_neg m k where rdp: "rat_to_dec_parts r = Some (is_neg, m, k)"
      unfolding wf_ast_expr.simps is_decimal_rat_def by auto
    from rat_to_dec_parts_sound(1)[OF rdp] False have "\<not> is_neg" by simp
    with rdp have pr: "print_rat r = print_pos_decimal m k" by (simp add: print_rat_def)
    from print_rat_props(1)[OF _ ge0] AEReal(1) pr
    have hd_dig: "is_digit (hd (print_pos_decimal m k))" "print_pos_decimal m k \<noteq> []" by auto
    then have nws2: "\<not> is_ascii_ws (hd (print_pos_decimal m k))" "hd (print_pos_decimal m k) \<noteq> CHR ''/''"
      by (auto simp: is_digit_def is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
    have sk2: "skip_ws_comments (print_pos_decimal m k @ rest) = print_pos_decimal m k @ rest"
      using hd_dig(2) nws2 skip_ws_comments_non_ws_non_slash
      by (cases "print_pos_decimal m k") auto
    have ne2: "print_pos_decimal m k @ rest \<noteq> []" using hd_dig(2) by simp
    from lex_v3_step[OF sk2 ne2 lex_one_print_pos_decimal(1)[OF AEReal(2), of m k]] False pr
    show ?thesis by simp
  qed
next
  case (AEVar x)
  from AEVar(1) obtain c cs where ccs: "x = c # cs" "is_ident_start c"
    by (cases x) (auto simp: is_valid_ident_def)
  have nws: "\<not> is_ascii_ws c" "c \<noteq> CHR ''/''"
    using ccs(2) by (auto simp: is_ident_start_def is_alpha_def is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
  have sk: "skip_ws_comments (x @ rest) = x @ rest"
    using ccs(1) skip_ws_comments_non_ws_non_slash[OF nws] by simp
  from lex_v3_step[OF sk _ lex_one_ident[OF AEVar(1)[unfolded wf_ast_expr.simps] AEVar(2)]] ccs(1)
  show ?case by simp
next
  case (AEDist k)
  from lex_one_range[OF AEDist(1)[unfolded wf_ast_expr.simps] AEDist(2)]
  obtain a b where ab: "a < b" "k = print_int a @ ''..'' @ print_int b"
    "lex_range k = RangeOk (TRange a b) []" "lex_one (k @ rest) = Some (TRange a b, rest)" by blast
  from print_expr_prec_head_safe[OF AEDist(1), of p] ab(2)
  have kne: "k \<noteq> []" and hnw: "\<not> is_ascii_ws (hd k)" and hns: "hd k \<noteq> CHR ''/''" by simp_all
  then have sk: "skip_ws_comments (k @ rest) = k @ rest"
    using skip_ws_comments_non_ws_non_slash by (cases k) auto
  from lex_v3_step[OF sk _ ab(4)] ab(3) kne
  show ?case by (cases k) simp_all
next
  case (ADistIndep e)
  from ADistIndep.prems(1) have we: "wf_ast_expr e" by simp
  have ok_rp: "ok_after (CHR '')'' # rest)" by (rule ok_after_char) simp
  have st1: "lex_v3 (''dist('' @ print_expr_prec 0 e @ '')'' @ rest) =
             map_option (Cons TKwDist) (lex_v3 (''('' @ print_expr_prec 0 e @ '')'' @ rest))"
    using lex_v3_step[OF lex_one_dist_lparen(2) _ lex_one_dist_lparen(1)] by simp
  have ch_lp: "CHR ''('' \<in> set ''()[],;''" by simp
  have st2: "lex_v3 (''('' @ print_expr_prec 0 e @ '')'' @ rest) =
             map_option (Cons TLParen) (lex_v3 (print_expr_prec 0 e @ '')'' @ rest))"
    using lex_v3_step[OF lex_one_char_punct(2)[OF ch_lp] _ lex_one_char_punct(1)[OF ch_lp]] by simp
  have ch_rp: "CHR '')'' \<in> set ''()[],;''" by simp
  have st4: "lex_v3 ('')'' @ rest) = map_option (Cons TRParen) (lex_v3 rest)"
    using lex_v3_step[OF lex_one_char_punct(2)[OF ch_rp] _ lex_one_char_punct(1)[OF ch_rp]] by simp
  from ADistIndep.IH[OF we ok_rp] st1 st2 st4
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
  have ws_sp: "is_ascii_ws (CHR '' '')" by (simp add: is_ascii_ws_def)
  have body_eq:
    "lex_v3 (print_expr_prec op_prec e1 @ print_binop bop @ print_expr_prec r_prec e2 @ tail) =
     map_option (\<lambda>ts. (expr_toks op_prec e1 @ [op_tok] @ expr_toks r_prec e2) @ ts) (lex_v3 tail)"
    if "ok_after tail" for tail
  proof -
    have ok1: "ok_after (print_binop bop @ print_expr_prec r_prec e2 @ tail)"
      using opc(1,2) ok_after_space_op[OF opc(2)] by simp
    from print_expr_prec_head_safe[OF w2, of r_prec]
    obtain c2 cs2 where e2_hd: "print_expr_prec r_prec e2 = c2 # cs2" "c2 \<noteq> CHR ''.''" "\<not> is_ascii_ws c2"
      by (cases "print_expr_prec r_prec e2") auto
    have ok2: "ok_after (CHR '' '' # print_expr_prec r_prec e2 @ tail)"
      using e2_hd ok_after_space_non_dot by simp
    have c_in: "op_c \<in> set ''+-*/''" using opc(2) .
    have step_op:
      "lex_v3 (print_binop bop @ print_expr_prec r_prec e2 @ tail) =
       map_option (Cons op_tok) (lex_v3 (print_expr_prec r_prec e2 @ tail))"
      using opc(1) opc(3) lex_v3_ws_head[OF ws_sp]
            lex_v3_step[OF lex_one_binop_space(2)[OF c_in] _ lex_one_binop_space(1)[OF c_in]]
      by (cases bop; auto simp: print_binop_def)
    show ?thesis
      using AEOp.IH(1)[OF w1 ok1] step_op AEOp.IH(2)[OF w2 that]
      by (auto simp: option.map_comp o_def)
  qed
  show ?case
  proof (cases "p > op_prec")
    case True
    have ok_rp: "ok_after (CHR '')'' # rest)" by (rule ok_after_char) simp
    have ch_lp: "CHR ''('' \<in> set ''()[],;''" by simp
    have ch_rp: "CHR '')'' \<in> set ''()[],;''" by simp
    have st_lp: "lex_v3 (''('' @ s) = map_option (Cons TLParen) (lex_v3 s)" for s
      using lex_v3_step[OF lex_one_char_punct(2)[OF ch_lp] _ lex_one_char_punct(1)[OF ch_lp]] by simp
    have st_rp: "lex_v3 ('')'' @ rest) = map_option (Cons TRParen) (lex_v3 rest)"
      using lex_v3_step[OF lex_one_char_punct(2)[OF ch_rp] _ lex_one_char_punct(1)[OF ch_rp]] by simp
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
    "list_all (\<lambda>e. \<forall>rest. ok_after rest \<longrightarrow>
       lex_v3 (print_expr_prec 0 e @ rest) = map_option (\<lambda>ts. expr_toks 0 e @ ts) (lex_v3 rest)) es \<Longrightarrow>
     es \<noteq> [] \<Longrightarrow> ok_after rest \<Longrightarrow>
     lex_v3 (join_sep '', '' (map (print_expr_prec 0) es) @ '']'' @ rest) =
     map_option (\<lambda>ts. (join_sep [TComma] (map (expr_toks 0) es) @ [TRBrack]) @ ts) (lex_v3 rest)"
    for es :: "ast_expr list"
  proof (induction es)
    case Nil
    then show ?case by simp
  next
    case (Cons e es')
    show ?case
    proof (cases es')
      case Nil
      have ok_rb0: "ok_after (CHR '']'' # rest)" by (rule ok_after_char) simp
      then have ok_rb: "ok_after ('']'' @ rest)" by simp
      have ch_rb: "CHR '']'' \<in> set ''()[],;''" by simp
      have st_rb: "lex_v3 ('']'' @ rest) = map_option (Cons TRBrack) (lex_v3 rest)"
        using lex_v3_step[OF lex_one_char_punct(2)[OF ch_rb] _ lex_one_char_punct(1)[OF ch_rb]] by simp
      from Cons.prems(1) Nil ok_rb st_rb
      show ?thesis by (auto simp: option.map_comp o_def)
    next
      case (Cons e2 es2)
      have ok_cm0: "ok_after (CHR '','' # CHR '' '' # join_sep '', '' (map (print_expr_prec 0) es') @ '']'' @ rest)"
        by (rule ok_after_char) simp
      then have ok_cm: "ok_after ('', '' @ join_sep '', '' (map (print_expr_prec 0) es') @ '']'' @ rest)" by simp
      have ch_cm: "CHR '','' \<in> set ''()[],;''" by simp
      have st_cm: "lex_v3 ('', '' @ s) = map_option (Cons TComma) (lex_v3 s)" for s
      proof -
        have "lex_v3 (CHR '','' # CHR '' '' # s) = map_option (Cons TComma) (lex_v3 (CHR '' '' # s))"
          using lex_v3_step[OF lex_one_char_punct(2)[OF ch_cm] _ lex_one_char_punct(1)[OF ch_cm]] by simp
        also have "lex_v3 (CHR '' '' # s) = lex_v3 s"
          by (rule lex_v3_ws_head) (simp add: is_ascii_ws_def)
        finally show ?thesis by simp
      qed
      from Cons.IH Cons.prems Cons ok_cm st_cm
      show ?thesis by (auto simp: option.map_comp o_def)
    qed
  qed
  have ch_lb: "CHR ''['' \<in> set ''()[],;''" by simp
  have st_lb: "lex_v3 (''['' @ s) = map_option (Cons TLBrack) (lex_v3 s)" for s
    using lex_v3_step[OF lex_one_char_punct(2)[OF ch_lb] _ lex_one_char_punct(1)[OF ch_lb]] by simp
  from AEVec.prems(1) have es_ne: "es \<noteq> []" and w_es: "list_all wf_ast_expr es" by simp_all
  have ih_all: "list_all (\<lambda>e. \<forall>rest. ok_after rest \<longrightarrow>
       lex_v3 (print_expr_prec 0 e @ rest) = map_option (\<lambda>ts. expr_toks 0 e @ ts) (lex_v3 rest)) es"
    using AEVec.IH w_es by (auto simp: list_all_iff)
  from inner[OF ih_all es_ne AEVec.prems(2)] st_lb
  show ?case by (auto simp: option.map_comp o_def)
qed

section \<open>Parser Inversion and Syntactic Round-Trip Theorem\<close>

fun sum_ops :: "ast_expr \<Rightarrow> nat" where
  "sum_ops (AEOp Add e1 _) = Suc (sum_ops e1)"
| "sum_ops (AEOp Sub e1 _) = Suc (sum_ops e1)"
| "sum_ops _ = 0"

fun prod_ops :: "ast_expr \<Rightarrow> nat" where
  "prod_ops (AEOp Mul e1 _) = Suc (prod_ops e1)"
| "prod_ops (AEOp Div e1 _) = Suc (prod_ops e1)"
| "prod_ops _ = 0"

lemma expr_toks_nonempty:
  assumes "wf_ast_expr e"
  shows "expr_toks p e \<noteq> []"
  using assms
proof (induction e arbitrary: p)
  case (AEDist k)
  then obtain a b where "lex_range k = RangeOk (TRange a b) []"
    unfolding wf_ast_expr.simps is_valid_range_str_def
    by (auto split: range_lex_res.split_asm v3_tok.split_asm list.split_asm if_split_asm)
  then show ?case by simp
next
  case (AEOp bop e1 e2)
  from AEOp.prems have "wf_ast_expr e1" by simp
  from AEOp.IH(1)[OF this] show ?case by (cases bop; auto simp: Let_def)
qed auto

lemma sum_ops_len:
  assumes "wf_ast_expr e"
  shows "2 * sum_ops e + 1 \<le> length (expr_toks 0 e)"
  using assms
proof (induction e)
  case (AEDist k)
  from expr_toks_nonempty[OF AEDist.prems, of 0]
  show ?case by (cases "expr_toks 0 (AEDist k)") auto
next
  case (AEOp bop e1 e2)
  from expr_toks_nonempty[of e2 1] AEOp.prems have "length (expr_toks 1 e2) \<ge> 1"
    by (cases "expr_toks 1 e2") auto
  with AEOp show ?case by (cases bop) auto
qed (auto simp: Suc_le_eq)

lemma prod_ops_len:
  assumes "wf_ast_expr e"
  shows "2 * prod_ops e + 1 \<le> length (expr_toks 1 e)"
  using assms
proof (induction e)
  case (AEDist k)
  from expr_toks_nonempty[OF AEDist.prems, of 1]
  show ?case by (cases "expr_toks 1 (AEDist k)") auto
next
  case (AEOp bop e1 e2)
  from expr_toks_nonempty[of e2 2] AEOp.prems have "length (expr_toks 2 e2) \<ge> 1"
    by (cases "expr_toks 2 e2") auto
  with AEOp show ?case by (cases bop) auto
qed (auto simp: Suc_le_eq)

lemma parse_vec_tail_roundtrip_conj:
  assumes "list_all wf_ast_expr es"
    and ih: "list_all (\<lambda>e. \<forall>n rest. n \<ge> 4 * length (expr_toks 0 e) + 3 \<longrightarrow>
                (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
                parse_sum_fuel n (expr_toks 0 e @ rest) =
                  parse_sum_tail_fuel (n - sum_ops e - 1) e rest) es"
    and fuel: "n \<ge> 4 * length (join_sep [TComma] (map (expr_toks 0) es) @ [TRBrack]) + 4"
  shows "(es = [] \<longrightarrow> parse_vec_tail_fuel n (TRBrack # rest) = Some ([], rest)) \<and>
         (es \<noteq> [] \<longrightarrow>
            parse_vec_tail_fuel n (TComma # join_sep [TComma] (map (expr_toks 0) es) @ [TRBrack] @ rest) =
            Some (es, rest))"
  using assms
proof (induction es arbitrary: n)
  case Nil
  from Nil.prems(3) obtain n' where "n = Suc n'" by (cases n) auto
  then show ?case by simp
next
  case (Cons e es')
  from Cons.prems(1) have we: "wf_ast_expr e" and wes: "list_all wf_ast_expr es'" by simp_all
  from Cons.prems(2) have ihe: "\<forall>n rest. n \<ge> 4 * length (expr_toks 0 e) + 3 \<longrightarrow>
              (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
              parse_sum_fuel n (expr_toks 0 e @ rest) =
                parse_sum_tail_fuel (n - sum_ops e - 1) e rest"
    and ihes: "list_all (\<lambda>e. \<forall>n rest. n \<ge> 4 * length (expr_toks 0 e) + 3 \<longrightarrow>
              (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
              parse_sum_fuel n (expr_toks 0 e @ rest) =
                parse_sum_tail_fuel (n - sum_ops e - 1) e rest) es'" by simp_all
  from expr_toks_nonempty[OF we, of 0] have le_pos: "length (expr_toks 0 e) \<ge> 1"
    by (cases "expr_toks 0 e") auto
  from Cons.prems(3) obtain n' where nn: "n = Suc n'" by (cases n) auto
  let ?tail = "if es' = [] then [TRBrack] @ rest else TComma # join_sep [TComma] (map (expr_toks 0) es') @ [TRBrack] @ rest"
  have hd_tail: "hd ?tail = TRBrack \<or> hd ?tail = TComma" "?tail \<noteq> []" by auto
  have n'_e: "n' \<ge> 4 * length (expr_toks 0 e) + 3"
    using Cons.prems(3) nn by (cases es') auto
  from sum_ops_len[OF we] n'_e
  have rem_pos: "n' - sum_ops e - 1 \<ge> 1" by arith
  then obtain m where mm: "n' - sum_ops e - 1 = Suc m" by (cases "n' - sum_ops e - 1") auto
  from ihe[rule_format, OF n'_e] hd_tail mm
  have ps_e: "parse_sum_fuel n' (expr_toks 0 e @ ?tail) = Some (e, ?tail)" by auto
  have n'_es': "n' \<ge> 4 * length (join_sep [TComma] (map (expr_toks 0) es') @ [TRBrack]) + 4"
    using Cons.prems(3) nn le_pos by (cases es') auto
  from Cons.IH[OF wes ihes n'_es']
  have vt_es': "parse_vec_tail_fuel n' ?tail = Some (es', rest)"
    by (cases "es' = []") simp_all
  show ?case using nn ps_e vt_es' by (cases es') simp_all
qed

lemma parse_vec_tail_roundtrip:
  assumes "list_all wf_ast_expr es"
    and "list_all (\<lambda>e. \<forall>n rest. n \<ge> 4 * length (expr_toks 0 e) + 3 \<longrightarrow>
                (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
                parse_sum_fuel n (expr_toks 0 e @ rest) =
                  parse_sum_tail_fuel (n - sum_ops e - 1) e rest) es"
    and "n \<ge> 4 * length (join_sep [TComma] (map (expr_toks 0) es) @ [TRBrack]) + 4"
  shows "es = [] \<Longrightarrow> parse_vec_tail_fuel n (TRBrack # rest) = Some ([], rest)"
    and "es \<noteq> [] \<Longrightarrow>
           parse_vec_tail_fuel n (TComma # join_sep [TComma] (map (expr_toks 0) es) @ [TRBrack] @ rest) =
           Some (es, rest)"
  using parse_vec_tail_roundtrip_conj[OF assms] by auto

lemma parse_expr_toks_roundtrip_conj:
  assumes "wf_ast_expr e"
  shows
    "(\<forall>n rest. n \<ge> 4 * length (expr_toks 2 e) + 1 \<longrightarrow>
        parse_atom_fuel n (expr_toks 2 e @ rest) = Some (e, rest)) \<and>
     (\<forall>n rest. n \<ge> 4 * length (expr_toks 1 e) + 2 \<longrightarrow>
        parse_product_fuel n (expr_toks 1 e @ rest) =
          parse_prod_tail_fuel (n - prod_ops e - 1) e rest) \<and>
     (\<forall>n rest. n \<ge> 4 * length (expr_toks 0 e) + 3 \<longrightarrow>
        (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
        parse_sum_fuel n (expr_toks 0 e @ rest) =
          parse_sum_tail_fuel (n - sum_ops e - 1) e rest)"
  using assms
proof (induction e)
  case (AEReal r)
  from AEReal have dec: "is_decimal_rat r" by simp
  have c1: "\<forall>n rest. n \<ge> 4 * length (expr_toks 2 (AEReal r)) + 1 \<longrightarrow>
              parse_atom_fuel n (expr_toks 2 (AEReal r) @ rest) = Some (AEReal r, rest)"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 2 (AEReal r)) + 1"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    show "parse_atom_fuel n (expr_toks 2 (AEReal r) @ rest) = Some (AEReal r, rest)"
    proof (cases "r < 0")
      case True
      from print_rat_props(2)[OF dec True]
      have "parse_num_lit (print_rat (- r)) = Some (- r)" by simp
      with True nn show ?thesis by simp
    next
      case False
      then have ge0: "r \<ge> 0" by simp
      from print_rat_props(1)[OF dec ge0]
      have "parse_num_lit (print_rat r) = Some r" by simp
      with False nn show ?thesis by simp
    qed
  qed
  have c2: "\<forall>n rest. n \<ge> 4 * length (expr_toks 1 (AEReal r)) + 2 \<longrightarrow>
              parse_product_fuel n (expr_toks 1 (AEReal r) @ rest) =
                parse_prod_tail_fuel (n - prod_ops (AEReal r) - 1) (AEReal r) rest"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 1 (AEReal r)) + 2"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    have "n' \<ge> 4 * length (expr_toks 2 (AEReal r)) + 1" using fn nn by simp
    from c1[rule_format, OF this, of rest] nn
    show "parse_product_fuel n (expr_toks 1 (AEReal r) @ rest) =
            parse_prod_tail_fuel (n - prod_ops (AEReal r) - 1) (AEReal r) rest"
      by simp
  qed
  have c3: "\<forall>n rest. n \<ge> 4 * length (expr_toks 0 (AEReal r)) + 3 \<longrightarrow>
              (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
              parse_sum_fuel n (expr_toks 0 (AEReal r) @ rest) =
                parse_sum_tail_fuel (n - sum_ops (AEReal r) - 1) (AEReal r) rest"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 0 (AEReal r)) + 3"
      and hr: "rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    have fn': "n' \<ge> 4 * length (expr_toks 1 (AEReal r)) + 2" using fn nn by simp
    have m1: "n' - prod_ops (AEReal r) - 1 \<ge> 1" using fn' by simp
    then obtain m where mm: "n' - prod_ops (AEReal r) - 1 = Suc m" by (cases "n' - prod_ops (AEReal r) - 1") auto
    from c2[rule_format, OF fn', of rest] mm hr nn
    show "parse_sum_fuel n (expr_toks 0 (AEReal r) @ rest) =
            parse_sum_tail_fuel (n - sum_ops (AEReal r) - 1) (AEReal r) rest"
      by (cases rest) simp_all
  qed
  from c1 c2 c3 show ?case by blast
next
  case (AEVar x)
  have c1: "\<forall>n rest. n \<ge> 4 * length (expr_toks 2 (AEVar x)) + 1 \<longrightarrow>
              parse_atom_fuel n (expr_toks 2 (AEVar x) @ rest) = Some (AEVar x, rest)"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume "n \<ge> 4 * length (expr_toks 2 (AEVar x)) + 1"
    then obtain n' where "n = Suc n'" by (cases n) auto
    then show "parse_atom_fuel n (expr_toks 2 (AEVar x) @ rest) = Some (AEVar x, rest)" by simp
  qed
  have c2: "\<forall>n rest. n \<ge> 4 * length (expr_toks 1 (AEVar x)) + 2 \<longrightarrow>
              parse_product_fuel n (expr_toks 1 (AEVar x) @ rest) =
                parse_prod_tail_fuel (n - prod_ops (AEVar x) - 1) (AEVar x) rest"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 1 (AEVar x)) + 2"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    have "n' \<ge> 4 * length (expr_toks 2 (AEVar x)) + 1" using fn nn by simp
    from c1[rule_format, OF this, of rest] nn
    show "parse_product_fuel n (expr_toks 1 (AEVar x) @ rest) =
            parse_prod_tail_fuel (n - prod_ops (AEVar x) - 1) (AEVar x) rest"
      by simp
  qed
  have c3: "\<forall>n rest. n \<ge> 4 * length (expr_toks 0 (AEVar x)) + 3 \<longrightarrow>
              (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
              parse_sum_fuel n (expr_toks 0 (AEVar x) @ rest) =
                parse_sum_tail_fuel (n - sum_ops (AEVar x) - 1) (AEVar x) rest"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 0 (AEVar x)) + 3"
      and hr: "rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    have fn': "n' \<ge> 4 * length (expr_toks 1 (AEVar x)) + 2" using fn nn by simp
    have "n' - prod_ops (AEVar x) - 1 \<ge> 1" using fn' by simp
    then obtain m where mm: "n' - prod_ops (AEVar x) - 1 = Suc m" by (cases "n' - prod_ops (AEVar x) - 1") auto
    from c2[rule_format, OF fn', of rest] mm hr nn
    show "parse_sum_fuel n (expr_toks 0 (AEVar x) @ rest) =
            parse_sum_tail_fuel (n - sum_ops (AEVar x) - 1) (AEVar x) rest"
      by (cases rest) simp_all
  qed
  from c1 c2 c3 show ?case by blast
next
  case (AEDist k)
  from AEDist[unfolded wf_ast_expr.simps is_valid_range_str_def]
  obtain a b where ab1: "lex_range k = RangeOk (TRange a b) []" "k = print_int a @ ''..'' @ print_int b"
    by (auto split: range_lex_res.split_asm v3_tok.split_asm list.split_asm if_split_asm)
  from lex_range_lt[OF ab1(1)] ab1
  have ab: "lex_range k = RangeOk (TRange a b) []" "k = print_int a @ ''..'' @ print_int b" "a < b"
    by simp_all
  have c1: "\<forall>n rest. n \<ge> 4 * length (expr_toks 2 (AEDist k)) + 1 \<longrightarrow>
              parse_atom_fuel n (expr_toks 2 (AEDist k) @ rest) = Some (AEDist k, rest)"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 2 (AEDist k)) + 1"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    show "parse_atom_fuel n (expr_toks 2 (AEDist k) @ rest) = Some (AEDist k, rest)"
      using ab nn by simp
  qed
  have c2: "\<forall>n rest. n \<ge> 4 * length (expr_toks 1 (AEDist k)) + 2 \<longrightarrow>
              parse_product_fuel n (expr_toks 1 (AEDist k) @ rest) =
                parse_prod_tail_fuel (n - prod_ops (AEDist k) - 1) (AEDist k) rest"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 1 (AEDist k)) + 2"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    have "n' \<ge> 4 * length (expr_toks 2 (AEDist k)) + 1" using fn nn by simp
    from c1[rule_format, OF this, of rest] nn
    show "parse_product_fuel n (expr_toks 1 (AEDist k) @ rest) =
            parse_prod_tail_fuel (n - prod_ops (AEDist k) - 1) (AEDist k) rest"
      by simp
  qed
  have c3: "\<forall>n rest. n \<ge> 4 * length (expr_toks 0 (AEDist k)) + 3 \<longrightarrow>
              (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
              parse_sum_fuel n (expr_toks 0 (AEDist k) @ rest) =
                parse_sum_tail_fuel (n - sum_ops (AEDist k) - 1) (AEDist k) rest"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 0 (AEDist k)) + 3"
      and hr: "rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    have fn': "n' \<ge> 4 * length (expr_toks 1 (AEDist k)) + 2" using fn nn by simp
    have "n' - prod_ops (AEDist k) - 1 \<ge> 1" using fn' by simp
    then obtain m where mm: "n' - prod_ops (AEDist k) - 1 = Suc m" by (cases "n' - prod_ops (AEDist k) - 1") auto
    from c2[rule_format, OF fn', of rest] mm hr nn
    show "parse_sum_fuel n (expr_toks 0 (AEDist k) @ rest) =
            parse_sum_tail_fuel (n - sum_ops (AEDist k) - 1) (AEDist k) rest"
      by (cases rest) simp_all
  qed
  from c1 c2 c3 show ?case by blast
next
  case (ADistIndep e)
  from ADistIndep.prems have we: "wf_ast_expr e" by simp
  from ADistIndep.IH[OF we] have ih3:
    "\<forall>n rest. n \<ge> 4 * length (expr_toks 0 e) + 3 \<longrightarrow>
       (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
       parse_sum_fuel n (expr_toks 0 e @ rest) =
         parse_sum_tail_fuel (n - sum_ops e - 1) e rest" by blast
  have c1: "\<forall>n rest. n \<ge> 4 * length (expr_toks 2 (ADistIndep e)) + 1 \<longrightarrow>
              parse_atom_fuel n (expr_toks 2 (ADistIndep e) @ rest) = Some (ADistIndep e, rest)"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 2 (ADistIndep e)) + 1"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    have fn': "n' \<ge> 4 * length (expr_toks 0 e) + 3" using fn nn by simp
    from sum_ops_len[OF we] fn nn have "n' - sum_ops e - 1 \<ge> 1" by simp
    then obtain m where mm: "n' - sum_ops e - 1 = Suc m" by (cases "n' - sum_ops e - 1") auto
    from ih3[rule_format, OF fn', of "TRParen # rest"] mm nn
    show "parse_atom_fuel n (expr_toks 2 (ADistIndep e) @ rest) = Some (ADistIndep e, rest)"
      by simp
  qed
  have c2: "\<forall>n rest. n \<ge> 4 * length (expr_toks 1 (ADistIndep e)) + 2 \<longrightarrow>
              parse_product_fuel n (expr_toks 1 (ADistIndep e) @ rest) =
                parse_prod_tail_fuel (n - prod_ops (ADistIndep e) - 1) (ADistIndep e) rest"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 1 (ADistIndep e)) + 2"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    have "n' \<ge> 4 * length (expr_toks 2 (ADistIndep e)) + 1" using fn nn by simp
    from c1[rule_format, OF this, of rest] nn
    show "parse_product_fuel n (expr_toks 1 (ADistIndep e) @ rest) =
            parse_prod_tail_fuel (n - prod_ops (ADistIndep e) - 1) (ADistIndep e) rest"
      by simp
  qed
  have c3: "\<forall>n rest. n \<ge> 4 * length (expr_toks 0 (ADistIndep e)) + 3 \<longrightarrow>
              (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
              parse_sum_fuel n (expr_toks 0 (ADistIndep e) @ rest) =
                parse_sum_tail_fuel (n - sum_ops (ADistIndep e) - 1) (ADistIndep e) rest"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 0 (ADistIndep e)) + 3"
      and hr: "rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    have fn': "n' \<ge> 4 * length (expr_toks 1 (ADistIndep e)) + 2" using fn nn by simp
    have "n' - prod_ops (ADistIndep e) - 1 \<ge> 1" using fn' by simp
    then obtain m where mm: "n' - prod_ops (ADistIndep e) - 1 = Suc m" by (cases "n' - prod_ops (ADistIndep e) - 1") auto
    from c2[rule_format, OF fn', of rest] mm hr nn
    show "parse_sum_fuel n (expr_toks 0 (ADistIndep e) @ rest) =
            parse_sum_tail_fuel (n - sum_ops (ADistIndep e) - 1) (ADistIndep e) rest"
      by (cases rest) simp_all
  qed
  from c1 c2 c3 show ?case by blast
next
  case (AEVec es)
  from AEVec.prems have es_ne: "es \<noteq> []" and wes: "list_all wf_ast_expr es" by simp_all
  from wes obtain e0 es' where ees: "es = e0 # es'" by (cases es) (use es_ne in auto)
  from wes ees have we0: "wf_ast_expr e0" and wes': "list_all wf_ast_expr es'" by simp_all
  have ih3_all: "list_all (\<lambda>e. \<forall>n rest. n \<ge> 4 * length (expr_toks 0 e) + 3 \<longrightarrow>
                    (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
                    parse_sum_fuel n (expr_toks 0 e @ rest) =
                      parse_sum_tail_fuel (n - sum_ops e - 1) e rest) es'"
    using AEVec.IH wes' ees by (auto simp: list_all_iff)
  from AEVec.IH[of e0] we0 ees have ih3_e0:
    "\<forall>n rest. n \<ge> 4 * length (expr_toks 0 e0) + 3 \<longrightarrow>
       (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
       parse_sum_fuel n (expr_toks 0 e0 @ rest) =
         parse_sum_tail_fuel (n - sum_ops e0 - 1) e0 rest" by auto
  have c1: "\<forall>n rest. n \<ge> 4 * length (expr_toks 2 (AEVec es)) + 1 \<longrightarrow>
              parse_atom_fuel n (expr_toks 2 (AEVec es) @ rest) = Some (AEVec es, rest)"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 2 (AEVec es)) + 1"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    let ?tail = "if es' = [] then [TRBrack] @ rest else TComma # join_sep [TComma] (map (expr_toks 0) es') @ [TRBrack] @ rest"
    have hd_t: "?tail \<noteq> []" "hd ?tail = TRBrack \<or> hd ?tail = TComma" by auto
    have fn0: "n' \<ge> 4 * length (expr_toks 0 e0) + 3"
      using fn nn ees by (cases es') auto
    from sum_ops_len[OF we0] fn0 have "n' - sum_ops e0 - 1 \<ge> 1" by arith
    then obtain m where mm: "n' - sum_ops e0 - 1 = Suc m" by (cases "n' - sum_ops e0 - 1") auto
    from ih3_e0[rule_format, OF fn0] hd_t mm
    have ps0: "parse_sum_fuel n' (expr_toks 0 e0 @ ?tail) = Some (e0, ?tail)" by auto
    from expr_toks_nonempty[OF we0, of 0] have l0: "length (expr_toks 0 e0) \<ge> 1"
      by (cases "expr_toks 0 e0") auto
    have fn': "n' \<ge> 4 * length (join_sep [TComma] (map (expr_toks 0) es') @ [TRBrack]) + 4"
      using fn nn ees l0 by (cases es') auto
    have vt: "parse_vec_tail_fuel n' ?tail = Some (es', rest)"
      using parse_vec_tail_roundtrip[OF wes' ih3_all fn'] by (cases "es' = []") simp_all
    show "parse_atom_fuel n (expr_toks 2 (AEVec es) @ rest) = Some (AEVec es, rest)"
      using nn ees ps0 vt by (cases es') simp_all
  qed
  have c2: "\<forall>n rest. n \<ge> 4 * length (expr_toks 1 (AEVec es)) + 2 \<longrightarrow>
              parse_product_fuel n (expr_toks 1 (AEVec es) @ rest) =
                parse_prod_tail_fuel (n - prod_ops (AEVec es) - 1) (AEVec es) rest"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 1 (AEVec es)) + 2"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    have "n' \<ge> 4 * length (expr_toks 2 (AEVec es)) + 1" using fn nn by simp
    from c1[rule_format, OF this, of rest] nn
    show "parse_product_fuel n (expr_toks 1 (AEVec es) @ rest) =
            parse_prod_tail_fuel (n - prod_ops (AEVec es) - 1) (AEVec es) rest"
      by simp
  qed
  have c3: "\<forall>n rest. n \<ge> 4 * length (expr_toks 0 (AEVec es)) + 3 \<longrightarrow>
              (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
              parse_sum_fuel n (expr_toks 0 (AEVec es) @ rest) =
                parse_sum_tail_fuel (n - sum_ops (AEVec es) - 1) (AEVec es) rest"
  proof (intro allI impI)
    fix n :: nat and rest :: "v3_tok list"
    assume fn: "n \<ge> 4 * length (expr_toks 0 (AEVec es)) + 3"
      and hr: "rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)"
    then obtain n' where nn: "n = Suc n'" by (cases n) auto
    have fn': "n' \<ge> 4 * length (expr_toks 1 (AEVec es)) + 2" using fn nn by simp
    have "n' - prod_ops (AEVec es) - 1 \<ge> 1" using fn' by simp
    then obtain m where mm: "n' - prod_ops (AEVec es) - 1 = Suc m" by (cases "n' - prod_ops (AEVec es) - 1") auto
    from c2[rule_format, OF fn', of rest] mm hr nn
    show "parse_sum_fuel n (expr_toks 0 (AEVec es) @ rest) =
            parse_sum_tail_fuel (n - sum_ops (AEVec es) - 1) (AEVec es) rest"
      by (cases rest) simp_all
  qed
  from c1 c2 c3 show ?case by blast
next
  case (AEOp bop e1 e2)
  from AEOp.prems have w1: "wf_ast_expr e1" and w2: "wf_ast_expr e2" by simp_all
  from AEOp.IH(1)[OF w1] have ih1_1:
    "\<forall>n rest. n \<ge> 4 * length (expr_toks 2 e1) + 1 \<longrightarrow> parse_atom_fuel n (expr_toks 2 e1 @ rest) = Some (e1, rest)"
    and ih1_2:
    "\<forall>n rest. n \<ge> 4 * length (expr_toks 1 e1) + 2 \<longrightarrow> parse_product_fuel n (expr_toks 1 e1 @ rest) = parse_prod_tail_fuel (n - prod_ops e1 - 1) e1 rest"
    and ih1_3:
    "\<forall>n rest. n \<ge> 4 * length (expr_toks 0 e1) + 3 \<longrightarrow> (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
       parse_sum_fuel n (expr_toks 0 e1 @ rest) = parse_sum_tail_fuel (n - sum_ops e1 - 1) e1 rest"
    by blast+
  from AEOp.IH(2)[OF w2] have ih2_1:
    "\<forall>n rest. n \<ge> 4 * length (expr_toks 2 e2) + 1 \<longrightarrow> parse_atom_fuel n (expr_toks 2 e2 @ rest) = Some (e2, rest)"
    and ih2_2:
    "\<forall>n rest. n \<ge> 4 * length (expr_toks 1 e2) + 2 \<longrightarrow> parse_product_fuel n (expr_toks 1 e2 @ rest) = parse_prod_tail_fuel (n - prod_ops e2 - 1) e2 rest"
    by blast+
  show ?case
  proof (cases "bop = Add \<or> bop = Sub")
    case True
    let ?op_tok = "if bop = Add then TPlus else TMinus"
    have c3: "\<forall>n rest. n \<ge> 4 * length (expr_toks 0 (AEOp bop e1 e2)) + 3 \<longrightarrow>
                (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
                parse_sum_fuel n (expr_toks 0 (AEOp bop e1 e2) @ rest) =
                  parse_sum_tail_fuel (n - sum_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
    proof (intro allI impI)
      fix n :: nat and rest :: "v3_tok list"
      assume fn: "n \<ge> 4 * length (expr_toks 0 (AEOp bop e1 e2)) + 3"
        and hr: "rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)"
      have tok0: "expr_toks 0 (AEOp bop e1 e2) = expr_toks 0 e1 @ [?op_tok] @ expr_toks 1 e2"
        using True by auto
      have fn1: "n \<ge> 4 * length (expr_toks 0 e1) + 3" using fn tok0 by simp
      have tl_nd: "?op_tok # expr_toks 1 e2 @ rest = [] \<or> (hd (?op_tok # expr_toks 1 e2 @ rest) \<noteq> TMul \<and> hd (?op_tok # expr_toks 1 e2 @ rest) \<noteq> TDiv)"
        by simp
      from ih1_3[rule_format, OF fn1 tl_nd] tok0
      have s1: "parse_sum_fuel n (expr_toks 0 (AEOp bop e1 e2) @ rest) =
                parse_sum_tail_fuel (n - sum_ops e1 - 1) e1 (?op_tok # expr_toks 1 e2 @ rest)"
        by simp
      from sum_ops_len[OF w1] have l1: "2 * sum_ops e1 + 1 \<le> length (expr_toks 0 e1)" .
      have len0: "length (expr_toks 0 (AEOp bop e1 e2)) = length (expr_toks 0 e1) + 1 + length (expr_toks 1 e2)"
        using tok0 by simp
      have m_pos: "n - sum_ops e1 - 1 \<ge> 1" using fn len0 l1 by arith
      then obtain m where mm: "n - sum_ops e1 - 1 = Suc m" by (cases "n - sum_ops e1 - 1") auto
      have m_e2: "m \<ge> 4 * length (expr_toks 1 e2) + 2"
        using fn len0 l1 mm by arith
      from prod_ops_len[OF w2] m_e2 have p2_pos: "m - prod_ops e2 - 1 \<ge> 1" by arith
      then obtain m2 where mm2: "m - prod_ops e2 - 1 = Suc m2" by (cases "m - prod_ops e2 - 1") auto
      from ih2_2[rule_format, OF m_e2, of rest] mm2 hr
      have p2: "parse_product_fuel m (expr_toks 1 e2 @ rest) = Some (e2, rest)"
        by (cases rest) simp_all
      have sum_eq: "sum_ops (AEOp bop e1 e2) = Suc (sum_ops e1)" using True by auto
      have m_eq: "m = n - sum_ops (AEOp bop e1 e2) - 1" using mm sum_eq by arith
      show "parse_sum_fuel n (expr_toks 0 (AEOp bop e1 e2) @ rest) =
              parse_sum_tail_fuel (n - sum_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
        using s1 mm p2 m_eq True by (cases "bop = Add") simp_all
    qed
    have c1: "\<forall>n rest. n \<ge> 4 * length (expr_toks 2 (AEOp bop e1 e2)) + 1 \<longrightarrow>
                parse_atom_fuel n (expr_toks 2 (AEOp bop e1 e2) @ rest) = Some (AEOp bop e1 e2, rest)"
    proof (intro allI impI)
      fix n :: nat and rest :: "v3_tok list"
      assume fn: "n \<ge> 4 * length (expr_toks 2 (AEOp bop e1 e2)) + 1"
      then obtain n' where nn: "n = Suc n'" by (cases n) auto
      have tok2: "expr_toks 2 (AEOp bop e1 e2) = TLParen # expr_toks 0 (AEOp bop e1 e2) @ [TRParen]"
        using True by auto
      have fn': "n' \<ge> 4 * length (expr_toks 0 (AEOp bop e1 e2)) + 3" using fn nn tok2 by simp
      have rp: "TRParen # rest = [] \<or> (hd (TRParen # rest) \<noteq> TMul \<and> hd (TRParen # rest) \<noteq> TDiv)" by simp
      from sum_ops_len[OF AEOp.prems] have "2 * sum_ops (AEOp bop e1 e2) + 1 \<le> length (expr_toks 0 (AEOp bop e1 e2))" .
      with fn' have "n' - sum_ops (AEOp bop e1 e2) - 1 \<ge> 1" by arith
      then obtain m where mm: "n' - sum_ops (AEOp bop e1 e2) - 1 = Suc m"
        by (cases "n' - sum_ops (AEOp bop e1 e2) - 1") auto
      from c3[rule_format, OF fn' rp] mm nn tok2
      show "parse_atom_fuel n (expr_toks 2 (AEOp bop e1 e2) @ rest) = Some (AEOp bop e1 e2, rest)"
        by simp
    qed
    have c2: "\<forall>n rest. n \<ge> 4 * length (expr_toks 1 (AEOp bop e1 e2)) + 2 \<longrightarrow>
                parse_product_fuel n (expr_toks 1 (AEOp bop e1 e2) @ rest) =
                  parse_prod_tail_fuel (n - prod_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
    proof (intro allI impI)
      fix n :: nat and rest :: "v3_tok list"
      assume fn: "n \<ge> 4 * length (expr_toks 1 (AEOp bop e1 e2)) + 2"
      then obtain n' where nn: "n = Suc n'" by (cases n) auto
      have tok1: "expr_toks 1 (AEOp bop e1 e2) = expr_toks 2 (AEOp bop e1 e2)" using True by auto
      have fn': "n' \<ge> 4 * length (expr_toks 2 (AEOp bop e1 e2)) + 1" using fn nn tok1 by simp
      have po0: "prod_ops (AEOp bop e1 e2) = 0" using True by auto
      from c1[rule_format, OF fn', of rest] nn tok1 po0
      show "parse_product_fuel n (expr_toks 1 (AEOp bop e1 e2) @ rest) =
              parse_prod_tail_fuel (n - prod_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
        by simp
    qed
    from c1 c2 c3 show ?thesis by blast
  next
    case False
    then have mul_div: "bop = Mul \<or> bop = Div" by (cases bop) auto
    let ?op_tok = "if bop = Mul then TMul else TDiv"
    have c2: "\<forall>n rest. n \<ge> 4 * length (expr_toks 1 (AEOp bop e1 e2)) + 2 \<longrightarrow>
                parse_product_fuel n (expr_toks 1 (AEOp bop e1 e2) @ rest) =
                  parse_prod_tail_fuel (n - prod_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
    proof (intro allI impI)
      fix n :: nat and rest :: "v3_tok list"
      assume fn: "n \<ge> 4 * length (expr_toks 1 (AEOp bop e1 e2)) + 2"
      have tok1: "expr_toks 1 (AEOp bop e1 e2) = expr_toks 1 e1 @ [?op_tok] @ expr_toks 2 e2"
        using mul_div by auto
      have fn1: "n \<ge> 4 * length (expr_toks 1 e1) + 2" using fn tok1 by simp
      from ih1_2[rule_format, OF fn1, of "?op_tok # expr_toks 2 e2 @ rest"] tok1
      have p1: "parse_product_fuel n (expr_toks 1 (AEOp bop e1 e2) @ rest) =
                parse_prod_tail_fuel (n - prod_ops e1 - 1) e1 (?op_tok # expr_toks 2 e2 @ rest)"
        by simp
      from prod_ops_len[OF w1] have l1: "2 * prod_ops e1 + 1 \<le> length (expr_toks 1 e1)" .
      have len1: "length (expr_toks 1 (AEOp bop e1 e2)) = length (expr_toks 1 e1) + 1 + length (expr_toks 2 e2)"
        using tok1 by simp
      have m_pos: "n - prod_ops e1 - 1 \<ge> 1" using fn len1 l1 by arith
      then obtain m where mm: "n - prod_ops e1 - 1 = Suc m" by (cases "n - prod_ops e1 - 1") auto
      have m_e2: "m \<ge> 4 * length (expr_toks 2 e2) + 1" using fn len1 l1 mm by arith
      from ih2_1[rule_format, OF m_e2, of rest]
      have a2: "parse_atom_fuel m (expr_toks 2 e2 @ rest) = Some (e2, rest)" .
      have prod_eq: "prod_ops (AEOp bop e1 e2) = Suc (prod_ops e1)" using mul_div by auto
      have m_eq: "m = n - prod_ops (AEOp bop e1 e2) - 1" using mm prod_eq by arith
      show "parse_product_fuel n (expr_toks 1 (AEOp bop e1 e2) @ rest) =
              parse_prod_tail_fuel (n - prod_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
        using p1 mm a2 m_eq mul_div by (cases "bop = Mul") simp_all
    qed
    have c3: "\<forall>n rest. n \<ge> 4 * length (expr_toks 0 (AEOp bop e1 e2)) + 3 \<longrightarrow>
                (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
                parse_sum_fuel n (expr_toks 0 (AEOp bop e1 e2) @ rest) =
                  parse_sum_tail_fuel (n - sum_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
    proof (intro allI impI)
      fix n :: nat and rest :: "v3_tok list"
      assume fn: "n \<ge> 4 * length (expr_toks 0 (AEOp bop e1 e2)) + 3"
        and hr: "rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)"
      then obtain n' where nn: "n = Suc n'" by (cases n) auto
      have tok0: "expr_toks 0 (AEOp bop e1 e2) = expr_toks 1 (AEOp bop e1 e2)" using mul_div by auto
      have fn': "n' \<ge> 4 * length (expr_toks 1 (AEOp bop e1 e2)) + 2" using fn nn tok0 by simp
      from prod_ops_len[OF AEOp.prems] have "2 * prod_ops (AEOp bop e1 e2) + 1 \<le> length (expr_toks 1 (AEOp bop e1 e2))" .
      with fn' have "n' - prod_ops (AEOp bop e1 e2) - 1 \<ge> 1" by arith
      then obtain m where mm: "n' - prod_ops (AEOp bop e1 e2) - 1 = Suc m"
        by (cases "n' - prod_ops (AEOp bop e1 e2) - 1") auto
      have so0: "sum_ops (AEOp bop e1 e2) = 0" using mul_div by auto
      from c2[rule_format, OF fn', of rest] mm hr nn tok0 so0
      show "parse_sum_fuel n (expr_toks 0 (AEOp bop e1 e2) @ rest) =
              parse_sum_tail_fuel (n - sum_ops (AEOp bop e1 e2) - 1) (AEOp bop e1 e2) rest"
        by (cases rest) simp_all
    qed
    have c1: "\<forall>n rest. n \<ge> 4 * length (expr_toks 2 (AEOp bop e1 e2)) + 1 \<longrightarrow>
                parse_atom_fuel n (expr_toks 2 (AEOp bop e1 e2) @ rest) = Some (AEOp bop e1 e2, rest)"
    proof (intro allI impI)
      fix n :: nat and rest :: "v3_tok list"
      assume fn: "n \<ge> 4 * length (expr_toks 2 (AEOp bop e1 e2)) + 1"
      then obtain n' where nn: "n = Suc n'" by (cases n) auto
      have tok2: "expr_toks 2 (AEOp bop e1 e2) = TLParen # expr_toks 0 (AEOp bop e1 e2) @ [TRParen]"
        using mul_div by auto
      have fn': "n' \<ge> 4 * length (expr_toks 0 (AEOp bop e1 e2)) + 3" using fn nn tok2 by simp
      have rp: "TRParen # rest = [] \<or> (hd (TRParen # rest) \<noteq> TMul \<and> hd (TRParen # rest) \<noteq> TDiv)" by simp
      from sum_ops_len[OF AEOp.prems] have "2 * sum_ops (AEOp bop e1 e2) + 1 \<le> length (expr_toks 0 (AEOp bop e1 e2))" .
      with fn' have "n' - sum_ops (AEOp bop e1 e2) - 1 \<ge> 1" by arith
      then obtain m where mm: "n' - sum_ops (AEOp bop e1 e2) - 1 = Suc m"
        by (cases "n' - sum_ops (AEOp bop e1 e2) - 1") auto
      from c3[rule_format, OF fn' rp] mm nn tok2
      show "parse_atom_fuel n (expr_toks 2 (AEOp bop e1 e2) @ rest) = Some (AEOp bop e1 e2, rest)"
        by simp
    qed
    from c1 c2 c3 show ?thesis by blast
  qed
qed

lemma parse_expr_toks_roundtrip:
  assumes "wf_ast_expr e"
  shows
    "(\<forall>n rest. n \<ge> 4 * length (expr_toks 2 e) + 1 \<longrightarrow>
        parse_atom_fuel n (expr_toks 2 e @ rest) = Some (e, rest))"
    and
    "(\<forall>n rest. n \<ge> 4 * length (expr_toks 1 e) + 2 \<longrightarrow>
        parse_product_fuel n (expr_toks 1 e @ rest) =
          parse_prod_tail_fuel (n - prod_ops e - 1) e rest)"
    and
    "(\<forall>n rest. n \<ge> 4 * length (expr_toks 0 e) + 3 \<longrightarrow>
        (rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)) \<longrightarrow>
        parse_sum_fuel n (expr_toks 0 e @ rest) =
          parse_sum_tail_fuel (n - sum_ops e - 1) e rest)"
  using parse_expr_toks_roundtrip_conj[OF assms] by blast+

lemma parse_expr_roundtrip:
  assumes "wf_ast_expr e"
    and hr: "rest = [] \<or> (hd rest \<noteq> TPlus \<and> hd rest \<noteq> TMinus \<and> hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)"
  shows "parse_expr (expr_toks 0 e @ rest) = Some (e, rest)"
proof -
  let ?ts = "expr_toks 0 e @ rest"
  have fn: "4 * length ?ts + 4 \<ge> 4 * length (expr_toks 0 e) + 3" by simp
  from sum_ops_len[OF assms(1)] fn have "4 * length ?ts + 4 - sum_ops e - 1 \<ge> 1" by arith
  then obtain m where mm: "4 * length ?ts + 4 - sum_ops e - 1 = Suc m"
    by (cases "4 * length ?ts + 4 - sum_ops e - 1") auto
  have hr': "rest = [] \<or> (hd rest \<noteq> TMul \<and> hd rest \<noteq> TDiv)" using hr by auto
  from parse_expr_toks_roundtrip(3)[OF assms(1), rule_format, OF fn hr'] hr mm
  show ?thesis unfolding parse_expr_def by (cases rest) simp_all
qed

fun stmt_toks :: "ast_stmt \<Rightarrow> v3_tok list" where
  "stmt_toks (ASAssign x e) = [TIdent x, TEq] @ expr_toks 0 e @ [TSemi]"
| "stmt_toks (ASUpdate x bop e) =
    (let utok = (case bop of Add \<Rightarrow> TPlusEq | Sub \<Rightarrow> TMinusEq | Mul \<Rightarrow> TMulEq | Div \<Rightarrow> TDivEq)
     in [TIdent x, utok] @ expr_toks 0 e @ [TSemi])"
| "stmt_toks (ASExpr e) = expr_toks 0 e @ [TSemi]"

fun prog_toks :: "ast_prog \<Rightarrow> v3_tok list" where
  "prog_toks (AProg ss e) = concat (map stmt_toks ss) @ [TKwReturn] @ expr_toks 0 e @ [TSemi]"

lemma expr_toks_second_not_assign:
  assumes "wf_ast_expr e"
  shows "\<not> (\<exists>x op ts'. expr_toks p e @ TSemi # rest = TIdent x # op # ts' \<and>
            op \<in> {TEq, TPlusEq, TMinusEq, TMulEq, TDivEq})"
  using assms
proof (induction e arbitrary: p)
  case (AEDist k)
  then obtain a b where "lex_range k = RangeOk (TRange a b) []"
    unfolding wf_ast_expr.simps is_valid_range_str_def
    by (auto split: range_lex_res.split_asm v3_tok.split_asm list.split_asm if_split_asm)
  then show ?case by simp
next
  case (AEOp bop e1 e2)
  from AEOp.prems have w1: "wf_ast_expr e1" by simp
  have hd_not_assign:
    "\<not> (\<exists>x op ts'. (expr_toks q e1 @ xs) @ TSemi # rest = TIdent x # op # ts' \<and>
                    op \<in> {TEq, TPlusEq, TMinusEq, TMulEq, TDivEq})"
    if xn: "xs \<noteq> []" and hxs: "hd xs \<in> {TPlus, TMinus, TMul, TDiv}" for xs q
  proof (cases "length (expr_toks q e1) \<ge> 2")
    case True
    then obtain a b cs where abc: "expr_toks q e1 = a # b # cs"
      by (cases "expr_toks q e1"; cases "tl (expr_toks q e1)") auto
    from AEOp.IH(1)[OF w1, of q] abc show ?thesis by auto
  next
    case False
    with expr_toks_nonempty[OF w1, of q] obtain a where "expr_toks q e1 = [a]"
      by (cases "expr_toks q e1") (auto simp: Suc_le_eq)
    with xn hxs show ?thesis by (cases xs) auto
  qed
  from AEOp.prems show ?case
    using hd_not_assign[of "[TPlus] @ expr_toks 1 e2" 0]
          hd_not_assign[of "[TMinus] @ expr_toks 1 e2" 0]
          hd_not_assign[of "[TMul] @ expr_toks 2 e2" 1]
          hd_not_assign[of "[TDiv] @ expr_toks 2 e2" 1]
    by (cases bop; simp add: Let_def)
qed auto

lemma expr_toks_head_not_return:
  assumes "wf_ast_expr e"
  shows "hd (expr_toks p e) \<noteq> TKwReturn"
  using assms
proof (induction e arbitrary: p)
  case (AEDist k)
  then obtain a b where "lex_range k = RangeOk (TRange a b) []"
    unfolding wf_ast_expr.simps is_valid_range_str_def
    by (auto split: range_lex_res.split_asm v3_tok.split_asm list.split_asm if_split_asm)
  then show ?case by simp
next
  case (AEOp bop e1 e2)
  from AEOp.prems have w1: "wf_ast_expr e1" by simp
  from expr_toks_nonempty[OF w1] AEOp.IH(1)[OF w1]
  show ?case by (cases bop; auto simp: Let_def hd_append)
qed auto

lemma parse_stmt_roundtrip:
  assumes "wf_ast_stmt s"
  shows "parse_stmt (stmt_toks s @ rest) = Some (s, rest)"
proof (cases s)
  case (ASAssign x e)
  with assms have we: "wf_ast_expr e" by simp
  from parse_expr_roundtrip[OF we, of "TSemi # rest"] ASAssign
  show ?thesis by (simp add: parse_stmt_def)
next
  case (ASUpdate x bop e)
  with assms have we: "wf_ast_expr e" by simp
  from parse_expr_roundtrip[OF we, of "TSemi # rest"] ASUpdate
  show ?thesis by (cases bop; simp add: parse_stmt_def)
next
  case (ASExpr e)
  with assms have we: "wf_ast_expr e" by simp
  from expr_toks_second_not_assign[OF we, of 0 rest]
  have na: "\<not> (\<exists>x op ts'. expr_toks 0 e @ TSemi # rest = TIdent x # op # ts' \<and>
              op \<in> {TEq, TPlusEq, TMinusEq, TMulEq, TDivEq})" .
  from parse_expr_roundtrip[OF we, of "TSemi # rest"] na ASExpr
  show ?thesis
    by (cases "expr_toks 0 e @ TSemi # rest"; simp add: parse_stmt_def;
        cases "tl (expr_toks 0 e @ TSemi # rest)"; auto simp: parse_stmt_def split: v3_tok.split)
qed

lemma parse_stmts_fuel_Cons:
  "t \<noteq> TKwReturn \<Longrightarrow>
   parse_stmts_fuel (Suc n) (t # ts) =
     (case parse_stmt (t # ts) of
        None \<Rightarrow> None
      | Some (s, ts') \<Rightarrow>
          (case parse_stmts_fuel n ts' of
             None \<Rightarrow> None
           | Some (ss, ts'') \<Rightarrow> Some (s # ss, ts'')))"
  by (cases t) simp_all

lemma parse_stmts_roundtrip:
  assumes "list_all wf_ast_stmt ss"
    and "n \<ge> Suc (length (concat (map stmt_toks ss)))"
  shows "parse_stmts_fuel n (concat (map stmt_toks ss) @ TKwReturn # rest) = Some (ss, TKwReturn # rest)"
  using assms
proof (induction ss arbitrary: n)
  case Nil
  then obtain n' where "n = Suc n'" by (cases n) auto
  then show ?case by simp
next
  case (Cons s ss')
  from Cons.prems(1) have ws: "wf_ast_stmt s" and wss: "list_all wf_ast_stmt ss'" by simp_all
  have hd_nr: "stmt_toks s \<noteq> []" "hd (stmt_toks s) \<noteq> TKwReturn"
  proof -
    show "stmt_toks s \<noteq> []"
      by (cases s) (use ws expr_toks_nonempty[of _ 0] in auto)
    show "hd (stmt_toks s) \<noteq> TKwReturn"
    proof (cases s)
      case (ASAssign x e)
      then show ?thesis by simp
    next
      case (ASUpdate x bop e)
      then show ?thesis by (cases bop) simp_all
    next
      case (ASExpr e)
      with ws have we: "wf_ast_expr e" by simp
      from expr_toks_nonempty[OF we, of 0] expr_toks_head_not_return[OF we, of 0] ASExpr
      show ?thesis by (simp add: hd_append)
    qed
  qed
  from hd_nr(1) obtain t0 ts0 where sts: "stmt_toks s = t0 # ts0" by (cases "stmt_toks s") auto
  from hd_nr(2) sts have t0_nr: "t0 \<noteq> TKwReturn" by simp
  from sts have ls: "length (stmt_toks s) \<ge> 1" by simp
  from Cons.prems(2) obtain n' where nn: "n = Suc n'" by (cases n) auto
  have fn': "n' \<ge> Suc (length (concat (map stmt_toks ss')))"
    using Cons.prems(2) nn ls by simp
  from parse_stmt_roundtrip[OF ws, of "concat (map stmt_toks ss') @ TKwReturn # rest"]
       Cons.IH[OF wss fn'] parse_stmts_fuel_Cons[OF t0_nr] sts nn
  show ?case by simp
qed

lemma lex_v3_print_stmt:
  assumes "wf_ast_stmt s" "ok_after rest"
  shows "lex_v3 (print_stmt s @ rest) =
         map_option (\<lambda>ts. stmt_toks s @ ts) (lex_v3 rest)"
proof -
  have ch_sm: "CHR '';'' \<in> set ''()[],;''" by simp
  have ok_sm: "ok_after (CHR '';'' # rest)" by (rule ok_after_char) simp
  have st_sm: "lex_v3 (CHR '';'' # rest) = map_option (Cons TSemi) (lex_v3 rest)"
    using lex_v3_step[OF lex_one_char_punct(2)[OF ch_sm] _ lex_one_char_punct(1)[OF ch_sm]] by simp
  have ws_sp: "is_ascii_ws (CHR '' '')" by (simp add: is_ascii_ws_def)
  show ?thesis
  proof (cases s)
    case (ASAssign x e)
    with assms(1) have vx: "is_valid_ident x" and we: "wf_ast_expr e" by simp_all
    have ok_eq: "ok_after ('' = '' @ print_expr e @ '';'' @ rest)"
      using ok_after_space_non_dot[of "CHR ''=''" "CHR '' '' # print_expr e @ '';'' @ rest"]
      by (simp add: is_ascii_ws_def)
    from vx obtain c cs where ccs: "x = c # cs" "is_ident_start c" by (cases x) (auto simp: is_valid_ident_def)
    have nws: "\<not> is_ascii_ws c" "c \<noteq> CHR ''/''"
      using ccs(2) by (auto simp: is_ident_start_def is_alpha_def is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
    have sk_x: "skip_ws_comments (x @ '' = '' @ print_expr e @ '';'' @ rest) = x @ '' = '' @ print_expr e @ '';'' @ rest"
      using ccs(1) skip_ws_comments_non_ws_non_slash[OF nws] by simp
    have st_x: "lex_v3 (x @ '' = '' @ print_expr e @ '';'' @ rest) =
                map_option (Cons (TIdent x)) (lex_v3 ('' = '' @ print_expr e @ '';'' @ rest))"
      using lex_v3_step[OF sk_x _ lex_one_ident[OF vx ok_eq]] ccs(1) by simp
    have nws_eq: "\<not> is_ascii_ws (CHR ''='')" "CHR ''='' \<noteq> CHR ''/''"
      by (auto simp: is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
    have sk_eq: "skip_ws_comments (''= '' @ t) = ''= '' @ t" for t
      using skip_ws_comments_non_ws_non_slash[OF nws_eq] by simp
    have lo_eq: "lex_one (''= '' @ t) = Some (TEq, CHR '' '' # t)" for t
      by (simp add: lex_one_def lex_range_def lex_signed_int_def takeWhile_eq_Nil_iff is_digit_def
                    lex_number_str_def lex_ident_def is_ident_start_def is_alpha_def lex_punct_def)
    have st_eq: "lex_v3 ('' = '' @ print_expr e @ '';'' @ rest) =
                 map_option (Cons TEq) (lex_v3 (print_expr e @ '';'' @ rest))"
      using lex_v3_ws_head[OF ws_sp] lex_v3_step[OF sk_eq _ lo_eq] by simp
    from st_x st_eq lex_v3_print_expr_prec[OF we ok_sm, of 0] st_sm ASAssign
    show ?thesis by (auto simp: print_expr_def option.map_comp o_def)
  next
    case (ASUpdate x bop e)
    with assms(1) have vx: "is_valid_ident x" and we: "wf_ast_expr e" by simp_all
    obtain uc utok where uop:
      "print_update_op bop = [uc, CHR ''='']"
      "uc \<in> set ''+-*/''"
      "utok = (case bop of Add \<Rightarrow> TPlusEq | Sub \<Rightarrow> TMinusEq | Mul \<Rightarrow> TMulEq | Div \<Rightarrow> TDivEq)"
      by (cases bop) (auto simp: print_update_op_def)
    have ok_up: "ok_after ('' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest)"
      using uop(1,2) by (auto intro!: ok_after_space_non_dot simp: is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
    from vx obtain c cs where ccs: "x = c # cs" "is_ident_start c" by (cases x) (auto simp: is_valid_ident_def)
    have nws: "\<not> is_ascii_ws c" "c \<noteq> CHR ''/''"
      using ccs(2) by (auto simp: is_ident_start_def is_alpha_def is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
    have sk_x: "skip_ws_comments (x @ '' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest) =
                x @ '' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest"
      using ccs(1) skip_ws_comments_non_ws_non_slash[OF nws] by simp
    have st_x: "lex_v3 (x @ '' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest) =
                map_option (Cons (TIdent x)) (lex_v3 ('' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest))"
      using lex_v3_step[OF sk_x _ lex_one_ident[OF vx ok_up]] ccs(1) by simp
    have sk_up: "skip_ws_comments (uc # CHR ''='' # CHR '' '' # t) = uc # CHR ''='' # CHR '' '' # t" for t
    proof (cases "uc = CHR ''/''")
      case True
      then show ?thesis using skip_ws_comments_slash_non_slash[of "CHR ''='' # CHR '' '' # t"] by simp
    next
      case False
      have nws_uc: "\<not> is_ascii_ws uc" using uop(2)
        by (auto simp: is_ascii_ws_def)
      from nws_uc False show ?thesis by (rule skip_ws_comments_non_ws_non_slash)
    qed
    have uc_nd: "\<not> is_digit uc" and uc_ni: "\<not> is_ident_start uc" and uc_np: "uc \<noteq> CHR ''.''"
      and eq_nd: "\<not> is_digit (CHR ''='')" and minus_nd: "\<not> is_digit (CHR ''-'')" "\<not> is_ident_start (CHR ''-'')"
      using uop(2) by (auto simp: is_digit_def is_ident_start_def is_alpha_def)
    have lo_up: "lex_one (uc # CHR ''='' # CHR '' '' # t) = Some (utok, CHR '' '' # t)" for t
      using uop
      by (cases bop; auto simp: lex_one_def lex_range_def lex_signed_int_def takeWhile_eq_Nil_iff
                                print_update_op_def uc_nd uc_ni uc_np eq_nd minus_nd
                                lex_number_str_def lex_ident_def lex_punct_def)
    have st_up: "lex_v3 ('' '' @ print_update_op bop @ '' '' @ print_expr e @ '';'' @ rest) =
                 map_option (Cons utok) (lex_v3 (print_expr e @ '';'' @ rest))"
      using uop(1) lex_v3_ws_head[OF ws_sp] lex_v3_step[OF sk_up _ lo_up] by simp
    from st_x st_up lex_v3_print_expr_prec[OF we ok_sm, of 0] st_sm ASUpdate uop(3)
    show ?thesis by (auto simp: print_expr_def option.map_comp o_def)
  next
    case (ASExpr e)
    with assms(1) have we: "wf_ast_expr e" by simp
    from lex_v3_print_expr_prec[OF we ok_sm, of 0] st_sm ASExpr
    show ?thesis by (auto simp: print_expr_def option.map_comp o_def)
  qed
qed

lemma lex_v3_print_src:
  assumes "wf_ast_syntax a"
  shows "lex_v3 (print_src a) = Some (prog_toks a)"
proof (cases a)
  case (AProg ss e)
  with assms have wss: "list_all wf_ast_stmt ss" and we: "wf_ast_expr e" by simp_all
  have ch_sm: "CHR '';'' \<in> set ''()[],;''" by simp
  have ok_sm: "ok_after '';''" by (rule ok_after_char) simp
  have st_sm: "lex_v3 '';'' = Some [TSemi]"
    using lex_v3_step[OF lex_one_char_punct(2)[OF ch_sm] _ lex_one_char_punct(1)[OF ch_sm], of "[]"]
    by simp
  have ws_sp: "is_ascii_ws (CHR '' '')" by (simp add: is_ascii_ws_def)
  have ws_nl: "is_ascii_ws ch_nl" by (simp add: is_ascii_ws_def ch_nl_def)
  have ret_toks: "lex_v3 (''return '' @ print_expr e @ '';'') = Some (TKwReturn # expr_toks 0 e @ [TSemi])"
    using lex_v3_step[OF lex_one_return_space(2) _ lex_one_return_space(1)]
          lex_v3_ws_head[OF ws_sp] lex_v3_print_expr_prec[OF we ok_sm, of 0] st_sm
    by (simp add: print_expr_def option.map_comp o_def)
  have stmts_toks:
    "list_all wf_ast_stmt ss \<Longrightarrow> ss \<noteq> [] \<Longrightarrow>
     lex_v3 (join_sep [ch_nl] (map print_stmt ss) @ [ch_nl] @ ''return '' @ print_expr e @ '';'') =
     Some (concat (map stmt_toks ss) @ [TKwReturn] @ expr_toks 0 e @ [TSemi])"
    for ss
  proof (induction ss)
    case Nil
    then show ?case by simp
  next
    case (Cons s ss')
    show ?case
    proof (cases ss')
      case Nil
      have ok_ret: "ok_after (ch_nl # ''return '' @ print_expr e @ '';'')"
        using ok_after_nl_non_dot[of "CHR ''r''" "''eturn '' @ print_expr e @ '';''"]
        by (simp add: is_ascii_ws_def)
      from Cons.prems(1) Nil lex_v3_print_stmt[OF _ ok_ret, of s] lex_v3_ws_head[OF ws_nl] ret_toks
      show ?thesis by simp
    next
      case (Cons s2 ss2)
      with Cons.prems(1) have ws: "wf_ast_stmt s" and ws2: "wf_ast_stmt s2" and wss': "list_all wf_ast_stmt ss'"
        by simp_all
      have ok_s2: "ok_after (ch_nl # join_sep [ch_nl] (map print_stmt ss') @ [ch_nl] @ ''return '' @ print_expr e @ '';'')"
      proof -
        have "hd (print_stmt s2) \<noteq> CHR ''.'' \<and> \<not> is_ascii_ws (hd (print_stmt s2))"
        proof (cases s2)
          case (ASAssign x2 e2)
          with ws2 obtain c cs where "x2 = c # cs" "is_ident_start c"
            by (cases x2) (auto simp: is_valid_ident_def)
          with ASAssign show ?thesis
            by (auto simp: is_ident_start_def is_alpha_def is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
        next
          case (ASUpdate x2 bop2 e2)
          with ws2 obtain c cs where "x2 = c # cs" "is_ident_start c"
            by (cases x2) (auto simp: is_valid_ident_def)
          with ASUpdate show ?thesis
            by (auto simp: is_ident_start_def is_alpha_def is_ascii_ws_def ch_tab_def ch_nl_def ch_cr_def)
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
          using Cons ok_after_nl_non_dot
          by (cases ss2; cases "print_stmt s2") simp_all
      qed
      from Cons.IH[OF wss'] Cons lex_v3_print_stmt[OF ws ok_s2] lex_v3_ws_head[OF ws_nl]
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

theorem parse_print_src_roundtrip:
  assumes "wf_ast_syntax a"
  shows "parse_src (print_src a) = Some a"
proof (cases a)
  case (AProg ss e)
  with assms have wss: "list_all wf_ast_stmt ss" and we: "wf_ast_expr e" by simp_all
  from lex_v3_print_src[OF assms] AProg
  have lx: "lex_v3 (print_src a) = Some (concat (map stmt_toks ss) @ TKwReturn # expr_toks 0 e @ [TSemi])"
    by simp
  have fn: "Suc (length (concat (map stmt_toks ss) @ TKwReturn # expr_toks 0 e @ [TSemi])) \<ge>
            Suc (length (concat (map stmt_toks ss)))" by simp
  from parse_stmts_roundtrip[OF wss fn, of "expr_toks 0 e @ [TSemi]"]
       parse_expr_roundtrip[OF we, of "[TSemi]"]
       lx AProg
  show ?thesis by (simp add: parse_src_def parse_tokens_def)
qed

end

