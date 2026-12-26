theory CircuitIR
  imports RegIR
begin

section \<open>Frozen Gate-Level Circuit IR\<close>

text \<open>
  Defines the gate-level circuit representation (\<open>circ_gate\<close>, \<open>circ_prog\<close>)
  matching the OpenQASM 2.0 subset shared with \<open>CircuitSyntax.thy\<close>, its
  sparse state-vector semantics over basis functions \<open>nat \<Rightarrow> bool\<close>,
  reversibility/unitarity lemmas, and the Born-rule output distribution
  \<open>circ_out_law\<close> measuring \<open>cp_measured\<close> as a signed two's-complement integer.
\<close>

datatype circ_gate =
  GX nat | GZ nat | GH nat | GS nat | GSdg nat | GT nat | GTdg nat
| GCX nat nat | GCH nat nat | GCCX nat nat nat
| GRy rat nat | GRz rat nat

datatype circ_prog =
  CircProg
    (cp_qubits: nat)
    (cp_gates: "circ_gate list")
    (cp_measured: "nat list")

fun inverse_gate :: "circ_gate \<Rightarrow> circ_gate" where
  "inverse_gate (GX t) = GX t"
| "inverse_gate (GZ t) = GZ t"
| "inverse_gate (GH t) = GH t"
| "inverse_gate (GS t) = GSdg t"
| "inverse_gate (GSdg t) = GS t"
| "inverse_gate (GT t) = GTdg t"
| "inverse_gate (GTdg t) = GT t"
| "inverse_gate (GCX c t) = GCX c t"
| "inverse_gate (GCH c t) = GCH c t"
| "inverse_gate (GCCX c1 c2 t) = GCCX c1 c2 t"
| "inverse_gate (GRy r t) = GRy (- r) t"
| "inverse_gate (GRz r t) = GRz (- r) t"

definition rev_gate_list :: "circ_gate list \<Rightarrow> circ_gate list" where
  "rev_gate_list gs = rev (map inverse_gate gs)"

lemma rev_gate_list_Nil[simp]: "rev_gate_list [] = []"
  by (simp add: rev_gate_list_def)

lemma rev_gate_list_Cons[simp]: "rev_gate_list (g # gs) = rev_gate_list gs @ [inverse_gate g]"
  by (simp add: rev_gate_list_def)

lemma rev_gate_list_append[simp]: "rev_gate_list (gs1 @ gs2) = rev_gate_list gs2 @ rev_gate_list gs1"
  by (simp add: rev_gate_list_def)

lemma inverse_gate_involutive[simp]: "inverse_gate (inverse_gate g) = g"
  by (cases g) simp_all

lemma rev_gate_list_involutive[simp]: "rev_gate_list (rev_gate_list gs) = gs"
  by (simp add: rev_gate_list_def rev_map comp_def)

fun gate_wires :: "circ_gate \<Rightarrow> nat list" where
  "gate_wires (GX t) = [t]"
| "gate_wires (GZ t) = [t]"
| "gate_wires (GH t) = [t]"
| "gate_wires (GS t) = [t]"
| "gate_wires (GSdg t) = [t]"
| "gate_wires (GT t) = [t]"
| "gate_wires (GTdg t) = [t]"
| "gate_wires (GCX c t) = [c, t]"
| "gate_wires (GCH c t) = [c, t]"
| "gate_wires (GCCX c1 c2 t) = [c1, c2, t]"
| "gate_wires (GRy _ t) = [t]"
| "gate_wires (GRz _ t) = [t]"

lemma gate_wires_inverse_gate[simp]: "gate_wires (inverse_gate g) = gate_wires g"
  by (cases g) simp_all

definition wf_circ_gate :: "nat \<Rightarrow> circ_gate \<Rightarrow> bool" where
  "wf_circ_gate n g \<longleftrightarrow> distinct (gate_wires g) \<and> (\<forall>q \<in> set (gate_wires g). q < n)"

lemma wf_circ_gate_inverse[simp]: "wf_circ_gate n (inverse_gate g) = wf_circ_gate n g"
  by (simp add: wf_circ_gate_def)

lemma wf_circ_gate_mono:
  "wf_circ_gate n g \<Longrightarrow> n \<le> m \<Longrightarrow> wf_circ_gate m g"
  by (auto simp: wf_circ_gate_def)

definition wf_circ_prog :: "circ_prog \<Rightarrow> bool" where
  "wf_circ_prog cp \<longleftrightarrow>
     (\<forall>g \<in> set (cp_gates cp). wf_circ_gate (cp_qubits cp) g) \<and>
     distinct (cp_measured cp) \<and>
     (\<forall>q \<in> set (cp_measured cp). q < cp_qubits cp)"

section \<open>Two's-Complement Bit Encoding and Decoding\<close>

fun read_bits_nat :: "(nat \<Rightarrow> bool) \<Rightarrow> nat list \<Rightarrow> nat" where
  "read_bits_nat _ [] = 0"
| "read_bits_nat b (q # qs) = (if b q then 1 else 0) + 2 * read_bits_nat b qs"

definition read_bits_int :: "(nat \<Rightarrow> bool) \<Rightarrow> nat list \<Rightarrow> int" where
  "read_bits_int b qs = smod_bits (length qs) (int (read_bits_nat b qs))"

definition nat_bit :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "nat_bit n i \<longleftrightarrow> (n div 2 ^ i) mod 2 = 1"

fun set_bits_nat :: "(nat \<Rightarrow> bool) \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> bool)" where
  "set_bits_nat b [] _ = b"
| "set_bits_nat b (q # qs) n = set_bits_nat (b(q := odd n)) qs (n div 2)"

definition set_bits_int :: "(nat \<Rightarrow> bool) \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> (nat \<Rightarrow> bool)" where
  "set_bits_int b qs x = set_bits_nat b qs (nat (x mod 2 ^ length qs))"

lemma read_bits_nat_lt: "read_bits_nat b qs < 2 ^ length qs"
  by (induction qs) auto

lemma read_bits_nat_cong:
  "(\<forall>q \<in> set qs. b1 q = b2 q) \<Longrightarrow> read_bits_nat b1 qs = read_bits_nat b2 qs"
  by (induction qs) auto

lemma read_bits_int_cong:
  "(\<forall>q \<in> set qs. b1 q = b2 q) \<Longrightarrow> read_bits_int b1 qs = read_bits_int b2 qs"
  by (simp add: read_bits_int_def read_bits_nat_cong[of qs b1 b2])

lemma read_bits_nat_append:
  "read_bits_nat b (qs1 @ qs2) = read_bits_nat b qs1 + 2 ^ length qs1 * read_bits_nat b qs2"
  by (induction qs1) (auto simp: algebra_simps)

lemma read_bits_nat_false[simp]: "(\<forall>q \<in> set qs. \<not> b q) \<Longrightarrow> read_bits_nat b qs = 0"
  by (induction qs) auto

lemma read_bits_nat_zero_fun[simp]: "read_bits_nat (\<lambda>_. False) qs = 0"
  by simp

lemma read_bits_int_zero_fun[simp]:
  "qs \<noteq> [] \<Longrightarrow> read_bits_int (\<lambda>_. False) qs = 0"
  by (simp add: read_bits_int_def smod_bits_def)

lemma set_bits_nat_outside[simp]:
  "q \<notin> set qs \<Longrightarrow> set_bits_nat b qs n q = b q"
  by (induction qs arbitrary: b n) auto

lemma set_bits_int_outside[simp]:
  "q \<notin> set qs \<Longrightarrow> set_bits_int b qs x q = b q"
  by (simp add: set_bits_int_def)

lemma set_bits_nat_nth[simp]:
  assumes "distinct qs" and "i < length qs"
  shows "set_bits_nat b qs n (qs ! i) = nat_bit n i"
  using assms
proof (induction qs arbitrary: b n i)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  from Cons.prems(1) have qn: "q \<notin> set qs" and d: "distinct qs" by simp_all
  show ?case
  proof (cases i)
    case 0
    then show ?thesis using qn by (simp add: nat_bit_def odd_iff_mod_2_eq_one)
  next
    case (Suc i')
    with Cons.prems(2) have i': "i' < length qs" by simp
    have "set_bits_nat (b(q := odd n)) qs (n div 2) (qs ! i') = nat_bit (n div 2) i'"
      using Cons.IH[OF d i'] by simp
    also have "... = nat_bit n (Suc i')"
      by (simp add: nat_bit_def div_mult2_eq)
    finally show ?thesis using Suc by simp
  qed
qed

lemma set_bits_nat_mod:
  "set_bits_nat b qs (n mod 2 ^ length qs) = set_bits_nat b qs n"
proof (induction qs arbitrary: b n)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  have o: "odd (n mod (2 * 2 ^ length qs)) = odd n"
    by (simp add: odd_iff_mod_2_eq_one mod_mod_cancel)
  have d: "n mod (2 * 2 ^ length qs) div 2 = (n div 2) mod 2 ^ length qs"
    by (simp add: mod_mult2_eq)
  show ?case
    by (simp add: o d, rule Cons.IH)
qed

lemma read_bits_nat_set_bits_nat[simp]:
  "distinct qs \<Longrightarrow> read_bits_nat (set_bits_nat b qs n) qs = n mod 2 ^ length qs"
proof (induction qs arbitrary: b n)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  from Cons.prems have qn: "q \<notin> set qs" and d: "distinct qs" by simp_all
  have qv: "set_bits_nat (b(q := odd n)) qs (n div 2) q = odd n"
    using qn by simp
  have rest: "read_bits_nat (set_bits_nat (b(q := odd n)) qs (n div 2)) qs = (n div 2) mod 2 ^ length qs"
    using Cons.IH[OF d] by simp
  show ?case using qv rest by (simp add: odd_iff_mod_2_eq_one mod_mult2_eq)
qed

lemma set_bits_nat_read_bits_nat:
  "set_bits_nat b qs (read_bits_nat b qs) = b"
proof (induction qs arbitrary: b)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  have o: "odd ((if b q then 1 else 0) + 2 * read_bits_nat b qs) = b q" by auto
  have d: "((if b q then 1 else 0) + 2 * read_bits_nat b qs) div 2 = read_bits_nat b qs" by auto
  have upd: "b(q := b q) = b" by auto
  show ?case using Cons.IH[of b] o d upd by simp
qed

lemma set_bits_nat_overwrite:
  "distinct qs \<Longrightarrow> set_bits_nat (set_bits_nat b qs m) qs n = set_bits_nat b qs n"
proof (induction qs arbitrary: b m n)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  from Cons.prems have qn: "q \<notin> set qs" and d: "distinct qs" by simp_all
  have comm: "\<And>b' k v. (set_bits_nat b' qs k)(q := v) = set_bits_nat (b'(q := v)) qs k"
    using qn
  proof (induction qs arbitrary: b' k)
    case Nil then show ?case by simp
  next
    case (Cons r rs)
    then have ne: "q \<noteq> r" and qrs: "q \<notin> set rs" by simp_all
    have tw: "b'(r := odd k, q := v) = b'(q := v, r := odd k)"
      by (intro ext) (use ne in auto)
    show ?case
      by (simp only: set_bits_nat.simps Cons.IH[OF qrs] tw)
  qed
  have "set_bits_nat (set_bits_nat (b(q := odd m)) qs (m div 2)) (q # qs) n =
        set_bits_nat ((set_bits_nat (b(q := odd m)) qs (m div 2))(q := odd n)) qs (n div 2)"
    by (simp only: set_bits_nat.simps)
  also have "... = set_bits_nat (set_bits_nat (b(q := odd n)) qs (m div 2)) qs (n div 2)"
    by (simp only: comm fun_upd_upd)
  also have "... = set_bits_nat (b(q := odd n)) qs (n div 2)"
    by (simp only: Cons.IH[OF d])
  finally show ?case by (simp only: set_bits_nat.simps)
qed

lemma set_bits_nat_zero_eq_set_false:
  "distinct qs \<Longrightarrow> b = set_bits_nat b qs 0 \<longleftrightarrow> (\<forall>q \<in> set qs. \<not> b q)"
proof
  assume "distinct qs" and eq: "b = set_bits_nat b qs 0"
  show "\<forall>q \<in> set qs. \<not> b q"
  proof
    fix q assume "q \<in> set qs"
    then obtain i where i: "i < length qs" and qi: "q = qs ! i" by (auto simp: in_set_conv_nth)
    have "b q = set_bits_nat b qs 0 (qs ! i)" using eq qi by simp
    also have "... = nat_bit 0 i" using set_bits_nat_nth[OF \<open>distinct qs\<close> i] .
    also have "... = False" by (simp add: nat_bit_def)
    finally show "\<not> b q" by simp
  qed
next
  assume "distinct qs" and all_f: "\<forall>q \<in> set qs. \<not> b q"
  have "read_bits_nat b qs = 0" using all_f by simp
  with set_bits_nat_read_bits_nat[of b qs] show "b = set_bits_nat b qs 0" by simp
qed

lemma set_bits_nat_comm:
  assumes "set qs1 \<inter> set qs2 = {}"
  shows "set_bits_nat (set_bits_nat b qs1 m) qs2 n = set_bits_nat (set_bits_nat b qs2 n) qs1 m"
  using assms
proof (induction qs1 arbitrary: b m)
  case Nil
  then show ?case by simp
next
  case (Cons q qs1)
  from Cons.prems have qn: "q \<notin> set qs2" and dj: "set qs1 \<inter> set qs2 = {}" by auto
  have upd_comm: "\<And>b' k v. set_bits_nat (b'(q := v)) qs2 k = (set_bits_nat b' qs2 k)(q := v)"
    using qn
  proof (induction qs2 arbitrary: b' k)
    case Nil then show ?case by simp
  next
    case (Cons r rs)
    then have ne: "q \<noteq> r" and qrs: "q \<notin> set rs" by simp_all
    have tw: "b'(q := v, r := odd k) = b'(r := odd k, q := v)"
      by (intro ext) (use ne in auto)
    show ?case
      by (simp only: set_bits_nat.simps Cons.IH[OF qrs] tw)
  qed
  show ?case
    by (simp only: set_bits_nat.simps Cons.IH[OF dj] upd_comm)
qed

lemma smod_bits_mod_eq[simp]:
  "smod_bits w (x mod 2 ^ w) = smod_bits w x"
  by (simp add: smod_bits_def mod_add_left_eq)

lemma read_bits_int_set_bits_int[simp]:
  "distinct qs \<Longrightarrow> read_bits_int (set_bits_int b qs x) qs = smod_bits (length qs) x"
proof -
  assume d: "distinct qs"
  have "read_bits_nat (set_bits_int b qs x) qs = nat (x mod 2 ^ length qs) mod 2 ^ length qs"
    by (simp add: set_bits_int_def d)
  also have "... = nat (x mod 2 ^ length qs)"
    by (simp add: nat_mod_distrib)
  finally have h: "int (read_bits_nat (set_bits_int b qs x) qs) = x mod 2 ^ length qs"
    by simp
  show ?thesis by (simp add: read_bits_int_def h)
qed

lemma set_bits_int_read_bits_int:
  assumes "length qs \<ge> 1"
  shows "set_bits_int b qs (read_bits_int b qs) = b"
proof -
  have "read_bits_int b qs mod 2 ^ length qs = int (read_bits_nat b qs) mod 2 ^ length qs"
    by (simp add: read_bits_int_def smod_bits_def mod_diff_left_eq mod_add_right_eq)
  also have "... = int (read_bits_nat b qs)"
    using read_bits_nat_lt[of b qs] by (simp add: mod_pos_pos_trivial)
  finally have "nat (read_bits_int b qs mod 2 ^ length qs) = read_bits_nat b qs" by simp
  then show ?thesis
    by (simp add: set_bits_int_def set_bits_nat_read_bits_nat)
qed

lemma read_bits_int_in_sbits:
  "length qs \<ge> 1 \<Longrightarrow> in_sbits (length qs) (read_bits_int b qs)"
  by (simp add: read_bits_int_def smod_bits_in_sbits)

lemma read_bits_nat_inj_on:
  assumes "distinct qs"
    and "\<forall>q. q \<notin> set qs \<longrightarrow> b1 q = b2 q"
    and "read_bits_nat b1 qs = read_bits_nat b2 qs"
  shows "b1 = b2"
proof (intro ext)
  fix q
  show "b1 q = b2 q"
  proof (cases "q \<in> set qs")
    case False
    then show ?thesis using assms(2) by simp
  next
    case True
    have eq1: "set_bits_nat b1 qs (read_bits_nat b1 qs) = b1"
      and eq2: "set_bits_nat b2 qs (read_bits_nat b2 qs) = b2"
      by (simp_all add: set_bits_nat_read_bits_nat)
    from True assms(1) obtain i where i: "i < length qs" and qi: "q = qs ! i"
      by (auto simp: in_set_conv_nth)
    have "b1 q = set_bits_nat b1 qs (read_bits_nat b1 qs) (qs ! i)"
      using eq1 qi by simp
    also have "... = nat_bit (read_bits_nat b1 qs) i"
      by (rule set_bits_nat_nth[OF assms(1) i])
    also have "... = nat_bit (read_bits_nat b2 qs) i"
      using assms(3) by simp
    also have "... = set_bits_nat b2 qs (read_bits_nat b2 qs) (qs ! i)"
      by (rule set_bits_nat_nth[OF assms(1) i, symmetric])
    also have "... = b2 q"
      using eq2 qi by simp
    finally show ?thesis .
  qed
qed

lemma read_bits_nat_eq_sum:
  "read_bits_nat b qs = (\<Sum>i<length qs. if b (qs ! i) then 2 ^ i else 0)"
proof (induction qs)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  have "(\<Sum>i<Suc (length qs). if b ((q # qs) ! i) then 2 ^ i else 0) =
        (if b q then 1 else 0) + (\<Sum>i<length qs. if b (qs ! i) then 2 ^ Suc i else 0)"
    by (subst sum.lessThan_Suc_shift) simp
  also have "(\<Sum>i<length qs. if b (qs ! i) then (2 :: nat) ^ Suc i else 0) =
             2 * (\<Sum>i<length qs. if b (qs ! i) then 2 ^ i else 0)"
    by (simp add: sum_distrib_left) (intro sum.cong[OF refl]; simp)
  finally show ?case using Cons.IH by simp
qed

section \<open>Finite Basis Sets and Sparse Quantum State Semantics\<close>

definition basis_set :: "nat \<Rightarrow> (nat \<Rightarrow> bool) set" where
  "basis_set n = {b. \<forall>q \<ge> n. \<not> b q}"

lemma zero_in_basis_set[simp]: "(\<lambda>_. False) \<in> basis_set n"
  by (simp add: basis_set_def)

lemma basis_set_upd_in[simp]:
  "q < n \<Longrightarrow> b \<in> basis_set n \<Longrightarrow> b(q := v) \<in> basis_set n"
  by (auto simp: basis_set_def)

lemma basis_set_set_bits_nat[simp]:
  "set qs \<subseteq> {..<n} \<Longrightarrow> b \<in> basis_set n \<Longrightarrow> set_bits_nat b qs k \<in> basis_set n"
proof (auto simp: basis_set_def)
  fix q assume sub: "set qs \<subseteq> {..<n}" and hb: "\<forall>q\<ge>n. \<not> b q" and hq: "n \<le> q"
    and hs: "set_bits_nat b qs k q"
  have qn: "q \<notin> set qs" using sub hq by auto
  show False using hs hb hq qn by simp
qed

lemma basis_set_bij:
  "bij_betw (\<lambda>b. read_bits_nat b [0..<n]) (basis_set n) {..<2 ^ n}"
proof (rule bij_betwI[of _ _ _ "set_bits_nat (\<lambda>_. False) [0..<n]"])
  show "(\<lambda>b. read_bits_nat b [0..<n]) \<in> basis_set n \<rightarrow> {..<2 ^ n}"
    using read_bits_nat_lt[of _ "[0..<n]"] by simp
  show "set_bits_nat (\<lambda>_. False) [0..<n] \<in> {..<2 ^ n} \<rightarrow> basis_set n"
    by (auto intro!: basis_set_set_bits_nat)
  fix b assume hb: "b \<in> basis_set n"
  show "set_bits_nat (\<lambda>_. False) [0..<n] (read_bits_nat b [0..<n]) = b"
  proof (intro ext)
    fix q
    show "set_bits_nat (\<lambda>_. False) [0..<n] (read_bits_nat b [0..<n]) q = b q"
    proof (cases "q < n")
      case False
      with hb show ?thesis by (auto simp: basis_set_def)
    next
      case True
      then have "set_bits_nat (\<lambda>_. False) [0..<n] (read_bits_nat b [0..<n]) ([0..<n] ! q) =
                 nat_bit (read_bits_nat b [0..<n]) q"
        by (intro set_bits_nat_nth) auto
      also have "... = set_bits_nat b [0..<n] (read_bits_nat b [0..<n]) ([0..<n] ! q)"
        using True by (intro set_bits_nat_nth[symmetric]) auto
      also have "... = b q"
        using True by (simp add: set_bits_nat_read_bits_nat)
      finally show ?thesis using True by simp
    qed
  qed
  next
  fix y :: nat assume hy: "y \<in> {..<2 ^ n}"
  show "read_bits_nat (set_bits_nat (\<lambda>_. False) [0..<n] y) [0..<n] = y"
    using hy by simp
qed

lemma finite_basis_set[simp]: "finite (basis_set n)"
  using bij_betw_finite[OF basis_set_bij] by simp

lemma card_basis_set[simp]: "card (basis_set n) = 2 ^ n"
  using bij_betw_same_card[OF basis_set_bij] by simp

lemma basis_set_split_bit:
  assumes "t < n"
  shows "bij_betw (\<lambda>b. b(t := True)) {b \<in> basis_set n. \<not> b t} {b \<in> basis_set n. b t}"
proof (rule bij_betwI[of _ _ _ "\<lambda>b. b(t := False)"])
  show "(\<lambda>b. b(t := True)) \<in> {b \<in> basis_set n. \<not> b t} \<rightarrow> {b \<in> basis_set n. b t}"
    using assms by auto
  show "(\<lambda>b. b(t := False)) \<in> {b \<in> basis_set n. b t} \<rightarrow> {b \<in> basis_set n. \<not> b t}"
    using assms by auto
  fix b assume "b \<in> {b \<in> basis_set n. \<not> b t}"
  then show "b(t := True, t := False) = b" by (intro ext) auto
next
  fix b assume "b \<in> {b \<in> basis_set n. b t}"
  then show "b(t := False, t := True) = b" by (intro ext) auto
qed

lemma basis_set_flip_sum:
  assumes "t < n"
  shows "(\<Sum>b \<in> basis_set n. f (b(t := \<not> b t))) = (\<Sum>b \<in> basis_set n. f b)"
proof -
  let ?B0 = "{b \<in> basis_set n. \<not> b t}"
  let ?B1 = "{b \<in> basis_set n. b t}"
  have part: "basis_set n = ?B0 \<union> ?B1" "?B0 \<inter> ?B1 = {}"
    "finite ?B0" "finite ?B1" by auto
  have s0: "(\<Sum>b \<in> ?B0. f (b(t := \<not> b t))) = (\<Sum>b \<in> ?B1. f b)"
  proof -
    have "(\<Sum>b \<in> ?B0. f (b(t := \<not> b t))) = (\<Sum>b \<in> ?B0. f (b(t := True)))"
      by (rule sum.cong) auto
    also have "... = (\<Sum>b \<in> ?B1. f b)"
      by (rule sum.reindex_bij_betw[OF basis_set_split_bit[OF assms]])
    finally show ?thesis .
  qed
  have s1: "(\<Sum>b \<in> ?B1. f (b(t := \<not> b t))) = (\<Sum>b \<in> ?B0. f b)"
  proof -
    have inv: "bij_betw (\<lambda>b. b(t := False)) ?B1 ?B0"
    proof (rule bij_betwI[of _ _ _ "\<lambda>b. b(t := True)"])
      show "(\<lambda>b. b(t := False)) \<in> ?B1 \<rightarrow> ?B0" using assms by auto
      show "(\<lambda>b. b(t := True)) \<in> ?B0 \<rightarrow> ?B1" using assms by auto
      fix b assume "b \<in> ?B1" then show "b(t := False, t := True) = b" by (intro ext) auto
    next
      fix b assume "b \<in> ?B0" then show "b(t := True, t := False) = b" by (intro ext) auto
    qed
    have "(\<Sum>b \<in> ?B1. f (b(t := \<not> b t))) = (\<Sum>b \<in> ?B1. f (b(t := False)))"
      by (rule sum.cong) auto
    also have "... = (\<Sum>b \<in> ?B0. f b)"
      by (rule sum.reindex_bij_betw[OF inv])
    finally show ?thesis .
  qed
  show ?thesis
    using sum.union_disjoint[OF part(3,4,2), folded part(1), of "\<lambda>b. f (b(t := \<not> b t))"]
          sum.union_disjoint[OF part(3,4,2), folded part(1), of f]
          s0 s1
    by (simp add: add.commute)
qed

type_synonym qstate = "(nat \<Rightarrow> bool) \<Rightarrow> complex"

definition ket :: "(nat \<Rightarrow> bool) \<Rightarrow> qstate" where
  "ket b0 b = (if b = b0 then 1 else 0)"

definition qstate_on :: "nat \<Rightarrow> qstate \<Rightarrow> bool" where
  "qstate_on n \<psi> \<longleftrightarrow> (\<forall>b. b \<notin> basis_set n \<longrightarrow> \<psi> b = 0)"

lemma qstate_on_ket[simp]: "b0 \<in> basis_set n \<Longrightarrow> qstate_on n (ket b0)"
  by (auto simp: qstate_on_def ket_def)

fun apply_gate :: "circ_gate \<Rightarrow> qstate \<Rightarrow> qstate" where
  "apply_gate (GX t) \<psi> b = \<psi> (b(t := \<not> b t))"
| "apply_gate (GZ t) \<psi> b = (if b t then - \<psi> b else \<psi> b)"
| "apply_gate (GH t) \<psi> b =
     (if b t then (\<psi> (b(t := False)) - \<psi> (b(t := True))) / complex_of_real (sqrt 2)
      else (\<psi> (b(t := False)) + \<psi> (b(t := True))) / complex_of_real (sqrt 2))"
| "apply_gate (GS t) \<psi> b = (if b t then \<i> * \<psi> b else \<psi> b)"
| "apply_gate (GSdg t) \<psi> b = (if b t then - \<i> * \<psi> b else \<psi> b)"
| "apply_gate (GT t) \<psi> b = (if b t then exp (\<i> * complex_of_real (pi / 4)) * \<psi> b else \<psi> b)"
| "apply_gate (GTdg t) \<psi> b = (if b t then exp (- (\<i> * complex_of_real (pi / 4))) * \<psi> b else \<psi> b)"
| "apply_gate (GCX c t) \<psi> b = (if b c then \<psi> (b(t := \<not> b t)) else \<psi> b)"
| "apply_gate (GCH c t) \<psi> b =
     (if b c then
        (if b t then (\<psi> (b(t := False)) - \<psi> (b(t := True))) / complex_of_real (sqrt 2)
         else (\<psi> (b(t := False)) + \<psi> (b(t := True))) / complex_of_real (sqrt 2))
      else \<psi> b)"
| "apply_gate (GCCX c1 c2 t) \<psi> b = (if b c1 \<and> b c2 then \<psi> (b(t := \<not> b t)) else \<psi> b)"
| "apply_gate (GRy r t) \<psi> b =
     (let \<theta> = of_rat r / 2 :: real
      in if b t then complex_of_real (sin \<theta>) * \<psi> (b(t := False)) +
                      complex_of_real (cos \<theta>) * \<psi> (b(t := True))
         else complex_of_real (cos \<theta>) * \<psi> (b(t := False)) -
              complex_of_real (sin \<theta>) * \<psi> (b(t := True)))"
| "apply_gate (GRz r t) \<psi> b =
     (let \<theta> = of_rat r / 2 :: real
      in if b t then exp (\<i> * complex_of_real \<theta>) * \<psi> b
         else exp (- (\<i> * complex_of_real \<theta>)) * \<psi> b)"

primrec apply_gates :: "circ_gate list \<Rightarrow> qstate \<Rightarrow> qstate" where
  "apply_gates [] \<psi> = \<psi>"
| "apply_gates (g # gs) \<psi> = apply_gates gs (apply_gate g \<psi>)"

lemma apply_gates_append[simp]:
  "apply_gates (gs1 @ gs2) \<psi> = apply_gates gs2 (apply_gates gs1 \<psi>)"
  by (induction gs1 arbitrary: \<psi>) simp_all

section \<open>Linearity, Support, Reversibility, and Unitarity\<close>

lemma apply_gate_scale:
  "apply_gate g (\<lambda>b. c * \<psi> b) b = c * apply_gate g \<psi> b"
  by (cases g) (auto simp: Let_def ring_distribs diff_divide_distrib add_divide_distrib)

lemma apply_gate_add:
  "apply_gate g (\<lambda>b. \<psi>1 b + \<psi>2 b) b = apply_gate g \<psi>1 b + apply_gate g \<psi>2 b"
  by (cases g) (auto simp: Let_def algebra_simps add_divide_distrib diff_divide_distrib)

lemma apply_gate_zero[simp]:
  "apply_gate g (\<lambda>_. 0) = (\<lambda>_. 0)"
  by (intro ext) (cases g; simp add: Let_def)

lemma apply_gate_sum:
  "apply_gate g (\<lambda>b. \<Sum>x \<in> S. f x b) b = (\<Sum>x \<in> S. apply_gate g (f x) b)"
  by (induction S rule: infinite_finite_induct) (simp_all add: apply_gate_add)

lemma apply_gates_scale:
  "apply_gates gs (\<lambda>b. c * \<psi> b) = (\<lambda>b. c * apply_gates gs \<psi> b)"
  by (induction gs arbitrary: \<psi>) (simp_all add: apply_gate_scale[abs_def])

lemma apply_gates_add:
  "apply_gates gs (\<lambda>b. \<psi>1 b + \<psi>2 b) = (\<lambda>b. apply_gates gs \<psi>1 b + apply_gates gs \<psi>2 b)"
  by (induction gs arbitrary: \<psi>1 \<psi>2) (simp_all add: apply_gate_add[abs_def])

lemma apply_gates_sum:
  "apply_gates gs (\<lambda>b. \<Sum>x \<in> S. f x b) = (\<lambda>b. \<Sum>x \<in> S. apply_gates gs (f x) b)"
  by (induction gs arbitrary: f) (simp_all add: apply_gate_sum[abs_def])

lemma basis_set_upd_notin:
  "t < n \<Longrightarrow> b \<notin> basis_set n \<Longrightarrow> b(t := v) \<notin> basis_set n"
  by (auto simp: basis_set_def fun_upd_def)

lemma apply_gate_preserves_qstate_on:
  assumes "wf_circ_gate n g" and "qstate_on n \<psi>"
  shows "qstate_on n (apply_gate g \<psi>)"
  using assms
  unfolding qstate_on_def wf_circ_gate_def
  by (cases g) (auto simp: Let_def basis_set_upd_notin)

lemma apply_gates_preserves_qstate_on:
  assumes "\<forall>g \<in> set gs. wf_circ_gate n g" and "qstate_on n \<psi>"
  shows "qstate_on n (apply_gates gs \<psi>)"
  using assms
  by (induction gs arbitrary: \<psi>) (auto intro: apply_gate_preserves_qstate_on)

lemma apply_gate_inverse:
  assumes "distinct (gate_wires g)"
  shows "apply_gate (inverse_gate g) (apply_gate g \<psi>) = \<psi>"
proof (intro ext)
  fix b
  have sqrt2_sq: "(complex_of_real (sqrt 2)) * (complex_of_real (sqrt 2)) = 2"
    by (simp flip: of_real_mult)
  show "apply_gate (inverse_gate g) (apply_gate g \<psi>) b = \<psi> b"
  proof (cases g)
    case (GX t)
    then show ?thesis by (simp add: fun_upd_idem)
  next
    case (GZ t)
    then show ?thesis by simp
  next
    case (GH t)
    have eq: "b(t := b t) = b" by auto
    show ?thesis
    proof (cases "b t")
      case True
      have bt_eq: "b(t := True) = b" using True by (intro ext) auto
      have "(((\<psi> (b(t := False)) + \<psi> b) / complex_of_real (sqrt 2)) -
             ((\<psi> (b(t := False)) - \<psi> b) / complex_of_real (sqrt 2))) /
            complex_of_real (sqrt 2) = \<psi> b"
        using sqrt2_sq by (simp add: field_simps)
      then show ?thesis using GH True bt_eq by simp
    next
      case False
      have bf_eq: "b(t := False) = b" using False by (intro ext) auto
      have "(((\<psi> b + \<psi> (b(t := True))) / complex_of_real (sqrt 2)) +
             ((\<psi> b - \<psi> (b(t := True))) / complex_of_real (sqrt 2))) /
            complex_of_real (sqrt 2) = \<psi> b"
        using sqrt2_sq by (simp add: field_simps)
      then show ?thesis using GH False bf_eq by simp
    qed
  next
    case (GS t)
    then show ?thesis by simp
  next
    case (GSdg t)
    then show ?thesis by simp
  next
    case (GT t)
    then show ?thesis by (simp flip: exp_add)
  next
    case (GTdg t)
    then show ?thesis by (simp flip: exp_add)
  next
    case (GCX c t)
    with assms have ne: "c \<noteq> t" by simp
    show ?thesis using GCX ne by (simp add: fun_upd_idem)
  next
    case (GCH c t)
    with assms have ne: "c \<noteq> t" by simp
    have eq: "b(t := b t) = b" by auto
    show ?thesis
    proof (cases "b c")
      case False
      then show ?thesis using GCH by simp
    next
      case True
      show ?thesis
      proof (cases "b t")
        case bt: True
        have bt_eq: "b(t := True) = b" using bt by (intro ext) auto
        have "(((\<psi> (b(t := False)) + \<psi> b) / complex_of_real (sqrt 2)) -
               ((\<psi> (b(t := False)) - \<psi> b) / complex_of_real (sqrt 2))) /
              complex_of_real (sqrt 2) = \<psi> b"
          using sqrt2_sq by (simp add: field_simps)
        then show ?thesis using GCH ne True bt bt_eq by simp
      next
        case bt: False
        have bf_eq: "b(t := False) = b" using bt by (intro ext) auto
        have "(((\<psi> b + \<psi> (b(t := True))) / complex_of_real (sqrt 2)) +
               ((\<psi> b - \<psi> (b(t := True))) / complex_of_real (sqrt 2))) /
              complex_of_real (sqrt 2) = \<psi> b"
          using sqrt2_sq by (simp add: field_simps)
        then show ?thesis using GCH ne True bt bf_eq by simp
      qed
    qed
  next
    case (GCCX c1 c2 t)
    with assms have ne: "c1 \<noteq> t" "c2 \<noteq> t" by simp_all
    show ?thesis using GCCX ne by (simp add: fun_upd_idem)
  next
    case (GRy r t)
    let ?\<theta> = "of_rat r / 2 :: real"
    have trig: "sin ?\<theta> * sin ?\<theta> + cos ?\<theta> * cos ?\<theta> = 1"
      by (metis power2_eq_square sin_cos_squared_add)
    have eq: "b(t := b t) = b" by auto
    have neg: "- (of_rat r) / 2 = - ?\<theta>" by simp
    have trig_c: "complex_of_real (cos ?\<theta>) * complex_of_real (cos ?\<theta>) +
                  complex_of_real (sin ?\<theta>) * complex_of_real (sin ?\<theta>) = 1"
      using trig by (intro complex_eqI) simp_all
    show ?thesis
    proof (cases "b t")
      case True
      have bt_eq: "b(t := True) = b" using True by (intro ext) auto
      have "apply_gate (inverse_gate (GRy r t)) (apply_gate (GRy r t) \<psi>) b =
            \<psi> b * (complex_of_real (cos ?\<theta>) * complex_of_real (cos ?\<theta>) +
                   complex_of_real (sin ?\<theta>) * complex_of_real (sin ?\<theta>))"
        using True bt_eq by (simp add: Let_def of_rat_minus sin_minus cos_minus algebra_simps)
      also have "... = \<psi> b" using trig_c by simp
      finally show ?thesis using GRy by simp
    next
      case False
      have bf_eq: "b(t := False) = b" using False by (intro ext) auto
      have "apply_gate (inverse_gate (GRy r t)) (apply_gate (GRy r t) \<psi>) b =
            \<psi> b * (complex_of_real (cos ?\<theta>) * complex_of_real (cos ?\<theta>) +
                   complex_of_real (sin ?\<theta>) * complex_of_real (sin ?\<theta>))"
        using False bf_eq by (simp add: Let_def of_rat_minus sin_minus cos_minus algebra_simps)
      also have "... = \<psi> b" using trig_c by simp
      finally show ?thesis using GRy by simp
    qed
  next
    case (GRz r t)
    then show ?thesis by (simp add: Let_def of_rat_minus flip: exp_add)
  qed
qed

lemma apply_gates_inverse:
  assumes "\<forall>g \<in> set gs. distinct (gate_wires g)"
  shows "apply_gates (rev_gate_list gs) (apply_gates gs \<psi>) = \<psi>"
  using assms
  by (induction gs arbitrary: \<psi>) (simp_all add: apply_gate_inverse)

lemma cmod_exp_imag: "cmod (exp (\<i> * complex_of_real x)) = 1"
  by (simp add: norm_exp_eq_Re)

lemma cmod_exp_neg_imag: "cmod (exp (- (\<i> * complex_of_real x))) = 1"
  by (simp add: norm_exp_eq_Re)

lemma cmod_sq_eq: "(cmod z)\<^sup>2 = (Re z)\<^sup>2 + (Im z)\<^sup>2"
  by (simp add: cmod_def)

lemma hadamard_pair_norm_sq:
  "(cmod ((a + b) / complex_of_real (sqrt 2)))\<^sup>2 +
   (cmod ((a - b) / complex_of_real (sqrt 2)))\<^sup>2 =
   (cmod a)\<^sup>2 + (cmod b)\<^sup>2"
proof -
  have s: "(cmod (complex_of_real (sqrt 2)))\<^sup>2 = 2" by simp
  have par: "(cmod (a + b))\<^sup>2 + (cmod (a - b))\<^sup>2 = 2 * ((cmod a)\<^sup>2 + (cmod b)\<^sup>2)"
    by (simp only: cmod_sq_eq) (simp add: power2_eq_square algebra_simps)
  show ?thesis
    using s par by (simp add: norm_divide power_divide)
qed

lemma rotation_pair_norm_sq:
  fixes \<theta> :: real and a b :: complex
  shows "(cmod (complex_of_real (cos \<theta>) * a - complex_of_real (sin \<theta>) * b))\<^sup>2 +
         (cmod (complex_of_real (sin \<theta>) * a + complex_of_real (cos \<theta>) * b))\<^sup>2 =
         (cmod a)\<^sup>2 + (cmod b)\<^sup>2"
proof -
  have trig: "(cos \<theta>)\<^sup>2 + (sin \<theta>)\<^sup>2 = 1"
    using sin_cos_squared_add[of \<theta>] by (simp add: add.commute)
  have fac: "\<And>x :: real. x * (cos \<theta>)\<^sup>2 + x * (sin \<theta>)\<^sup>2 = x"
    by (simp flip: distrib_left add: trig)
  have lhs: "(cmod (complex_of_real (cos \<theta>) * a - complex_of_real (sin \<theta>) * b))\<^sup>2 +
             (cmod (complex_of_real (sin \<theta>) * a + complex_of_real (cos \<theta>) * b))\<^sup>2 =
             ((Re a)\<^sup>2 * (cos \<theta>)\<^sup>2 + (Re a)\<^sup>2 * (sin \<theta>)\<^sup>2) +
             ((Im a)\<^sup>2 * (cos \<theta>)\<^sup>2 + (Im a)\<^sup>2 * (sin \<theta>)\<^sup>2) +
             ((Re b)\<^sup>2 * (cos \<theta>)\<^sup>2 + (Re b)\<^sup>2 * (sin \<theta>)\<^sup>2) +
             ((Im b)\<^sup>2 * (cos \<theta>)\<^sup>2 + (Im b)\<^sup>2 * (sin \<theta>)\<^sup>2)"
    by (simp only: cmod_sq_eq) (simp add: power2_eq_square algebra_simps)
  show ?thesis
    using lhs fac by (simp only: cmod_sq_eq)
qed

lemma pair_norm_sum_eq:
  assumes "t < n"
    and "\<And>b. b \<in> basis_set n \<Longrightarrow> \<not> b t \<Longrightarrow>
           f b + f (b(t := True)) = g b + g (b(t := True))"
  shows "(\<Sum>b \<in> basis_set n. f b) = (\<Sum>b \<in> basis_set n. g b)"
proof -
  let ?B0 = "{b \<in> basis_set n. \<not> b t}"
  let ?B1 = "{b \<in> basis_set n. b t}"
  have part: "basis_set n = ?B0 \<union> ?B1" "?B0 \<inter> ?B1 = {}" "finite ?B0" "finite ?B1" by auto
  have f1: "(\<Sum>b \<in> ?B1. f b) = (\<Sum>b \<in> ?B0. f (b(t := True)))"
    by (rule sum.reindex_bij_betw[OF basis_set_split_bit[OF assms(1)], symmetric])
  have g1: "(\<Sum>b \<in> ?B1. g b) = (\<Sum>b \<in> ?B0. g (b(t := True)))"
    by (rule sum.reindex_bij_betw[OF basis_set_split_bit[OF assms(1)], symmetric])
  have "(\<Sum>b \<in> basis_set n. f b) = (\<Sum>b \<in> ?B0. f b + f (b(t := True)))"
    using sum.union_disjoint[OF part(3,4,2), folded part(1), of f] f1
    by (simp add: sum.distrib)
  also have "... = (\<Sum>b \<in> ?B0. g b + g (b(t := True)))"
    by (rule sum.cong[OF refl]) (use assms(2) in auto)
  also have "... = (\<Sum>b \<in> basis_set n. g b)"
    using sum.union_disjoint[OF part(3,4,2), folded part(1), of g] g1
    by (simp add: sum.distrib)
  finally show ?thesis .
qed

lemma apply_gate_norm_pres:
  assumes "wf_circ_gate n g"
  shows "(\<Sum>b \<in> basis_set n. (cmod (apply_gate g \<psi> b))\<^sup>2) =
         (\<Sum>b \<in> basis_set n. (cmod (\<psi> b))\<^sup>2)"
proof (cases g)
  case (GX t)
  with assms have t: "t < n" by (simp add: wf_circ_gate_def)
  show ?thesis using GX basis_set_flip_sum[OF t, of "\<lambda>b. (cmod (\<psi> b))\<^sup>2"] by simp
next
  case (GZ t)
  then show ?thesis
    by (intro sum.cong[OF refl]) (simp cong: if_cong)
next
  case (GH t)
  with assms have t: "t < n" by (simp add: wf_circ_gate_def)
  show ?thesis
    unfolding GH
  proof (rule pair_norm_sum_eq[OF t])
    fix b assume "b \<in> basis_set n" and bt: "\<not> b t"
    have b0: "b(t := False) = b" using bt by (intro ext) auto
    show "(cmod (apply_gate (GH t) \<psi> b))\<^sup>2 + (cmod (apply_gate (GH t) \<psi> (b(t := True))))\<^sup>2 =
          (cmod (\<psi> b))\<^sup>2 + (cmod (\<psi> (b(t := True))))\<^sup>2"
      using bt b0 hadamard_pair_norm_sq[of "\<psi> b" "\<psi> (b(t := True))"] by simp
  qed
next
  case (GS t)
  then show ?thesis
    by (intro sum.cong[OF refl]) (simp add: norm_mult cong: if_cong)
next
  case (GSdg t)
  then show ?thesis
    by (intro sum.cong[OF refl]) (simp add: norm_mult cong: if_cong)
next
  case (GT t)
  then show ?thesis
    by (intro sum.cong[OF refl]) (simp add: norm_mult cmod_exp_imag cong: if_cong)
next
  case (GTdg t)
  then show ?thesis
    by (intro sum.cong[OF refl]) (simp add: norm_mult cmod_exp_neg_imag cong: if_cong)
next
  case (GCX c t)
  with assms have t: "t < n" and ne: "c \<noteq> t" by (simp_all add: wf_circ_gate_def)
  show ?thesis
    unfolding GCX
  proof (rule pair_norm_sum_eq[OF t])
    fix b assume "b \<in> basis_set n" and bt: "\<not> b t"
    show "(cmod (apply_gate (GCX c t) \<psi> b))\<^sup>2 + (cmod (apply_gate (GCX c t) \<psi> (b(t := True))))\<^sup>2 =
          (cmod (\<psi> b))\<^sup>2 + (cmod (\<psi> (b(t := True))))\<^sup>2"
      using bt ne by (cases "b c") (auto simp: fun_upd_idem)
  qed
next
  case (GCH c t)
  with assms have t: "t < n" and ne: "c \<noteq> t" by (simp_all add: wf_circ_gate_def)
  show ?thesis
    unfolding GCH
  proof (rule pair_norm_sum_eq[OF t])
    fix b assume "b \<in> basis_set n" and bt: "\<not> b t"
    have b0: "b(t := False) = b" using bt by (intro ext) auto
    show "(cmod (apply_gate (GCH c t) \<psi> b))\<^sup>2 + (cmod (apply_gate (GCH c t) \<psi> (b(t := True))))\<^sup>2 =
          (cmod (\<psi> b))\<^sup>2 + (cmod (\<psi> (b(t := True))))\<^sup>2"
      using bt ne b0 hadamard_pair_norm_sq[of "\<psi> b" "\<psi> (b(t := True))"] by (cases "b c") auto
  qed
next
  case (GCCX c1 c2 t)
  with assms have t: "t < n" and ne: "c1 \<noteq> t" "c2 \<noteq> t" by (simp_all add: wf_circ_gate_def)
  show ?thesis
    unfolding GCCX
  proof (rule pair_norm_sum_eq[OF t])
    fix b assume "b \<in> basis_set n" and bt: "\<not> b t"
    show "(cmod (apply_gate (GCCX c1 c2 t) \<psi> b))\<^sup>2 + (cmod (apply_gate (GCCX c1 c2 t) \<psi> (b(t := True))))\<^sup>2 =
          (cmod (\<psi> b))\<^sup>2 + (cmod (\<psi> (b(t := True))))\<^sup>2"
      using bt ne by (cases "b c1 \<and> b c2") (auto simp: fun_upd_idem)
  qed
next
  case (GRy r t)
  with assms have t: "t < n" by (simp add: wf_circ_gate_def)
  show ?thesis
    unfolding GRy
  proof (rule pair_norm_sum_eq[OF t])
    fix b assume "b \<in> basis_set n" and bt: "\<not> b t"
    have b0: "b(t := False) = b" using bt by (intro ext) auto
    show "(cmod (apply_gate (GRy r t) \<psi> b))\<^sup>2 + (cmod (apply_gate (GRy r t) \<psi> (b(t := True))))\<^sup>2 =
          (cmod (\<psi> b))\<^sup>2 + (cmod (\<psi> (b(t := True))))\<^sup>2"
      using bt b0 rotation_pair_norm_sq[of "of_rat r / 2" "\<psi> b" "\<psi> (b(t := True))"]
      by (simp add: Let_def)
  qed
next
  case (GRz r t)
  then show ?thesis
    by (intro sum.cong[OF refl]) (simp add: Let_def norm_mult cmod_exp_imag cmod_exp_neg_imag cong: if_cong)
qed

lemma apply_gates_norm_pres:
  assumes "\<forall>g \<in> set gs. wf_circ_gate n g"
  shows "(\<Sum>b \<in> basis_set n. (cmod (apply_gates gs \<psi> b))\<^sup>2) =
         (\<Sum>b \<in> basis_set n. (cmod (\<psi> b))\<^sup>2)"
  using assms
  by (induction gs arbitrary: \<psi>) (simp_all add: apply_gate_norm_pres)

definition gate_is_unitary :: "nat \<Rightarrow> circ_gate \<Rightarrow> bool" where
  "gate_is_unitary n g \<longleftrightarrow>
     (\<forall>\<psi>. apply_gate (inverse_gate g) (apply_gate g \<psi>) = \<psi> \<and>
          apply_gate g (apply_gate (inverse_gate g) \<psi>) = \<psi> \<and>
          (\<Sum>b \<in> basis_set n. (cmod (apply_gate g \<psi> b))\<^sup>2) = (\<Sum>b \<in> basis_set n. (cmod (\<psi> b))\<^sup>2))"

lemma wf_circ_gate_is_unitary:
  assumes "wf_circ_gate n g"
  shows "gate_is_unitary n g"
  unfolding gate_is_unitary_def
  using apply_gate_inverse[of g] apply_gate_inverse[of "inverse_gate g"]
    apply_gate_norm_pres[OF assms] assms
  by (simp add: wf_circ_gate_def)

section \<open>Action of Reversible Gates on Basis Kets\<close>

lemma apply_gate_GX_ket[simp]:
  "apply_gate (GX t) (ket b) = ket (b(t := \<not> b t))"
  by (intro ext) (auto simp: ket_def fun_upd_def)

lemma apply_gate_GCX_ket[simp]:
  "c \<noteq> t \<Longrightarrow> apply_gate (GCX c t) (ket b) = ket (if b c then b(t := \<not> b t) else b)"
  by (intro ext) (auto simp: ket_def fun_upd_def)

lemma apply_gate_GCCX_ket[simp]:
  "c1 \<noteq> t \<Longrightarrow> c2 \<noteq> t \<Longrightarrow>
   apply_gate (GCCX c1 c2 t) (ket b) = ket (if b c1 \<and> b c2 then b(t := \<not> b t) else b)"
  by (intro ext) (auto simp: ket_def fun_upd_def)

lemma apply_gate_GH_ket:
  "apply_gate (GH t) (ket b) =
     (\<lambda>b'. (1 / complex_of_real (sqrt 2)) *
           (ket (b(t := False)) b' + (if b t then -1 else 1) * ket (b(t := True)) b'))"
proof (intro ext)
  fix b'
  have h1: "b'(t := False) = b \<longleftrightarrow> b' = b(t := False) \<and> \<not> b t"
    if "\<not> b' t" for b' using that by (auto simp: fun_eq_iff)
  show "apply_gate (GH t) (ket b) b' =
        (1 / complex_of_real (sqrt 2)) *
        (ket (b(t := False)) b' + (if b t then -1 else 1) * ket (b(t := True)) b')"
    by (cases "b' t"; cases "b t")
       (simp_all add: ket_def, (auto simp: fun_eq_iff; metis)+)
qed

lemma apply_gate_GH_ket_false:
  assumes "\<not> b t"
  shows "apply_gate (GH t) (ket b) =
         (\<lambda>b'. (1 / complex_of_real (sqrt 2)) * (ket b b' + ket (b(t := True)) b'))"
proof -
  have b0: "b(t := False) = b" using assms by (intro ext) auto
  show ?thesis using b0 assms by (simp add: apply_gate_GH_ket)
qed

section \<open>Born-Rule Marginal Output Distribution\<close>

definition circ_prob :: "circ_prog \<Rightarrow> int \<Rightarrow> ennreal" where
  "circ_prob cp z =
     (let \<psi> = apply_gates (cp_gates cp) (ket (\<lambda>_. False));
          ms = cp_measured cp
      in ennreal (\<Sum>b \<in> {b \<in> basis_set (cp_qubits cp). read_bits_int b ms = z}. (cmod (\<psi> b))\<^sup>2))"

definition circ_out_law :: "circ_prog \<Rightarrow> real_err measure" where
  "circ_out_law cp =
     distr (density (count_space UNIV) (circ_prob cp)) real_err_M (\<lambda>z. Some (of_int z))"

lemma circ_prob_sum_one:
  assumes "wf_circ_prog cp"
  shows "(\<integral>\<^sup>+ z. circ_prob cp z \<partial>count_space UNIV) = 1"
proof -
  let ?n = "cp_qubits cp"
  let ?ms = "cp_measured cp"
  let ?\<psi> = "apply_gates (cp_gates cp) (ket (\<lambda>_. False))"
  let ?vals = "(\<lambda>b. read_bits_int b ?ms) ` basis_set ?n"
  have fin_v: "finite ?vals" by simp
  have norm1: "(\<Sum>b \<in> basis_set ?n. (cmod (?\<psi> b))\<^sup>2) = 1"
  proof -
    have gwf: "\<forall>g \<in> set (cp_gates cp). wf_circ_gate ?n g"
      using assms by (simp add: wf_circ_prog_def)
    have "(\<Sum>b \<in> basis_set ?n. (cmod (?\<psi> b))\<^sup>2) = (\<Sum>b \<in> basis_set ?n. (cmod (ket (\<lambda>_. False) b))\<^sup>2)"
      by (rule apply_gates_norm_pres[OF gwf])
    also have "... = (\<Sum>b \<in> basis_set ?n. if b = (\<lambda>_. False) then 1 else 0)"
      by (intro sum.cong[OF refl]) (simp add: ket_def)
    also have "... = 1"
      by (simp add: sum.delta)
    finally show ?thesis .
  qed
  have zero_out: "\<And>z. z \<notin> ?vals \<Longrightarrow> circ_prob cp z = 0"
  proof -
    fix z assume hz: "z \<notin> ?vals"
    have emp: "{b \<in> basis_set ?n. read_bits_int b ?ms = z} = {}"
      using hz by auto
    show "circ_prob cp z = 0"
      by (simp add: circ_prob_def Let_def emp)
  qed
  have "(\<integral>\<^sup>+ z. circ_prob cp z \<partial>count_space UNIV) = (\<Sum>z \<in> ?vals. circ_prob cp z)"
    using zero_out fin_v by (subst nn_integral_count_space') auto
  also have "... = ennreal (\<Sum>z \<in> ?vals. \<Sum>b \<in> {b \<in> basis_set ?n. read_bits_int b ?ms = z}. (cmod (?\<psi> b))\<^sup>2)"
    by (simp add: circ_prob_def Let_def sum_ennreal sum_nonneg)
  also have "... = ennreal (\<Sum>b \<in> basis_set ?n. (cmod (?\<psi> b))\<^sup>2)"
    by (rule arg_cong[of _ _ ennreal])
       (rule sum.group[OF finite_basis_set fin_v, where g="\<lambda>b. read_bits_int b ?ms", OF subset_refl])
  also have "... = 1"
    using norm1 by simp
  finally show ?thesis .
qed

lemma is_err_law_circ_out_law:
  assumes "wf_circ_prog cp"
  shows "is_err_law (circ_out_law cp)"
proof -
  let ?M = "density (count_space UNIV) (circ_prob cp)"
  have meas_f: "(\<lambda>z :: int. Some (of_int z :: real)) \<in> measurable (count_space UNIV) real_err_M"
    by (rule measurableI) simp_all
  have ps: "prob_space ?M"
  proof (rule prob_spaceI)
    show "emeasure ?M (space ?M) = 1"
      using circ_prob_sum_one[OF assms]
      by (simp add: emeasure_density)
  qed
  have "prob_space (circ_out_law cp)"
    unfolding circ_out_law_def
    by (rule prob_space.prob_space_distr[OF ps]) (simp add: meas_f)
  then show ?thesis
    by (simp add: is_err_law_def circ_out_law_def)
qed

lemma circ_out_law_eq_distr_int:
  assumes "wf_circ_prog cp"
    and "wf_table \<Sigma>"
    and "AE \<omega> in P_table \<Sigma>. \<exists>z. f \<omega> = Some z"
    and fm: "(\<lambda>\<omega>. map_option of_int (f \<omega>)) \<in> measurable (P_table \<Sigma>) real_err_M"
    and prob_eq: "\<And>z :: int. emeasure (P_table \<Sigma>) {\<omega>. f \<omega> = Some z} = circ_prob cp z"
  shows "circ_out_law cp = distr (P_table \<Sigma>) real_err_M (\<lambda>\<omega>. map_option of_int (f \<omega>))"
proof -
  let ?g = "(\<lambda>\<omega>. map_option of_int (f \<omega>))"
  have f_meas: "f \<in> measurable (P_table \<Sigma>) (count_space UNIV)"
  proof -
    have "(\<lambda>\<omega>. to_int_opt (?g \<omega>)) \<in> measurable (P_table \<Sigma>) (count_space UNIV)"
      by (rule measurable_comp[OF fm measurable_to_int_opt, unfolded comp_def])
    moreover have "(\<lambda>\<omega>. to_int_opt (?g \<omega>)) = f"
      by (intro ext) (rename_tac x, case_tac "f x", simp_all)
    ultimately show ?thesis by simp
  qed
  have g_eq: "?g = (\<lambda>r. map_option of_int r) \<circ> f" by auto
  have d_eq: "distr (P_table \<Sigma>) (count_space UNIV) f =
              distr (density (count_space UNIV) (circ_prob cp)) (count_space UNIV) Some"
  proof (rule measure_eqI)
    show "sets (distr (P_table \<Sigma>) (count_space UNIV) f) =
          sets (distr (density (count_space UNIV) (circ_prob cp)) (count_space UNIV) Some)"
      by simp
  next
    fix A :: "int option set"
    let ?Az = "{z :: int. Some z \<in> A}"
    have lhs: "emeasure (distr (P_table \<Sigma>) (count_space UNIV) f) A =
               emeasure (P_table \<Sigma>) (f -` A)"
      using measurable_sets[OF f_meas, of A] space_P_table[OF assms(2)]
      by (simp add: emeasure_distr[OF f_meas])
    have m_none: "{\<omega>. f \<omega> = None} \<in> sets (P_table \<Sigma>)"
      using measurable_sets[OF f_meas, of "{None}"] space_P_table[OF assms(2)]
      by (auto simp: vimage_def)
    have null_none: "emeasure (P_table \<Sigma>) {\<omega>. f \<omega> = None} = 0"
    proof -
      have "AE \<omega> in P_table \<Sigma>. \<omega> \<notin> {\<omega>. f \<omega> = None}"
        using assms(3) by (rule AE_mp) auto
      then show ?thesis
        using AE_iff_null_sets[OF m_none] by (simp add: null_sets_def)
    qed
    have split_A: "f -` A = (\<Union>z \<in> ?Az. {\<omega>. f \<omega> = Some z}) \<union> (if None \<in> A then {\<omega>. f \<omega> = None} else {})"
    proof (intro set_eqI iffI)
      fix \<omega> assume "\<omega> \<in> f -` A"
      then show "\<omega> \<in> (\<Union>z \<in> ?Az. {\<omega>. f \<omega> = Some z}) \<union> (if None \<in> A then {\<omega>. f \<omega> = None} else {})"
        by (cases "f \<omega>") auto
    qed (auto split: if_splits)
    have disj: "(\<Union>z \<in> ?Az. {\<omega>. f \<omega> = Some z}) \<inter> (if None \<in> A then {\<omega>. f \<omega> = None} else {}) = {}"
      by auto
    have m_z: "{\<omega>. f \<omega> = Some z} \<in> sets (P_table \<Sigma>)" for z
      using measurable_sets[OF f_meas, of "{Some z}"] space_P_table[OF assms(2)]
      by (auto simp: vimage_def)
    have m_n: "(if None \<in> A then {\<omega>. f \<omega> = None} else {}) \<in> sets (P_table \<Sigma>)"
      using measurable_sets[OF f_meas, of "{None}"] space_P_table[OF assms(2)]
      by (auto simp: vimage_def)
    have m_u: "(\<Union>z \<in> ?Az. {\<omega>. f \<omega> = Some z}) \<in> sets (P_table \<Sigma>)"
      using m_z by (intro sets.countable_UN) auto
    have "emeasure (P_table \<Sigma>) (f -` A) =
          emeasure (P_table \<Sigma>) (\<Union>z \<in> ?Az. {\<omega>. f \<omega> = Some z}) +
          emeasure (P_table \<Sigma>) (if None \<in> A then {\<omega>. f \<omega> = None} else {})"
      using split_A disj m_u m_n by (simp add: plus_emeasure)
    also have "... = emeasure (P_table \<Sigma>) (\<Union>z \<in> ?Az. {\<omega>. f \<omega> = Some z})"
      using null_none by simp
    also have "... = (\<integral>\<^sup>+ z. emeasure (P_table \<Sigma>) {\<omega>. f \<omega> = Some z} \<partial>count_space ?Az)"
    proof (rule emeasure_UN_countable)
      show "\<And>z. z \<in> ?Az \<Longrightarrow> {\<omega>. f \<omega> = Some z} \<in> sets (P_table \<Sigma>)" using m_z by simp
      show "countable ?Az" by simp
      show "disjoint_family_on (\<lambda>z. {\<omega>. f \<omega> = Some z}) ?Az"
        by (auto simp: disjoint_family_on_def)
    qed
    also have "... = (\<integral>\<^sup>+ z. circ_prob cp z \<partial>count_space ?Az)"
      by (rule nn_integral_cong) (simp add: prob_eq)
    also have "... = emeasure (density (count_space UNIV) (circ_prob cp)) ?Az"
      by (simp add: emeasure_density nn_integral_restrict_space[symmetric] restrict_count_space)
    also have "... = emeasure (distr (density (count_space UNIV) (circ_prob cp)) (count_space UNIV) Some) A"
      by (simp add: emeasure_distr vimage_def)
    finally show "emeasure (distr (P_table \<Sigma>) (count_space UNIV) f) A =
                  emeasure (distr (density (count_space UNIV) (circ_prob cp)) (count_space UNIV) Some) A"
      using lhs by simp
  qed
  have "distr (P_table \<Sigma>) real_err_M ?g =
        distr (distr (P_table \<Sigma>) (count_space UNIV) f) real_err_M (map_option of_int)"
    using distr_distr[OF measurable_map_option_of_int f_meas] g_eq by (simp add: comp_def)
  also have "... = distr (distr (density (count_space UNIV) (circ_prob cp)) (count_space UNIV) Some)
                         real_err_M (map_option of_int)"
    using d_eq by simp
  also have "... = circ_out_law cp"
    unfolding circ_out_law_def
    by (subst distr_distr) (auto simp: comp_def measurable_map_option_of_int)
  finally show ?thesis ..
qed

end
