theory CircuitLoweringProofs
  imports CircuitLowering
begin

section \<open>Uniform Power-of-Two Integer Range Law Environments\<close>

text \<open>
  Extends \<open>wf_int_range_law_env\<close> with the exact uniformity requirement on
  power-of-two integer ranges \<open>{lo..<hi}\<close> (\<open>hi - lo = 2 ^ k\<close>) needed for
  exact Hadamard-plus-adder state preparation.
\<close>

definition uniform_int_range_law :: "int \<Rightarrow> int \<Rightarrow> real measure" where
  "uniform_int_range_law lo hi = distr (measure_pmf (pmf_of_set {lo..<hi})) borel of_int"

definition wf_uniform_pow2_law_env :: "law_env \<Rightarrow> bool" where
  "wf_uniform_pow2_law_env L \<longleftrightarrow>
     wf_int_range_law_env L \<and>
     (\<forall>lo hi :: int. \<forall>k :: nat. hi - lo = 2 ^ k \<longrightarrow>
        L (range_law_key lo hi) = uniform_int_range_law lo hi)"

lemma card_int_range_pow2:
  assumes "hi - lo = (2 :: int) ^ k"
  shows "card {lo..<hi} = 2 ^ k"
  using assms by (simp add: nat_power_eq)

lemma finite_nonempty_int_range_pow2:
  assumes "hi - lo = (2 :: int) ^ k"
  shows "finite {lo..<hi}" and "{lo..<hi} \<noteq> {}"
proof -
  have pos: "(0 :: int) < 2 ^ k" by simp
  have lt: "lo < hi" using assms pos by linarith
  show "finite {lo..<hi}" by simp
  show "{lo..<hi} \<noteq> {}" using lt by simp
qed

lemma embed_uniform_int_range_law:
  assumes "hi - lo = (2 :: int) ^ k"
  shows "embed_real_law (uniform_int_range_law lo hi) =
         distr (measure_pmf (pmf_of_set {lo..<hi})) real_err_M (\<lambda>z. Some (of_int z))"
  unfolding embed_real_law_def uniform_int_range_law_def
  by (subst distr_distr) (auto simp: comp_def measurable_real_err_Some)

lemma is_real_law_uniform_int_range:
  assumes "hi - lo = (2 :: int) ^ k"
  shows "is_real_law (uniform_int_range_law lo hi)"
proof -
  have pos: "(0 :: int) < 2 ^ k" by simp
  have lt: "lo < hi" using assms pos by linarith
  from finite_nonempty_int_range_pow2[OF assms] have fin: "finite {lo..<hi}" and ne: "{lo..<hi} \<noteq> {}" by auto
  have ae: "AE z in measure_pmf (pmf_of_set {lo..<hi}). lo \<le> z \<and> z < hi"
    by (simp add: AE_measure_pmf_iff set_pmf_of_set[OF ne fin])
  show ?thesis
    unfolding uniform_int_range_law_def
    by (rule is_real_law_distr_pmf_of_int(1)[OF ae lt])
qed

lemma emeasure_embed_uniform_singleton:
  assumes "hi - lo = (2 :: int) ^ k"
  shows "emeasure (embed_real_law (uniform_int_range_law lo hi)) {Some (of_int z)} =
         (if lo \<le> z \<and> z < hi then ennreal (1 / 2 ^ k) else 0)"
proof -
  from finite_nonempty_int_range_pow2[OF assms] have fin: "finite {lo..<hi}" and ne: "{lo..<hi} \<noteq> {}" by auto
  have meas: "(\<lambda>w :: int. Some (of_int w :: real)) \<in> measurable (measure_pmf (pmf_of_set {lo..<hi})) real_err_M"
    by (rule measurableI) simp_all
  have pre: "(\<lambda>w :: int. Some (of_int w :: real)) -` {Some (of_int z)} = {z}"
    by (auto simp: of_int_eq_iff)
  have sing_m: "{Some (of_int z :: real)} \<in> sets real_err_M"
    using sets_real_err_M_Some_image[of "{of_int z :: real}"]
    by (simp add: borel_closed finite_imp_closed)
  have "emeasure (embed_real_law (uniform_int_range_law lo hi)) {Some (of_int z)} =
        emeasure (measure_pmf (pmf_of_set {lo..<hi})) {z}"
    unfolding embed_uniform_int_range_law[OF assms]
    by (subst emeasure_distr[OF meas sing_m]) (simp_all add: pre)
  also have "... = ennreal (pmf (pmf_of_set {lo..<hi}) z)"
    by (simp add: emeasure_measure_pmf_finite)
  also have "... = (if lo \<le> z \<and> z < hi then ennreal (1 / 2 ^ k) else 0)"
    using pmf_of_set[OF ne fin] card_int_range_pow2[OF assms]
    by (auto simp: indicator_def)
  finally show ?thesis .
qed

section \<open>Circuit Well-Formedness Preservation\<close>

lemma wf_circ_gate_rev_gate_list:
  "(\<forall>g \<in> set gs. wf_circ_gate n g) \<Longrightarrow> (\<forall>g \<in> set (rev_gate_list gs). wf_circ_gate n g)"
  by (auto simp: rev_gate_list_def)

lemma wf_load_nat_gates:
  "distinct qs \<Longrightarrow> set qs \<subseteq> {..<n} \<Longrightarrow> g \<in> set (load_nat_gates qs k) \<Longrightarrow> wf_circ_gate n g"
  by (induction qs arbitrary: k) (auto simp: wf_circ_gate_def split: if_splits)

lemma wf_load_const_gates:
  "distinct qs \<Longrightarrow> set qs \<subseteq> {..<n} \<Longrightarrow> g \<in> set (load_const_gates qs c) \<Longrightarrow> wf_circ_gate n g"
  by (simp add: load_const_gates_def wf_load_nat_gates)

lemma wf_hadamard_low_gates:
  "set qs \<subseteq> {..<n} \<Longrightarrow> g \<in> set (hadamard_low_gates qs k) \<Longrightarrow> wf_circ_gate n g"
  by (auto simp: hadamard_low_gates_def wf_circ_gate_def dest!: in_set_takeD)

lemma wf_maj_gates:
  "distinct [c, b, a] \<Longrightarrow> c < n \<Longrightarrow> b < n \<Longrightarrow> a < n \<Longrightarrow> g \<in> set (maj_gates c b a) \<Longrightarrow> wf_circ_gate n g"
  by (auto simp: maj_gates_def wf_circ_gate_def)

lemma wf_uma_gates:
  "distinct [c, b, a] \<Longrightarrow> c < n \<Longrightarrow> b < n \<Longrightarrow> a < n \<Longrightarrow> g \<in> set (uma_gates c b a) \<Longrightarrow> wf_circ_gate n g"
  by (auto simp: uma_gates_def wf_circ_gate_def)

lemma wf_cuccaro_rec:
  "length bs = length as \<Longrightarrow> distinct (c # bs @ as) \<Longrightarrow> c < n \<Longrightarrow> set bs \<subseteq> {..<n} \<Longrightarrow> set as \<subseteq> {..<n} \<Longrightarrow>
   g \<in> set (cuccaro_rec c bs as) \<Longrightarrow> wf_circ_gate n g"
proof (induction bs arbitrary: c as)
  case Nil then show ?case by simp
next
  case (Cons b bs)
  from Cons.prems(1) obtain a as' where as_eq: "as = a # as'" and len: "length bs = length as'"
    by (cases as) auto
  from Cons.prems as_eq have
    dist: "distinct (c # b # bs @ a # as')" and
    cn: "c < n" and bn: "b < n" and an: "a < n" and
    bsn: "set bs \<subseteq> {..<n}" and asn: "set as' \<subseteq> {..<n}" by auto
  show ?case
  proof (cases bs)
    case Nil
    with len have "as' = []" by simp
    with Nil as_eq Cons.prems(6) cn bn an dist show ?thesis
      by (auto simp: wf_circ_gate_def)
  next
    case (Cons b' bs'')
    from len Cons obtain a' as'' where as'_eq: "as' = a' # as''" by (cases as') auto
    have d3: "distinct [c, b, a]" using dist by auto
    have drec: "distinct (a # bs @ as')" using dist by auto
    have g_in: "g \<in> set (maj_gates c b a @ cuccaro_rec a bs as' @ uma_gates c b a)"
      using Cons.prems(6) as_eq Cons as'_eq by simp
    show ?thesis
      using g_in wf_maj_gates[OF d3 cn bn an] wf_uma_gates[OF d3 cn bn an]
            Cons.IH[OF len drec an bsn asn]
      by auto
  qed
qed

lemma wf_copy_signed_gates:
  "src \<noteq> [] \<Longrightarrow> set src \<subseteq> {..<n} \<Longrightarrow> set dst \<subseteq> {..<n} \<Longrightarrow> set src \<inter> set dst = {} \<Longrightarrow>
   g \<in> set (copy_signed_gates src dst) \<Longrightarrow> wf_circ_gate n g"
proof -
  assume sn: "src \<noteq> []" and ssub: "set src \<subseteq> {..<n}" and dsub: "set dst \<subseteq> {..<n}"
    and dj: "set src \<inter> set dst = {}" and gm: "g \<in> set (copy_signed_gates src dst)"
  from gm obtain i where i: "i < length dst"
    and g_eq: "g = GCX (if i < length src then src ! i else last src) (dst ! i)"
    by (auto simp: copy_signed_gates_def)
  let ?s = "if i < length src then src ! i else last src"
  have sm: "?s \<in> set src" using sn by (auto simp: last_in_set)
  have dm: "dst ! i \<in> set dst" using i by simp
  from sm dm dj have ne: "?s \<noteq> dst ! i" by auto
  from sm dm ssub dsub ne g_eq show "wf_circ_gate n g"
    by (auto simp: wf_circ_gate_def)
qed

lemma wf_copy_ctrl_shifted_gates:
  "src \<noteq> [] \<Longrightarrow> set src \<subseteq> {..<n} \<Longrightarrow> set tmp \<subseteq> {..<n} \<Longrightarrow> ctrl < n \<Longrightarrow>
   ctrl \<notin> set tmp \<Longrightarrow> set src \<inter> set tmp = {} \<Longrightarrow>
   g \<in> set (copy_ctrl_shifted_gates ctrl src tmp sh) \<Longrightarrow> wf_circ_gate n g"
proof -
  assume sn: "src \<noteq> []" and ssub: "set src \<subseteq> {..<n}" and tsub: "set tmp \<subseteq> {..<n}"
    and cn: "ctrl < n" and cnt: "ctrl \<notin> set tmp" and dj: "set src \<inter> set tmp = {}"
    and gm: "g \<in> set (copy_ctrl_shifted_gates ctrl src tmp sh)"
  from gm obtain i where i: "i < length tmp - sh"
    and g_eq: "g = (let s = if i < length src then src ! i else last src
                    in if s = ctrl then GCX s (tmp ! (i + sh))
                       else GCCX ctrl s (tmp ! (i + sh)))"
    by (auto simp: copy_ctrl_shifted_gates_def)
  let ?s = "if i < length src then src ! i else last src"
  have sm: "?s \<in> set src" using sn by (auto simp: last_in_set)
  have tm: "tmp ! (i + sh) \<in> set tmp" using i by simp
  from sm tm dj have st: "?s \<noteq> tmp ! (i + sh)" by auto
  from cnt tm have ct: "ctrl \<noteq> tmp ! (i + sh)" by auto
  from sm tm ssub tsub cn st ct g_eq show "wf_circ_gate n g"
    by (cases "?s = ctrl") (auto simp: wf_circ_gate_def Let_def)
qed

lemma wf_add_const_gates:
  "length tmp = length acc \<Longrightarrow> distinct (carry_q # acc @ tmp) \<Longrightarrow>
   carry_q < n \<Longrightarrow> set acc \<subseteq> {..<n} \<Longrightarrow> set tmp \<subseteq> {..<n} \<Longrightarrow>
   g \<in> set (add_const_gates acc c tmp carry_q) \<Longrightarrow> wf_circ_gate n g"
proof -
  assume hlen: "length tmp = length acc" and hd: "distinct (carry_q # acc @ tmp)"
    and hc: "carry_q < n" and ha: "set acc \<subseteq> {..<n}" and ht: "set tmp \<subseteq> {..<n}"
    and hg: "g \<in> set (add_const_gates acc c tmp carry_q)"
  have dt: "distinct tmp" using hd by simp
  show ?thesis
    using hg wf_load_const_gates[OF dt ht]
          wf_cuccaro_rec[OF hlen[symmetric] hd hc ha ht]
          wf_circ_gate_rev_gate_list[of "load_const_gates tmp c" n]
    by (auto simp: add_const_gates_def Let_def split: if_splits)
qed

lemma wf_add_signed_gates:
  assumes "src \<noteq> []" and "length tmp = length acc"
    and "length src = length acc \<longrightarrow> distinct (carry_q # acc @ src)"
    and "distinct (carry_q # acc @ tmp)" and "set src \<inter> set tmp = {}"
    and "carry_q < n" and "set acc \<subseteq> {..<n}" and "set src \<subseteq> {..<n}" and "set tmp \<subseteq> {..<n}"
    and "g \<in> set (add_signed_gates acc src tmp carry_q)"
  shows "wf_circ_gate n g"
proof (cases "length src = length acc")
  case True
  with assms show ?thesis
    by (simp add: add_signed_gates_def) (rule wf_cuccaro_rec[OF True[symmetric]], simp_all)
next
  case False
  with assms(10) have "g \<in> set (copy_signed_gates src tmp) \<or> g \<in> set (cuccaro_rec carry_q acc tmp) \<or>
                       g \<in> set (rev_gate_list (copy_signed_gates src tmp))"
    by (auto simp: add_signed_gates_def Let_def False)
  then show ?thesis
  proof (elim disjE)
    assume "g \<in> set (copy_signed_gates src tmp)"
    then show ?thesis by (rule wf_copy_signed_gates[OF assms(1,8,9,5)])
  next
    assume "g \<in> set (cuccaro_rec carry_q acc tmp)"
    then show ?thesis by (rule wf_cuccaro_rec[OF assms(2)[symmetric] assms(4,6,7,9)])
  next
    assume "g \<in> set (rev_gate_list (copy_signed_gates src tmp))"
    then obtain g0 where "g0 \<in> set (copy_signed_gates src tmp)" and "g = inverse_gate g0"
      by (auto simp: rev_gate_list_def)
    then show ?thesis using wf_copy_signed_gates[OF assms(1,8,9,5)] by simp
  qed
qed

lemma wf_sub_signed_gates:
  assumes "src \<noteq> []" and "length tmp = length acc"
    and "length src = length acc \<longrightarrow> distinct (carry_q # acc @ src)"
    and "distinct (carry_q # acc @ tmp)" and "set src \<inter> set tmp = {}"
    and "carry_q < n" and "set acc \<subseteq> {..<n}" and "set src \<subseteq> {..<n}" and "set tmp \<subseteq> {..<n}"
    and "g \<in> set (sub_signed_gates acc src tmp carry_q)"
  shows "wf_circ_gate n g"
proof (cases "length src = length acc")
  case True
  with assms(10) obtain g0 where "g0 \<in> set (cuccaro_rec carry_q acc src)" and "g = inverse_gate g0"
    by (auto simp: sub_signed_gates_def rev_gate_list_def)
  with True assms show ?thesis
    by (simp add: wf_cuccaro_rec[OF True[symmetric] _ assms(6,7,8)])
next
  case False
  with assms(10) have "g \<in> set (copy_signed_gates src tmp) \<or>
                       g \<in> set (rev_gate_list (cuccaro_rec carry_q acc tmp)) \<or>
                       g \<in> set (rev_gate_list (copy_signed_gates src tmp))"
    by (auto simp: sub_signed_gates_def Let_def False)
  then show ?thesis
  proof (elim disjE)
    assume "g \<in> set (copy_signed_gates src tmp)"
    then show ?thesis by (rule wf_copy_signed_gates[OF assms(1,8,9,5)])
  next
    assume "g \<in> set (rev_gate_list (cuccaro_rec carry_q acc tmp))"
    then obtain g0 where "g0 \<in> set (cuccaro_rec carry_q acc tmp)" and "g = inverse_gate g0"
      by (auto simp: rev_gate_list_def)
    then show ?thesis using wf_cuccaro_rec[OF assms(2)[symmetric] assms(4,6,7,9)] by simp
  next
    assume "g \<in> set (rev_gate_list (copy_signed_gates src tmp))"
    then obtain g0 where "g0 \<in> set (copy_signed_gates src tmp)" and "g = inverse_gate g0"
      by (auto simp: rev_gate_list_def)
    then show ?thesis using wf_copy_signed_gates[OF assms(1,8,9,5)] by simp
  qed
qed

lemma wf_mul_signed_gates:
  "lhs \<noteq> [] \<Longrightarrow> rhs \<noteq> [] \<Longrightarrow> length tmp = length dst \<Longrightarrow>
   distinct (carry_q # dst @ tmp) \<Longrightarrow>
   set lhs \<inter> set tmp = {} \<Longrightarrow> set rhs \<inter> set tmp = {} \<Longrightarrow>
   carry_q < n \<Longrightarrow> set dst \<subseteq> {..<n} \<Longrightarrow> set lhs \<subseteq> {..<n} \<Longrightarrow> set rhs \<subseteq> {..<n} \<Longrightarrow> set tmp \<subseteq> {..<n} \<Longrightarrow>
   g \<in> set (mul_signed_gates dst lhs rhs tmp carry_q) \<Longrightarrow> wf_circ_gate n g"
proof -
  assume hl: "lhs \<noteq> []" and hr: "rhs \<noteq> []" and hlen: "length tmp = length dst"
    and hd: "distinct (carry_q # dst @ tmp)" and dlt: "set lhs \<inter> set tmp = {}"
    and drt: "set rhs \<inter> set tmp = {}" and hc: "carry_q < n"
    and hds: "set dst \<subseteq> {..<n}" and hls: "set lhs \<subseteq> {..<n}" and hrs: "set rhs \<subseteq> {..<n}"
    and hts: "set tmp \<subseteq> {..<n}" and hg: "g \<in> set (mul_signed_gates dst lhs rhs tmp carry_q)"
  from hg obtain j where
    gj: "g \<in> set (let ctrl = if j < length rhs then rhs ! j else last rhs;
                      cgs = copy_ctrl_shifted_gates ctrl lhs tmp j
                  in cgs @ cuccaro_rec carry_q dst tmp @ rev_gate_list cgs)"
    by (auto simp: mul_signed_gates_def)
  let ?ctrl = "if j < length rhs then rhs ! j else last rhs"
  have cm: "?ctrl \<in> set rhs" using hr by (auto simp: last_in_set)
  have cn: "?ctrl < n" using cm hrs by auto
  have cnt: "?ctrl \<notin> set tmp" using cm drt by auto
  show ?thesis
    using gj wf_copy_ctrl_shifted_gates[OF hl hls hts cn cnt dlt, of _ j]
          wf_cuccaro_rec[OF hlen[symmetric] hd hc hds hts]
          wf_circ_gate_rev_gate_list[of "copy_ctrl_shifted_gates ?ctrl lhs tmp j" n]
    by (auto simp: Let_def)
qed

lemma wf_prep_dist_gates:
  "length tmp = length qs \<Longrightarrow> distinct (carry_q # qs @ tmp) \<Longrightarrow>
   carry_q < n \<Longrightarrow> set qs \<subseteq> {..<n} \<Longrightarrow> set tmp \<subseteq> {..<n} \<Longrightarrow>
   g \<in> set (prep_dist_gates qs lo k tmp carry_q) \<Longrightarrow> wf_circ_gate n g"
proof -
  assume hlen: "length tmp = length qs" and hd: "distinct (carry_q # qs @ tmp)"
    and hc: "carry_q < n" and hq: "set qs \<subseteq> {..<n}" and ht: "set tmp \<subseteq> {..<n}"
    and hg: "g \<in> set (prep_dist_gates qs lo k tmp carry_q)"
  have dq: "distinct qs" using hd by simp
  show ?thesis
    using hg wf_hadamard_low_gates[OF hq] wf_load_const_gates[OF dq hq]
          wf_add_const_gates[OF hlen hd hc hq ht]
    by (auto simp: prep_dist_gates_def split: if_splits)
qed

definition wf_circ_lower_state :: "circ_lower_state \<Rightarrow> bool" where
  "wf_circ_lower_state st \<longleftrightarrow>
     cl_carry st = cl_pool st \<and>
     cl_tmp st = [cl_pool st + 1 ..< cl_total st] \<and>
     cl_pool st < cl_total st \<and>
     cl_free st \<subseteq> {..<cl_pool st} \<and>
     dom (cl_regs st) \<inter> cl_released st = {} \<and>
     (\<forall>g \<in> set (cl_gates st). wf_circ_gate (cl_total st) g) \<and>
     (\<forall>r er. cl_regs st r = Some er \<longrightarrow>
        cre_width er \<ge> 1 \<and>
        length (cre_qubits er) = cre_width er \<and>
        distinct (cre_qubits er) \<and>
        set (cre_qubits er) \<subseteq> {..<cl_pool st} \<and>
        set (cre_qubits er) \<inter> cl_free st = {} \<and>
        (\<forall>r' er'. r \<noteq> r' \<longrightarrow> cl_regs st r' = Some er' \<longrightarrow>
           set (cre_qubits er) \<inter> set (cre_qubits er') = {}) \<and>
        (\<forall>g \<in> set (cre_gates er). wf_circ_gate (cl_total st) g))"

lemma wf_circ_lower_state_init[simp]:
  "wf_circ_lower_state (init_circ_lower_state pool tmp_w)"
  by (auto simp: wf_circ_lower_state_def init_circ_lower_state_def)

lemma wf_circ_lower_state_alloc:
  assumes wfc: "wf_circ_lower_state st"
    and fr: "cl_fresh st r"
    and qok: "cl_qubits_ok st (cre_qubits e) (cre_width e)"
    and gnew: "\<forall>g \<in> set (cre_gates e). wf_circ_gate (cl_total st) g"
  shows "wf_circ_lower_state (CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                             (cl_free st - set (cre_qubits e))
                                             ((cl_regs st)(r \<mapsto> e))
                                             (cl_released st) (cl_gates st @ cre_gates e))"
proof -
  from wfc have
    hcarry: "cl_carry st = cl_pool st" and
    htmp: "cl_tmp st = [cl_pool st + 1 ..< cl_total st]" and
    hlt: "cl_pool st < cl_total st" and
    hfsub: "cl_free st \<subseteq> {..<cl_pool st}" and
    hdisj: "dom (cl_regs st) \<inter> cl_released st = {}" and
    hgwf: "\<forall>g \<in> set (cl_gates st). wf_circ_gate (cl_total st) g" and
    hregs: "\<And>ra er. cl_regs st ra = Some er \<Longrightarrow>
              cre_width er \<ge> 1 \<and> length (cre_qubits er) = cre_width er \<and>
              distinct (cre_qubits er) \<and> set (cre_qubits er) \<subseteq> {..<cl_pool st} \<and>
              set (cre_qubits er) \<inter> cl_free st = {} \<and>
              (\<forall>r' er'. ra \<noteq> r' \<longrightarrow> cl_regs st r' = Some er' \<longrightarrow>
                 set (cre_qubits er) \<inter> set (cre_qubits er') = {}) \<and>
              (\<forall>g \<in> set (cre_gates er). wf_circ_gate (cl_total st) g)"
    unfolding wf_circ_lower_state_def by blast+
  have entry_ok:
    "cre_width er \<ge> 1 \<and> length (cre_qubits er) = cre_width er \<and>
     distinct (cre_qubits er) \<and> set (cre_qubits er) \<subseteq> {..<cl_pool st} \<and>
     set (cre_qubits er) \<inter> (cl_free st - set (cre_qubits e)) = {} \<and>
     (\<forall>r' er'. ra \<noteq> r' \<longrightarrow> ((cl_regs st)(r \<mapsto> e)) r' = Some er' \<longrightarrow>
        set (cre_qubits er) \<inter> set (cre_qubits er') = {}) \<and>
     (\<forall>g \<in> set (cre_gates er). wf_circ_gate (cl_total st) g)"
    if hra: "((cl_regs st)(r \<mapsto> e)) ra = Some er" for ra er
  proof (cases "ra = r")
    case True
    with hra have er_eq: "er = e" by simp
    have dj: "set (cre_qubits e) \<inter> set (cre_qubits er') = {}"
      if ne: "ra \<noteq> r'" and hr': "((cl_regs st)(r \<mapsto> e)) r' = Some er'" for r' er'
    proof -
      from ne True hr' have "cl_regs st r' = Some er'" by simp
      from hregs[OF this] qok show ?thesis by (auto simp: cl_qubits_ok_def)
    qed
    show ?thesis using er_eq qok gnew dj by (auto simp: cl_qubits_ok_def)
  next
    case False
    with hra have hra_old: "cl_regs st ra = Some er" by simp
    from hregs[OF hra_old] have old:
      "cre_width er \<ge> 1" "length (cre_qubits er) = cre_width er" "distinct (cre_qubits er)"
      "set (cre_qubits er) \<subseteq> {..<cl_pool st}" "set (cre_qubits er) \<inter> cl_free st = {}"
      "\<forall>g \<in> set (cre_gates er). wf_circ_gate (cl_total st) g" by blast+
    have dj: "set (cre_qubits er) \<inter> set (cre_qubits er') = {}"
      if ne: "ra \<noteq> r'" and hr': "((cl_regs st)(r \<mapsto> e)) r' = Some er'" for r' er'
    proof (cases "r' = r")
      case True
      with hr' old(5) qok show ?thesis by (auto simp: cl_qubits_ok_def)
    next
      case False
      with hr' have "cl_regs st r' = Some er'" by simp
      with hregs[OF hra_old] ne show ?thesis by blast
    qed
    show ?thesis using old dj by blast
  qed
  show ?thesis
    unfolding wf_circ_lower_state_def
    using hcarry htmp hlt hfsub hdisj hgwf gnew fr entry_ok
    by (auto simp: cl_fresh_def)
qed

lemma lower_reg_op_preserves_wf:
  assumes "wf_circ_lower_state st"
    and "lower_reg_op ret_reg st op = Inr st'"
  shows "wf_circ_lower_state st'"
proof -
  from assms(1) have
    hcarry: "cl_carry st = cl_pool st" and
    htmp: "cl_tmp st = [cl_pool st + 1 ..< cl_total st]" and
    hlt: "cl_pool st < cl_total st" and
    hfsub: "cl_free st \<subseteq> {..<cl_pool st}" and
    hdisj: "dom (cl_regs st) \<inter> cl_released st = {}" and
    hgwf: "\<forall>g \<in> set (cl_gates st). wf_circ_gate (cl_total st) g" and
    hregs: "\<forall>r er. cl_regs st r = Some er \<longrightarrow>
              cre_width er \<ge> 1 \<and> length (cre_qubits er) = cre_width er \<and>
              distinct (cre_qubits er) \<and> set (cre_qubits er) \<subseteq> {..<cl_pool st} \<and>
              set (cre_qubits er) \<inter> cl_free st = {} \<and>
              (\<forall>r' er'. r \<noteq> r' \<longrightarrow> cl_regs st r' = Some er' \<longrightarrow>
                 set (cre_qubits er) \<inter> set (cre_qubits er') = {}) \<and>
              (\<forall>g \<in> set (cre_gates er). wf_circ_gate (cl_total st) g)"
    unfolding wf_circ_lower_state_def by blast+
  have tmp_props:
    "\<And>w. w \<le> length (cl_tmp st) \<Longrightarrow>
       length (take w (cl_tmp st)) = w \<and>
       distinct (take w (cl_tmp st)) \<and>
       set (take w (cl_tmp st)) \<subseteq> {..<cl_total st} \<and>
       (\<forall>q \<in> set (take w (cl_tmp st)). cl_pool st < q)"
    using htmp by (auto dest!: in_set_takeD)
  have scratch_distinct:
    "\<And>qs w. distinct qs \<Longrightarrow> set qs \<subseteq> {..<cl_pool st} \<Longrightarrow> w \<le> length (cl_tmp st) \<Longrightarrow>
       distinct (cl_carry st # qs @ take w (cl_tmp st))"
  proof -
    fix qs w assume dq: "distinct qs" and qp: "set qs \<subseteq> {..<cl_pool st}" and wle: "w \<le> length (cl_tmp st)"
    have tp: "distinct (take w (cl_tmp st))" "\<forall>q \<in> set (take w (cl_tmp st)). cl_pool st < q"
      using tmp_props[OF wle] by auto
    have dj: "set qs \<inter> set (take w (cl_tmp st)) = {}"
    proof (rule equals0I)
      fix x assume hx: "x \<in> set qs \<inter> set (take w (cl_tmp st))"
      have h1: "x < cl_pool st" using hx qp by auto
      have h2: "cl_pool st < x" using hx tp(2) by auto
      show False using h1 h2 by simp
    qed
    show "distinct (cl_carry st # qs @ take w (cl_tmp st))"
      using hcarry dq qp tp dj by auto
  qed
  show ?thesis
  proof (cases op)
    case (VRPrepConst r qs v w)
    with assms(2) have fr: "cl_fresh st r" and qok: "cl_qubits_ok st qs w"
      and eq: "st' = CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                    (cl_free st - set qs)
                                    ((cl_regs st)(r \<mapsto> CircRegEntry qs w 0 [] False {} (load_const_gates qs v)))
                                    (cl_released st) (cl_gates st @ load_const_gates qs v)"
      by (auto simp: lower_reg_op_def Let_def split: if_splits)
    have qsub_tot: "set qs \<subseteq> {..<cl_total st}"
      using qok hlt by (auto simp: cl_qubits_ok_def)
    have gnew: "\<forall>g \<in> set (load_const_gates qs v). wf_circ_gate (cl_total st) g"
      using qok qsub_tot by (auto intro: wf_load_const_gates simp: cl_qubits_ok_def)
    show ?thesis
      unfolding eq
      using wf_circ_lower_state_alloc[OF assms(1) fr, of "CircRegEntry qs w 0 [] False {} (load_const_gates qs v)"]
            qok gnew
      by simp
  next
    case (VRPrepDist r qs lo hi w)
    with assms(2) obtain k where
      fr: "cl_fresh st r" and qok: "cl_qubits_ok st qs w" and
      wle: "w \<le> length (cl_tmp st)" and
      eq: "st' = CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                (cl_free st - set qs)
                                ((cl_regs st)(r \<mapsto> CircRegEntry qs w 0 [] True {r}
                                   (prep_dist_gates qs lo k (take w (cl_tmp st)) (cl_carry st))))
                                (cl_released st)
                                (cl_gates st @ prep_dist_gates qs lo k (take w (cl_tmp st)) (cl_carry st))"
      by (auto simp: lower_reg_op_def Let_def split: if_splits option.splits)
    have qsub_p: "set qs \<subseteq> {..<cl_pool st}" and dq: "distinct qs" and lq: "length qs = w"
      using qok by (simp_all add: cl_qubits_ok_def)
    have tp: "length (take w (cl_tmp st)) = w \<and> set (take w (cl_tmp st)) \<subseteq> {..<cl_total st}"
      using tmp_props[OF wle] by simp
    have qsub_tot: "set qs \<subseteq> {..<cl_total st}"
      using qsub_p hlt by auto
    have gnew: "\<forall>g \<in> set (prep_dist_gates qs lo k (take w (cl_tmp st)) (cl_carry st)). wf_circ_gate (cl_total st) g"
    proof (intro ballI)
      fix g assume hg: "g \<in> set (prep_dist_gates qs lo k (take w (cl_tmp st)) (cl_carry st))"
      show "wf_circ_gate (cl_total st) g"
        by (rule wf_prep_dist_gates[OF _ scratch_distinct[OF dq qsub_p wle] _ qsub_tot _ hg])
           (use hcarry hlt lq tp in auto)
    qed
    show ?thesis
      unfolding eq
      using wf_circ_lower_state_alloc[OF assms(1) fr,
              of "CircRegEntry qs w 0 [] True {r} (prep_dist_gates qs lo k (take w (cl_tmp st)) (cl_carry st))"]
            qok gnew
      by simp
  next
    case (VRBinOp bop dst qs lhs rhs w)
    with assms(2) obtain el er where
      fr: "cl_fresh st dst" and qok: "cl_qubits_ok st qs w" and
      wle: "w \<le> length (cl_tmp st)" and
      hl: "cl_regs st lhs = Some el" and hr: "cl_regs st rhs = Some er" and
      eq: "st' = CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                (cl_free st - set qs)
                                ((cl_regs st)(dst \<mapsto> CircRegEntry qs w 0
                                   [(lhs, cre_epoch el), (rhs, cre_epoch er)] False
                                   (cre_origins el \<union> cre_origins er)
                                   (binop_gates bop qs (cre_qubits el) (cre_qubits er) (take w (cl_tmp st)) (cl_carry st))))
                                (cl_released st)
                                (cl_gates st @ binop_gates bop qs (cre_qubits el) (cre_qubits er) (take w (cl_tmp st)) (cl_carry st))"
      by (auto simp: lower_reg_op_def Let_def split: if_splits option.splits)
    have qsub_p: "set qs \<subseteq> {..<cl_pool st}" and dq: "distinct qs" and lq: "length qs = w"
      using qok by (simp_all add: cl_qubits_ok_def)
    from hregs hl have el_w: "cre_width el \<ge> 1" and el_len: "length (cre_qubits el) = cre_width el"
      and el_d: "distinct (cre_qubits el)" and el_p: "set (cre_qubits el) \<subseteq> {..<cl_pool st}"
      and el_f: "set (cre_qubits el) \<inter> cl_free st = {}" by blast+
    have el_ne: "cre_qubits el \<noteq> []" using el_w el_len by auto
    from hregs hr have er_w: "cre_width er \<ge> 1" and er_len: "length (cre_qubits er) = cre_width er"
      and er_d: "distinct (cre_qubits er)" and er_p: "set (cre_qubits er) \<subseteq> {..<cl_pool st}"
      and er_f: "set (cre_qubits er) \<inter> cl_free st = {}" by blast+
    have er_ne: "cre_qubits er \<noteq> []" using er_w er_len by auto
    have el_dj_qs: "set (cre_qubits el) \<inter> set qs = {}"
      using el_f qok by (auto simp: cl_qubits_ok_def)
    have tp: "length (take w (cl_tmp st)) = w" "set (take w (cl_tmp st)) \<subseteq> {..<cl_total st}"
      "\<forall>q \<in> set (take w (cl_tmp st)). cl_pool st < q"
      using tmp_props[OF wle] by auto
    have el_dj_t: "set (cre_qubits el) \<inter> set (take w (cl_tmp st)) = {}"
    proof (rule equals0I)
      fix x assume hx: "x \<in> set (cre_qubits el) \<inter> set (take w (cl_tmp st))"
      have "x < cl_pool st" and "cl_pool st < x" using hx el_p tp(3) by auto
      then show False by simp
    qed
    have er_dj_t: "set (cre_qubits er) \<inter> set (take w (cl_tmp st)) = {}"
    proof (rule equals0I)
      fix x assume hx: "x \<in> set (cre_qubits er) \<inter> set (take w (cl_tmp st))"
      have "x < cl_pool st" and "cl_pool st < x" using hx er_p tp(3) by auto
      then show False by simp
    qed
    have el_dj_er_if: "length (cre_qubits er) = length qs \<longrightarrow> distinct (cl_carry st # qs @ cre_qubits er)"
    proof (intro impI)
      have c_n_er: "cl_pool st \<notin> set (cre_qubits er)" using er_p by auto
      have c_n_qs: "cl_pool st \<notin> set qs" using qsub_p by auto
      have qs_dj_er: "set qs \<inter> set (cre_qubits er) = {}"
        using er_f qok by (auto simp: cl_qubits_ok_def)
      show "distinct (cl_carry st # qs @ cre_qubits er)"
        using hcarry dq er_d c_n_er c_n_qs qs_dj_er by auto
    qed
    have dt_q: "distinct (cl_carry st # qs @ take w (cl_tmp st))"
      using scratch_distinct[OF dq qsub_p wle] .
    have el_t: "set (cre_qubits el) \<subseteq> {..<cl_total st}"
      and er_t: "set (cre_qubits er) \<subseteq> {..<cl_total st}"
      and qsub_t: "set qs \<subseteq> {..<cl_total st}"
      using el_p er_p qsub_p hlt by (auto intro: less_trans)
    have gnew: "\<forall>g \<in> set (binop_gates bop qs (cre_qubits el) (cre_qubits er) (take w (cl_tmp st)) (cl_carry st)).
                  wf_circ_gate (cl_total st) g"
    proof (cases bop)
      case RAdd
      show ?thesis
        using RAdd wf_copy_signed_gates[OF el_ne el_t qsub_t el_dj_qs]
              wf_add_signed_gates[OF er_ne _ el_dj_er_if dt_q er_dj_t, of "cl_total st"]
              qsub_t er_t tp hcarry hlt lq
        by (auto simp: binop_gates_def)
    next
      case RSub
      show ?thesis
        using RSub wf_copy_signed_gates[OF el_ne el_t qsub_t el_dj_qs]
              wf_sub_signed_gates[OF er_ne _ el_dj_er_if dt_q er_dj_t, of "cl_total st"]
              qsub_t er_t tp hcarry hlt lq
        by (auto simp: binop_gates_def)
    next
      case RMul
      show ?thesis
        using RMul wf_mul_signed_gates[OF el_ne er_ne _ dt_q el_dj_t er_dj_t, of "cl_total st"]
              el_t er_t qsub_t tp hcarry hlt lq
        by (auto simp: binop_gates_def)
    qed
    show ?thesis
      unfolding eq
      using wf_circ_lower_state_alloc[OF assms(1) fr,
              of "CircRegEntry qs w 0 [(lhs, cre_epoch el), (rhs, cre_epoch er)] False
                    (cre_origins el \<union> cre_origins er)
                    (binop_gates bop qs (cre_qubits el) (cre_qubits er) (take w (cl_tmp st)) (cl_carry st))"]
            qok gnew
      by simp
  next
    case (VRInplace iop target amount w)
    with assms(2) obtain et ea where
      w1: "w \<ge> 1" and ne: "target \<noteq> amount" and wle: "w \<le> length (cl_tmp st)" and
      ht: "cl_regs st target = Some et" and ha: "cl_regs st amount = Some ea" and
      wt: "cre_width et = w" and
      eq: "st' = CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                (cl_free st)
                                ((cl_regs st)(target \<mapsto> CircRegEntry (cre_qubits et) w (cre_epoch et + 1)
                                   ((amount, cre_epoch ea) # cre_writers et) (cre_prepared et)
                                   (cre_origins et \<union> cre_origins ea)
                                   (cre_gates et @ inplace_gates iop (cre_qubits et) (cre_qubits ea) (take w (cl_tmp st)) (cl_carry st))))
                                (cl_released st)
                                (cl_gates st @ inplace_gates iop (cre_qubits et) (cre_qubits ea) (take w (cl_tmp st)) (cl_carry st))"
      by (auto simp: lower_reg_op_def Let_def split: if_splits option.splits)
    from hregs ht have lt_q: "length (cre_qubits et) = w" and dt_q: "distinct (cre_qubits et)"
      and et_p: "set (cre_qubits et) \<subseteq> {..<cl_pool st}" and et_g: "\<forall>g \<in> set (cre_gates et). wf_circ_gate (cl_total st) g"
      using wt by auto
    from hregs ha have ea_w: "cre_width ea \<ge> 1" and ea_len: "length (cre_qubits ea) = cre_width ea"
      and ea_d: "distinct (cre_qubits ea)" and ea_p: "set (cre_qubits ea) \<subseteq> {..<cl_pool st}" by blast+
    have ea_ne: "cre_qubits ea \<noteq> []" using ea_w ea_len by auto
    have et_dj_ea: "set (cre_qubits et) \<inter> set (cre_qubits ea) = {}"
      using hregs ht ha ne by blast
    have tp: "length (take w (cl_tmp st)) = w" "set (take w (cl_tmp st)) \<subseteq> {..<cl_total st}"
      "\<forall>q \<in> set (take w (cl_tmp st)). cl_pool st < q"
      using tmp_props[OF wle] by auto
    have ea_dj_t: "set (cre_qubits ea) \<inter> set (take w (cl_tmp st)) = {}"
    proof (rule equals0I)
      fix x assume hx: "x \<in> set (cre_qubits ea) \<inter> set (take w (cl_tmp st))"
      have "x < cl_pool st" and "cl_pool st < x" using hx ea_p tp(3) by auto
      then show False by simp
    qed
    have d_ea: "length (cre_qubits ea) = length (cre_qubits et) \<longrightarrow> distinct (cl_carry st # cre_qubits et @ cre_qubits ea)"
      using hcarry dt_q ea_d et_p ea_p et_dj_ea by auto
    have d_tmp: "distinct (cl_carry st # cre_qubits et @ take w (cl_tmp st))"
      using scratch_distinct[OF dt_q et_p wle] .
    have et_t: "set (cre_qubits et) \<subseteq> {..<cl_total st}"
      and ea_t: "set (cre_qubits ea) \<subseteq> {..<cl_total st}"
      using et_p ea_p hlt by (auto intro: less_trans)
    have gnew: "\<forall>g \<in> set (inplace_gates iop (cre_qubits et) (cre_qubits ea) (take w (cl_tmp st)) (cl_carry st)).
                  wf_circ_gate (cl_total st) g"
    proof (cases iop)
      case RIAdd
      have len_t: "length (take w (cl_tmp st)) = length (cre_qubits et)"
        using tp(1) lt_q by simp
      have c_lt: "cl_carry st < cl_total st" using hcarry hlt by simp
      show ?thesis
        unfolding inplace_gates_def using RIAdd
        by (auto intro: wf_add_signed_gates[OF ea_ne len_t d_ea d_tmp ea_dj_t c_lt et_t ea_t tp(2)])
    next
      case RISub
      have len_t: "length (take w (cl_tmp st)) = length (cre_qubits et)"
        using tp(1) lt_q by simp
      have c_lt: "cl_carry st < cl_total st" using hcarry hlt by simp
      show ?thesis
        unfolding inplace_gates_def using RISub
        by (auto intro: wf_sub_signed_gates[OF ea_ne len_t d_ea d_tmp ea_dj_t c_lt et_t ea_t tp(2)])
    qed
    show ?thesis
      unfolding eq wf_circ_lower_state_def
      using hcarry htmp hlt hfsub hdisj hgwf hregs w1 ht wt et_g gnew
      by (auto simp: domIff)
  next
    case (VRConstInplace iop target c w)
    with assms(2) obtain et where
      w1: "w \<ge> 1" and wle: "w \<le> length (cl_tmp st)" and
      ht: "cl_regs st target = Some et" and wt: "cre_width et = w" and
      eq: "st' = CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                (cl_free st)
                                ((cl_regs st)(target \<mapsto> CircRegEntry (cre_qubits et) w (cre_epoch et + 1)
                                   (cre_writers et) (cre_prepared et) (cre_origins et)
                                   (cre_gates et @ const_inplace_gates iop (cre_qubits et) c (take w (cl_tmp st)) (cl_carry st))))
                                (cl_released st)
                                (cl_gates st @ const_inplace_gates iop (cre_qubits et) c (take w (cl_tmp st)) (cl_carry st))"
      by (auto simp: lower_reg_op_def Let_def split: if_splits option.splits)
    from hregs ht have lt_q: "length (cre_qubits et) = w" and dt_q: "distinct (cre_qubits et)"
      and et_p: "set (cre_qubits et) \<subseteq> {..<cl_pool st}" and et_g: "\<forall>g \<in> set (cre_gates et). wf_circ_gate (cl_total st) g"
      using wt by auto
    have tp: "length (take w (cl_tmp st)) = w" "set (take w (cl_tmp st)) \<subseteq> {..<cl_total st}"
      using tmp_props[OF wle] by auto
    have d_tmp: "distinct (cl_carry st # cre_qubits et @ take w (cl_tmp st))"
      using scratch_distinct[OF dt_q et_p wle] .
    have et_t: "set (cre_qubits et) \<subseteq> {..<cl_total st}"
      using et_p hlt by (auto intro: less_trans)
    have gadd: "\<forall>g \<in> set (add_const_gates (cre_qubits et) c (take w (cl_tmp st)) (cl_carry st)).
                  wf_circ_gate (cl_total st) g"
      using wf_add_const_gates[of "take w (cl_tmp st)" "cre_qubits et" "cl_carry st" "cl_total st"]
            d_tmp et_t tp hcarry hlt lt_q
      by auto
    have gnew: "\<forall>g \<in> set (const_inplace_gates iop (cre_qubits et) c (take w (cl_tmp st)) (cl_carry st)).
                  wf_circ_gate (cl_total st) g"
      using gadd wf_circ_gate_rev_gate_list
      by (cases iop) (auto simp: const_inplace_gates_def)
    show ?thesis
      unfolding eq wf_circ_lower_state_def
      using hcarry htmp hlt hfsub hdisj hgwf hregs w1 ht wt et_g gnew
      by (auto simp: domIff)
  next
    case (VRRelease r)
    with assms(2) obtain er where
      hr: "cl_regs st r = Some er" and
      eq: "st' = CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                (cl_free st \<union> set (cre_qubits er))
                                ((cl_regs st)(r := None))
                                (insert r (cl_released st))
                                (cl_gates st @ rev_gate_list (cre_gates er))"
      by (auto simp: lower_reg_op_def Let_def split: if_splits option.splits)
    from hregs hr have er_p: "set (cre_qubits er) \<subseteq> {..<cl_pool st}"
      and er_g: "\<forall>g \<in> set (cre_gates er). wf_circ_gate (cl_total st) g" by auto
    have gnew: "\<forall>g \<in> set (rev_gate_list (cre_gates er)). wf_circ_gate (cl_total st) g"
      using er_g by (rule wf_circ_gate_rev_gate_list)
    have hregs': "\<forall>ra era. ((cl_regs st)(r := None)) ra = Some era \<longrightarrow>
      cre_width era \<ge> 1 \<and> length (cre_qubits era) = cre_width era \<and>
      distinct (cre_qubits era) \<and> set (cre_qubits era) \<subseteq> {..<cl_pool st} \<and>
      set (cre_qubits era) \<inter> (cl_free st \<union> set (cre_qubits er)) = {} \<and>
      (\<forall>r'. ra \<noteq> r' \<longrightarrow> (\<forall>er'. ((cl_regs st)(r := None)) r' = Some er' \<longrightarrow>
         set (cre_qubits era) \<inter> set (cre_qubits er') = {})) \<and>
      (\<forall>g \<in> set (cre_gates era). wf_circ_gate (cl_total st) g)"
    proof (intro allI impI)
      fix ra era assume hra: "((cl_regs st)(r := None)) ra = Some era"
      then have ne: "ra \<noteq> r" and old: "cl_regs st ra = Some era" by (auto split: if_splits)
      from hregs old hr ne have dj_r: "set (cre_qubits era) \<inter> set (cre_qubits er) = {}" by blast
      from hregs[rule_format, OF old] dj_r show "cre_width era \<ge> 1 \<and> length (cre_qubits era) = cre_width era \<and>
        distinct (cre_qubits era) \<and> set (cre_qubits era) \<subseteq> {..<cl_pool st} \<and>
        set (cre_qubits era) \<inter> (cl_free st \<union> set (cre_qubits er)) = {} \<and>
        (\<forall>r'. ra \<noteq> r' \<longrightarrow> (\<forall>er'. ((cl_regs st)(r := None)) r' = Some er' \<longrightarrow>
           set (cre_qubits era) \<inter> set (cre_qubits er') = {})) \<and>
        (\<forall>g \<in> set (cre_gates era). wf_circ_gate (cl_total st) g)"
        by (auto split: if_splits)
    qed
    show ?thesis
      unfolding eq wf_circ_lower_state_def
      using hcarry htmp hlt hfsub hdisj hgwf hregs' er_p gnew
      by (simp add: domIff) (auto)
  qed
qed

lemma lower_reg_ops_preserves_wf:
  "wf_circ_lower_state st \<Longrightarrow> lower_reg_ops ret_reg st ops = Inr st' \<Longrightarrow> wf_circ_lower_state st'"
  by (induction ops arbitrary: st)
     (auto split: sum.splits intro: lower_reg_op_preserves_wf)

theorem lower_reg_to_circ_wf:
  assumes "lower_reg_to_circ rp = Inr cp"
  shows "wf_circ_prog cp"
proof (cases rp)
  case (RegProg pool ops ret_reg)
  with assms obtain st er where
    hrun: "lower_reg_ops ret_reg (init_circ_lower_state pool (max_op_width ops)) ops = Inr st" and
    hret: "cl_regs st ret_reg = Some er" and
    hcp: "cp = CircProg (cl_total st) (cl_gates st) (cre_qubits er)"
    by (auto simp: lower_reg_to_circ_def Let_def split: sum.splits option.splits)
  have hwf: "wf_circ_lower_state st"
    by (rule lower_reg_ops_preserves_wf[OF wf_circ_lower_state_init hrun])
  from hwf hret hcp show ?thesis
    unfolding wf_circ_prog_def wf_circ_lower_state_def
    by (auto dest!: bspec) (blast intro: less_trans)+
qed

section \<open>Exact Basis-Ket Semantics of Gate Gadgets\<close>

lemma apply_gates_load_nat_gates:
  assumes "distinct qs" and "\<forall>q \<in> set qs. \<not> b q"
  shows "apply_gates (load_nat_gates qs n) (ket b) = ket (set_bits_nat b qs n)"
  using assms
proof (induction qs arbitrary: b n)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  from Cons.prems have qn: "q \<notin> set qs" and d: "distinct qs"
    and qb: "\<not> b q" and rest: "\<forall>r \<in> set qs. \<not> b r" by simp_all
  show ?case
  proof (cases "odd n")
    case True
    have r2: "\<forall>r \<in> set qs. \<not> (b(q := True)) r" using rest qn by auto
    have "apply_gates (load_nat_gates (q # qs) n) (ket b) =
          apply_gates (load_nat_gates qs (n div 2)) (ket (b(q := True)))"
      using True qb by simp
    also have "... = ket (set_bits_nat (b(q := True)) qs (n div 2))"
      by (rule Cons.IH[OF d r2])
    finally show ?thesis using True by simp
  next
    case False
    have upd: "b(q := False) = b" using qb by (intro ext) auto
    show ?thesis using False upd Cons.IH[OF d rest] by simp
  qed
qed

lemma apply_gates_load_const_gates:
  assumes "distinct qs" and "\<forall>q \<in> set qs. \<not> b q"
  shows "apply_gates (load_const_gates qs c) (ket b) = ket (set_bits_int b qs c)"
  by (simp add: load_const_gates_def set_bits_int_def apply_gates_load_nat_gates[OF assms])

lemma load_nat_gates_append:
  "load_nat_gates (qs1 @ qs2) n =
   load_nat_gates qs1 n @ load_nat_gates qs2 (n div 2 ^ length qs1)"
  by (induction qs1 arbitrary: n) (auto simp: div_mult2_eq)

lemma load_nat_gates_even_zero:
  assumes "(\<forall>i < length qs. \<not> nat_bit n i)"
  shows "load_nat_gates qs n = []"
  using assms
proof (induction qs arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  from Cons.prems[rule_format, of 0] have ev: "\<not> odd n"
    by (simp add: nat_bit_def odd_iff_mod_2_eq_one)
  have rest: "\<forall>i < length qs. \<not> nat_bit (n div 2) i"
  proof (intro allI impI)
    fix i assume "i < length qs"
    with Cons.prems[rule_format, of "Suc i"] show "\<not> nat_bit (n div 2) i"
      by (simp add: nat_bit_def div_mult2_eq)
  qed
  show ?case using ev Cons.IH[OF rest] by simp
qed

lemma set_bits_nat_append:
  "set_bits_nat b (q1 @ q2) v =
   set_bits_nat (set_bits_nat b q1 (v mod 2 ^ length q1)) q2 (v div 2 ^ length q1)"
proof (induction q1 arbitrary: b v)
  case Nil then show ?case by simp
next
  case (Cons r rs)
  have o: "odd (v mod (2 * 2 ^ length rs)) = odd v"
    by (simp add: odd_iff_mod_2_eq_one mod_mod_cancel)
  have d1: "v mod (2 * 2 ^ length rs) div 2 = (v div 2) mod 2 ^ length rs"
    by (simp add: mod_mult2_eq)
  have d2: "v div (2 * 2 ^ length rs) = (v div 2) div 2 ^ length rs"
    by (simp add: div_mult2_eq)
  show ?case
    by (simp only: set_bits_nat.simps append_Cons length_Cons power_Suc mult_2_right[symmetric] o d1 d2 Cons.IH)
qed

lemma set_bits_nat_snoc:
  "set_bits_nat b (rs @ [q]) v = (set_bits_nat b rs v)(q := nat_bit v (length rs))"
proof (induction rs arbitrary: b v)
  case Nil then show ?case by (simp add: nat_bit_def odd_iff_mod_2_eq_one)
next
  case (Cons r rs)
  have nb: "nat_bit (v div 2) (length rs) = nat_bit v (Suc (length rs))"
    by (simp add: nat_bit_def div_mult2_eq)
  show ?case
    by (simp only: set_bits_nat.simps append_Cons length_Cons Cons.IH nb)
qed

lemma apply_gates_load_nat_gates_aligned:
  assumes "distinct qs" and "k \<le> length qs"
    and "\<forall>q \<in> set (drop k qs). \<not> b q"
    and "2 ^ k dvd n"
  shows "apply_gates (load_nat_gates qs n) (ket b) =
         ket (set_bits_nat b qs (read_bits_nat b (take k qs) + n))"
proof -
  let ?lo = "take k qs"
  let ?hi = "drop k qs"
  have q_split: "qs = ?lo @ ?hi" by simp
  have len_lo: "length ?lo = k" using assms(2) by simp
  have d_hi: "distinct ?hi" using assms(1) by (simp add: distinct_drop)
  have dj: "set ?lo \<inter> set ?hi = {}"
    using assms(1) by (metis append_take_drop_id distinct_append)
  have low_zero: "\<forall>i < length ?lo. \<not> nat_bit n i"
  proof (intro allI impI)
    fix i assume i: "i < length ?lo"
    with len_lo have ik: "i < k" by simp
    from assms(4) obtain m where nm: "n = 2 ^ k * m" by auto
    have "n div 2 ^ i = (2 ^ i * (2 ^ (k - i) * m)) div 2 ^ i"
      using nm ik by (simp add: power_add[symmetric] flip: mult.assoc)
    also have "... = 2 ^ (k - i) * m" by simp
    also have "... = 2 * (2 ^ (k - i - 1) * m)"
      using ik by (cases "k - i") auto
    finally have "n div 2 ^ i mod 2 = 0" by simp
    then show "\<not> nat_bit n i" by (simp add: nat_bit_def)
  qed
  have gs_eq: "load_nat_gates qs n = load_nat_gates ?hi (n div 2 ^ k)"
    using load_nat_gates_append[of ?lo ?hi n] load_nat_gates_even_zero[OF low_zero] len_lo
    by simp
  have set_eq: "set_bits_nat b ?hi (n div 2 ^ k) =
                set_bits_nat b qs (read_bits_nat b ?lo + n)"
  proof -
    have rb_lt: "read_bits_nat b ?lo < 2 ^ k"
      using read_bits_nat_lt[of b ?lo] len_lo by simp
    from assms(4) obtain m where nm: "n = 2 ^ k * m" by auto
    have mod_v: "(read_bits_nat b ?lo + n) mod 2 ^ k = read_bits_nat b ?lo"
      using nm rb_lt by simp
    have div_v: "(read_bits_nat b ?lo + n) div 2 ^ k = n div 2 ^ k"
      using nm rb_lt by simp
    have "set_bits_nat b qs (read_bits_nat b ?lo + n) =
          set_bits_nat (set_bits_nat b ?lo (read_bits_nat b ?lo)) ?hi (n div 2 ^ k)"
      using set_bits_nat_append[of b ?lo ?hi "read_bits_nat b ?lo + n"] len_lo mod_v div_v by simp
    also have "... = set_bits_nat b ?hi (n div 2 ^ k)"
      by (simp add: set_bits_nat_read_bits_nat)
    finally show ?thesis by (rule sym)
  qed
  show ?thesis
    using gs_eq apply_gates_load_nat_gates[OF d_hi assms(3)] set_eq by simp
qed

lemma apply_gates_hadamard_low_gates:
  assumes "distinct qs" and "k \<le> length qs" and "\<forall>q \<in> set (take k qs). \<not> b q"
  shows "apply_gates (hadamard_low_gates qs k) (ket b) =
         (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ k))) *
               (\<Sum>u < 2 ^ k. ket (set_bits_nat b (take k qs) u) b'))"
  using assms
proof (induction k arbitrary: b)
  case 0
  then show ?case by (simp add: hadamard_low_gates_def)
next
  case (Suc k)
  from Suc.prems have d: "distinct qs" and le: "k \<le> length qs" and lt: "k < length qs"
    and all_f: "\<forall>q \<in> set (take (Suc k) qs). \<not> b q" by auto
  have tk_eq: "take (Suc k) qs = take k qs @ [qs ! k]" by (simp add: take_Suc_conv_app_nth[OF lt])
  have qk_f: "\<not> b (qs ! k)" using all_f tk_eq by auto
  have tk_f: "\<forall>q \<in> set (take k qs). \<not> b q" using all_f tk_eq by auto
  have qk_n: "qs ! k \<notin> set (take k qs)"
  proof -
    have "distinct (take k qs @ [qs ! k])"
      using d tk_eq by (metis distinct_take)
    then show ?thesis by (simp add: distinct_append)
  qed
  have set_app_snoc: "\<And>b' q (u :: nat). set_bits_nat b' (take k qs @ [q]) u =
                         (set_bits_nat b' (take k qs) (u mod 2 ^ k))(q := odd (u div 2 ^ k))"
    by (simp add: set_bits_nat_append[of _ "take k qs" "[_]"] min_absorb2[OF le])
  have split_sum: "\<And>f :: nat \<Rightarrow> complex. (\<Sum>u < 2 ^ Suc k. f u) = (\<Sum>v < 2 ^ k. f v + f (v + 2 ^ k))"
  proof -
    fix f :: "nat \<Rightarrow> complex"
    have u_eq: "{..<2 ^ Suc k} = {..<(2::nat) ^ k} \<union> (\<lambda>v. v + 2 ^ k) ` {..<(2::nat) ^ k}"
    proof -
      have sub1: "{..<(2::nat) ^ k} \<union> (\<lambda>v. v + 2 ^ k) ` {..<(2::nat) ^ k} \<subseteq> {..<2 ^ Suc k}"
      proof (intro Un_least subsetI)
        fix x :: nat assume "x \<in> {..<(2::nat) ^ k}"
        then show "x \<in> {..<2 ^ Suc k}" by simp
      next
        fix x :: nat assume "x \<in> (\<lambda>v. v + 2 ^ k) ` {..<(2::nat) ^ k}"
        then show "x \<in> {..<2 ^ Suc k}" by auto
      qed
      have sub2: "{..<2 ^ Suc k} \<subseteq> {..<(2::nat) ^ k} \<union> (\<lambda>v. v + 2 ^ k) ` {..<(2::nat) ^ k}"
      proof
        fix u :: nat assume hu: "u \<in> {..<2 ^ Suc k}"
        show "u \<in> {..<(2::nat) ^ k} \<union> (\<lambda>v. v + 2 ^ k) ` {..<(2::nat) ^ k}"
        proof (cases "u < 2 ^ k")
          case True then show ?thesis by simp
        next
          case False
          have h1: "u - 2 ^ k \<in> {..<2 ^ k}" and h2: "u = (u - 2 ^ k) + 2 ^ k"
            using hu False by (auto simp: mult_2)
          show ?thesis
            by (rule UnI2, rule image_eqI[where x="u - 2 ^ k"]) (use h1 h2 in auto)
        qed
      qed
      show ?thesis by (rule subset_antisym[OF sub2 sub1])
    qed
    have dj: "{..<(2::nat) ^ k} \<inter> (\<lambda>v. v + 2 ^ k) ` {..<(2::nat) ^ k} = {}" by auto
    have inj: "inj_on (\<lambda>v. v + 2 ^ k) {..<(2::nat) ^ k}" by (auto simp: inj_on_def)
    have f1: "finite {..<(2::nat) ^ k}" and f2: "finite ((\<lambda>v. v + 2 ^ k) ` {..<(2::nat) ^ k})" by simp_all
    have "(\<Sum>u < 2 ^ Suc k. f u) = (\<Sum>u \<in> {..<2 ^ k} \<union> (\<lambda>v. v + 2 ^ k) ` {..<2 ^ k}. f u)"
      by (rule arg_cong[where f="sum f", OF u_eq])
    also have "... = (\<Sum>u < 2 ^ k. f u) + (\<Sum>u \<in> (\<lambda>v. v + 2 ^ k) ` {..<2 ^ k}. f u)"
      by (rule sum.union_disjoint[OF f1 f2 dj])
    also have "... = (\<Sum>v < 2 ^ k. f v) + (\<Sum>v < 2 ^ k. f (v + 2 ^ k))"
      by (simp add: sum.reindex[OF inj])
    also have "... = (\<Sum>v < 2 ^ k. f v + f (v + 2 ^ k))"
      by (simp add: sum.distrib)
    finally show "(\<Sum>u < 2 ^ Suc k. f u) = (\<Sum>v < 2 ^ k. f v + f (v + 2 ^ k))" .
  qed
  have h_gs: "hadamard_low_gates qs (Suc k) = hadamard_low_gates qs k @ [GH (qs ! k)]"
    by (simp add: hadamard_low_gates_def tk_eq)
  have "apply_gates (hadamard_low_gates qs (Suc k)) (ket b) =
        apply_gate (GH (qs ! k)) (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ k))) *
                                        (\<Sum>v < 2 ^ k. ket (set_bits_nat b (take k qs) v) b'))"
    using h_gs Suc.IH[OF d le tk_f] by simp
  also have "... = (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ k))) *
                          (\<Sum>v < 2 ^ k. apply_gate (GH (qs ! k)) (ket (set_bits_nat b (take k qs) v)) b'))"
    apply (intro ext)
    apply (simp add: apply_gate_scale apply_gate_sum sum_divide_distrib sum_subtractf sum.distrib)
    apply (rule sum.cong[OF refl])
    apply (simp add: diff_divide_distrib add_divide_distrib algebra_simps)
    done
  also have "... = (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ Suc k))) *
                          (\<Sum>v < 2 ^ k. ket (set_bits_nat b (take k qs) v) b' +
                                        ket ((set_bits_nat b (take k qs) v)(qs ! k := True)) b'))"
  proof (intro ext)
    fix b'
    have qkf: "\<And>v. \<not> set_bits_nat b (take k qs) v (qs ! k)" using qk_n qk_f by simp
    have sqrt_eq: "complex_of_real (sqrt (2 ^ k)) * complex_of_real (sqrt 2) =
                   complex_of_real (sqrt (2 ^ Suc k))"
      by (simp add: real_sqrt_mult flip: of_real_mult)
    have "(\<Sum>v < 2 ^ k. apply_gate (GH (qs ! k)) (ket (set_bits_nat b (take k qs) v)) b') =
          (\<Sum>v < 2 ^ k. (1 / complex_of_real (sqrt 2)) *
                        (ket (set_bits_nat b (take k qs) v) b' +
                         ket ((set_bits_nat b (take k qs) v)(qs ! k := True)) b'))"
      by (rule sum.cong[OF refl]) (simp add: apply_gate_GH_ket_false qkf)
    also have "... = (1 / complex_of_real (sqrt 2)) *
                     (\<Sum>v < 2 ^ k. ket (set_bits_nat b (take k qs) v) b' +
                                   ket ((set_bits_nat b (take k qs) v)(qs ! k := True)) b')"
      by (simp add: sum_distrib_left)
    finally show "(1 / complex_of_real (sqrt (2 ^ k))) *
                  (\<Sum>v < 2 ^ k. apply_gate (GH (qs ! k)) (ket (set_bits_nat b (take k qs) v)) b') =
                  (1 / complex_of_real (sqrt (2 ^ Suc k))) *
                  (\<Sum>v < 2 ^ k. ket (set_bits_nat b (take k qs) v) b' +
                                ket ((set_bits_nat b (take k qs) v)(qs ! k := True)) b')"
      using sqrt_eq by (simp add: algebra_simps)
  qed
  also have "... = (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ Suc k))) *
                          (\<Sum>u < 2 ^ Suc k. ket (set_bits_nat b (take (Suc k) qs) u) b'))"
  proof (intro ext)
    fix b'
    have eq_terms: "\<And>v. v < 2 ^ k \<Longrightarrow>
      ket (set_bits_nat b (take k qs) v) b' + ket ((set_bits_nat b (take k qs) v)(qs ! k := True)) b' =
      ket (set_bits_nat b (take (Suc k) qs) v) b' + ket (set_bits_nat b (take (Suc k) qs) (v + 2 ^ k)) b'"
    proof -
      fix v :: nat assume hv: "v < 2 ^ k"
      have v1: "set_bits_nat b (take (Suc k) qs) v = set_bits_nat b (take k qs) v"
        using tk_eq set_app_snoc[of b "qs ! k" v] hv qk_n qk_f by (simp add: fun_upd_idem)
      have v2: "set_bits_nat b (take (Suc k) qs) (v + 2 ^ k) = (set_bits_nat b (take k qs) v)(qs ! k := True)"
        using tk_eq set_app_snoc[of b "qs ! k" "v + 2 ^ k"] hv by simp
      show "ket (set_bits_nat b (take k qs) v) b' + ket ((set_bits_nat b (take k qs) v)(qs ! k := True)) b' =
            ket (set_bits_nat b (take (Suc k) qs) v) b' + ket (set_bits_nat b (take (Suc k) qs) (v + 2 ^ k)) b'"
        using v1 v2 by simp
    qed
    have "(\<Sum>v < 2 ^ k. ket (set_bits_nat b (take k qs) v) b' +
                        ket ((set_bits_nat b (take k qs) v)(qs ! k := True)) b') =
          (\<Sum>v < 2 ^ k. ket (set_bits_nat b (take (Suc k) qs) v) b' +
                        ket (set_bits_nat b (take (Suc k) qs) (v + 2 ^ k)) b')"
      by (rule sum.cong[OF refl]) (simp add: eq_terms)
    also have "... = (\<Sum>u < 2 ^ Suc k. ket (set_bits_nat b (take (Suc k) qs) u) b')"
      by (rule split_sum[symmetric])
    finally have s_eq:
      "(\<Sum>v < 2 ^ k. ket (set_bits_nat b (take k qs) v) b' +
                     ket ((set_bits_nat b (take k qs) v)(qs ! k := True)) b') =
       (\<Sum>u < 2 ^ Suc k. ket (set_bits_nat b (take (Suc k) qs) u) b')" .
    show "(1 / complex_of_real (sqrt (2 ^ Suc k))) *
            (\<Sum>v < 2 ^ k. ket (set_bits_nat b (take k qs) v) b' +
                           ket ((set_bits_nat b (take k qs) v)(qs ! k := True)) b') =
          (1 / complex_of_real (sqrt (2 ^ Suc k))) *
            (\<Sum>u < 2 ^ Suc k. ket (set_bits_nat b (take (Suc k) qs) u) b')"
      by (simp add: s_eq)
  qed
  finally show ?case .
qed

definition bool_bit :: "bool \<Rightarrow> nat" where
  "bool_bit x = (if x then 1 else 0)"

definition maj3 :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "maj3 x y z \<longleftrightarrow> (x \<and> y) \<or> (x \<and> z) \<or> (y \<and> z)"

lemma maj3_eq_div2:
  "bool_bit (maj3 x y z) = (bool_bit x + bool_bit y + bool_bit z) div 2"
  by (cases x; cases y; cases z) (simp_all add: maj3_def bool_bit_def)

lemma xor3_eq_mod2:
  "bool_bit (x \<noteq> (y \<noteq> z)) = (bool_bit x + bool_bit y + bool_bit z) mod 2"
  by (cases x; cases y; cases z) (simp_all add: bool_bit_def)

lemma apply_gates_maj_gates:
  assumes "distinct [c, b, a]"
  shows "apply_gates (maj_gates c b a) (ket s) =
         ket (s(b := s b \<noteq> s a, c := s c \<noteq> s a, a := maj3 (s a) (s b) (s c)))"
proof -
  from assms have cb: "c \<noteq> b" and ca: "c \<noteq> a" and ba: "b \<noteq> a" by simp_all
  show ?thesis
    unfolding maj_gates_def
    using cb ca ba
    by (cases "s a"; cases "s b"; cases "s c")
       (simp_all, (rule arg_cong[of _ _ ket], intro ext, simp add: maj3_def fun_upd_def)+)
qed

lemma apply_gates_uma_gates:
  assumes "distinct [c, b, a]"
  shows "apply_gates (uma_gates c b a)
           (ket (s(b := s b \<noteq> s a, c := s c \<noteq> s a, a := maj3 (s a) (s b) (s c)))) =
         ket (s(b := s b \<noteq> (s a \<noteq> s c)))"
proof -
  from assms have cb: "c \<noteq> b" and ca: "c \<noteq> a" and ba: "b \<noteq> a" by simp_all
  show ?thesis
    unfolding uma_gates_def
    using cb ca ba
    by (cases "s a"; cases "s b"; cases "s c")
       (simp_all add: maj3_def, (intro arg_cong[where f=ket] ext, auto simp: fun_upd_def)+)
qed

lemma apply_gates_cuccaro_rec:
  assumes "length bs = length as" and "bs \<noteq> []" and "distinct (c # bs @ as)"
  shows "apply_gates (cuccaro_rec c bs as) (ket s) =
         ket (set_bits_nat s bs (read_bits_nat s bs + read_bits_nat s as + bool_bit (s c)))"
  using assms
proof (induction bs arbitrary: c as s)
  case Nil then show ?case by simp
next
  case (Cons b bs)
  from Cons.prems(1) obtain a as' where as_eq: "as = a # as'" and len: "length bs = length as'"
    by (cases as) auto
  from Cons.prems(3) as_eq have dist: "distinct (c # b # bs @ a # as')" by simp
  have d3: "distinct [c, b, a]" using dist by auto
  show ?case
  proof (cases bs)
    case Nil
    with len have as'_nil: "as' = []" by simp
    from d3 have cb: "c \<noteq> b" and ca: "c \<noteq> a" and ba: "b \<noteq> a" by simp_all
      show ?thesis
        using Nil as_eq as'_nil cb ca ba
        by (cases "s b"; cases "s a"; cases "s c")
           (simp_all add: bool_bit_def, (intro arg_cong[where f=ket] ext, auto simp: fun_upd_def)+)
  next
    case (Cons b' bs'')
    from len Cons obtain a' as'' where as'_eq: "as' = a' # as''" by (cases as') auto
    have drec: "distinct (a # bs @ as')" using dist by auto
    let ?s1 = "s(b := s b \<noteq> s a, c := s c \<noteq> s a, a := maj3 (s a) (s b) (s c))"
    have b1_a: "a \<notin> set bs" and b1_b: "b \<notin> set bs" and b1_c: "c \<notin> set bs"
      using dist by auto
    have a_in: "a \<notin> set as'" and b_in: "b \<notin> set as'" and c_in: "c \<notin> set as'"
      using dist by auto
    have r_bs: "read_bits_nat ?s1 bs = read_bits_nat s bs"
      by (rule read_bits_nat_cong) (use b1_a b1_b b1_c in auto)
    have r_as: "read_bits_nat ?s1 as' = read_bits_nat s as'"
      by (rule read_bits_nat_cong) (use a_in b_in c_in in auto)
    let ?carry1 = "maj3 (s a) (s b) (s c)"
    let ?sum_hi = "read_bits_nat s bs + read_bits_nat s as' + bool_bit ?carry1"
    let ?s2 = "set_bits_nat ?s1 bs ?sum_hi"
    have upd_comm_rs: "\<And>f (rs :: nat list) k q v. q \<notin> set rs \<Longrightarrow> (set_bits_nat f rs k)(q := v) = set_bits_nat (f(q := v)) rs k"
    proof -
      fix f and rs :: "nat list" and k q v assume "q \<notin> set rs"
      then show "(set_bits_nat f rs k)(q := v) = set_bits_nat (f(q := v)) rs k"
      proof (induction rs arbitrary: f k)
        case Nil then show ?case by simp
      next
        case (Cons r rs')
        then have ne: "q \<noteq> r" and qrs: "q \<notin> set rs'" by simp_all
        have tw: "f(r := odd k, q := v) = f(q := v, r := odd k)" by (intro ext) (use ne in auto)
        show ?case by (simp only: set_bits_nat.simps Cons.IH[OF qrs] tw)
      qed
    qed
    have upd_s2: "?s2 = (set_bits_nat s bs ?sum_hi)(b := s b \<noteq> s a, c := s c \<noteq> s a, a := ?carry1)"
      using b1_a b1_b b1_c by (simp add: upd_comm_rs)
    have s2_eq: "?s2 = (set_bits_nat s bs ?sum_hi)
                       (b := (set_bits_nat s bs ?sum_hi) b \<noteq> (set_bits_nat s bs ?sum_hi) a,
                        c := (set_bits_nat s bs ?sum_hi) c \<noteq> (set_bits_nat s bs ?sum_hi) a,
                        a := maj3 ((set_bits_nat s bs ?sum_hi) a)
                                  ((set_bits_nat s bs ?sum_hi) b)
                                  ((set_bits_nat s bs ?sum_hi) c))"
      using upd_s2 b1_a b1_b b1_c by simp
    have step_eq: "cuccaro_rec c (b # bs) as = maj_gates c b a @ cuccaro_rec a bs as' @ uma_gates c b a"
      using as_eq Cons as'_eq by simp
    have bs_ne: "bs \<noteq> []" using Cons by simp
    have "apply_gates (cuccaro_rec c (b # bs) as) (ket s) =
          apply_gates (uma_gates c b a) (apply_gates (cuccaro_rec a bs as') (ket ?s1))"
      using step_eq by (simp add: apply_gates_maj_gates[OF d3])
    also have "... = apply_gates (uma_gates c b a) (ket ?s2)"
      by (subst Cons.IH[OF len bs_ne drec, of ?s1]) (simp only: r_bs r_as fun_upd_same)
    also have "... = ket ((set_bits_nat s bs ?sum_hi)(b := s b \<noteq> (s a \<noteq> s c)))"
      using s2_eq apply_gates_uma_gates[OF d3, of "set_bits_nat s bs ?sum_hi"] b1_a b1_b b1_c
      by simp
    also have "... = ket (set_bits_nat s (b # bs)
                       (read_bits_nat s (b # bs) + read_bits_nat s as + bool_bit (s c)))"
    proof -
      let ?tot = "read_bits_nat s (b # bs) + read_bits_nat s as + bool_bit (s c)"
      have tot_eq: "?tot = (bool_bit (s b) + bool_bit (s a) + bool_bit (s c)) +
                          2 * (read_bits_nat s bs + read_bits_nat s as')"
        using as_eq by (simp add: bool_bit_def algebra_simps)
      have odd_eq: "odd ?tot = (s b \<noteq> (s a \<noteq> s c))"
        using tot_eq xor3_eq_mod2[of "s b" "s a" "s c"]
        by (cases "s b"; cases "s a"; cases "s c")
           (simp_all add: bool_bit_def odd_iff_mod_2_eq_one)
      have div_eq: "?tot div 2 = ?sum_hi"
        using tot_eq maj3_eq_div2[of "s a" "s b" "s c"] by simp
      show ?thesis
        using odd_eq div_eq upd_comm_rs[OF b1_b] by simp
    qed
    finally show ?thesis .
  qed
qed

lemma set_bits_nat_upd_comm:
  assumes "q \<notin> set rs"
  shows "(set_bits_nat f rs k)(q := v) = set_bits_nat (f(q := v)) rs k"
  using assms by (induction rs arbitrary: f k) (auto simp: fun_upd_twist)

lemma set_bits_nat_take_outside[simp]:
  "q \<notin> set qs \<Longrightarrow> set_bits_nat b (take k qs) n q = b q"
  by (rule set_bits_nat_outside) (auto dest: in_set_takeD)

lemma set_bits_nat_cong_at:
  assumes "q \<in> set qs \<or> b1 q = b2 q"
  shows "set_bits_nat b1 qs n q = set_bits_nat b2 qs n q"
  using assms
proof (induction qs arbitrary: b1 b2 n)
  case Nil then show ?case by simp
next
  case (Cons a qs)
  show ?case
  proof (cases "q \<in> set qs")
    case True
    then show ?thesis using Cons.IH[OF disjI1[OF True]] by (simp only: set_bits_nat.simps)
  next
    case False
    with Cons.prems have eq: "(b1(a := odd n)) q = (b2(a := odd n)) q" by auto
    show ?thesis
      by (simp only: set_bits_nat.simps, rule Cons.IH, rule disjI2, rule eq)
  qed
qed

lemma set_bits_nat_cong_out:
  assumes "(\<forall>q. q \<notin> set rs \<longrightarrow> f1 q = f2 q)"
  shows "(\<forall>q. q \<notin> set rs \<longrightarrow> set_bits_nat f1 rs k q = set_bits_nat f2 rs k q)"
  using assms by simp

lemma read_bits_nat_div_pow:
  "read_bits_nat b qs div 2 ^ i = read_bits_nat b (drop i qs)"
proof (induction i arbitrary: qs)
  case 0 then show ?case by simp
next
  case (Suc i)
  show ?case
  proof (cases qs)
    case Nil then show ?thesis by simp
  next
    case (Cons q qs')
    show ?thesis using Cons Suc.IH[of qs'] by (simp add: div_mult2_eq)
  qed
qed

lemma nat_bit_read_bits_nat[simp]:
  assumes "i < length qs"
  shows "nat_bit (read_bits_nat b qs) i = b (qs ! i)"
proof -
  have dr: "drop i qs = qs ! i # drop (Suc i) qs" by (simp add: Cons_nth_drop_Suc[OF assms])
  show ?thesis
    using read_bits_nat_div_pow[of b qs i] dr
    by (simp add: nat_bit_def)
qed

lemma sign_ext_bit_eq_nat_bit:
  assumes "src \<noteq> []" and "i < w"
  shows "(if i < length src then s (src ! i) else s (last src)) =
         nat_bit (nat (read_bits_int s src mod 2 ^ w)) i"
proof -
  let ?ws = "length src"
  let ?n = "read_bits_nat s src"
  have ws1: "?ws \<ge> 1" using assms(1) by (cases src) auto
  have last_eq: "last src = src ! (?ws - 1)" using assms(1) by (simp add: last_conv_nth)
  have n_lt: "?n < 2 ^ ?ws" by (rule read_bits_nat_lt)
  have two_ws: "(2 :: nat) ^ ?ws = 2 * 2 ^ (?ws - 1)"
    using ws1 by (cases ?ws) auto
  have two_wsi: "(2 :: int) ^ ?ws = 2 * 2 ^ (?ws - 1)"
    by (rule two_pow_pred_twice[OF ws1])
  have msb_eq: "s (last src) = (?n \<ge> 2 ^ (?ws - 1))"
  proof -
    have "s (last src) = nat_bit ?n (?ws - 1)"
      using last_eq nat_bit_read_bits_nat[of "?ws - 1" src s] ws1 by simp
    also have "... = ((?n div 2 ^ (?ws - 1)) mod 2 = 1)" by (simp add: nat_bit_def)
    also have "... = (?n \<ge> 2 ^ (?ws - 1))"
    proof
      assume h: "(?n div 2 ^ (?ws - 1)) mod 2 = 1"
      show "2 ^ (?ws - 1) \<le> ?n"
        using h by (simp add: div_eq_0_iff[symmetric]) (rule ccontr, simp add: div_eq_0_iff)
    next
      assume h: "2 ^ (?ws - 1) \<le> ?n"
      have h1: "?n div 2 ^ (?ws - 1) \<ge> 1"
        using div_le_mono[OF h, of "2 ^ (?ws - 1)"] by simp
      have h2: "?n div 2 ^ (?ws - 1) < 2"
        using n_lt two_ws by (simp add: less_mult_imp_div_less mult.commute)
      show "(?n div 2 ^ (?ws - 1)) mod 2 = 1" using h1 h2 by simp
    qed
    finally show ?thesis .
  qed
  have mod_pow: "int ?n mod (2 ^ w) = int (?n mod 2 ^ w)"
    by (simp add: zmod_int)
  show ?thesis
  proof (cases "s (last src)")
    case False
    with msb_eq have n_lo: "?n < 2 ^ (?ws - 1)" by simp
    have ri: "read_bits_int s src = int ?n"
      using n_lo two_wsi by (simp add: read_bits_int_def smod_bits_def mod_pos_pos_trivial)
    have nat_mod: "nat (read_bits_int s src mod 2 ^ w) = ?n mod 2 ^ w"
      using ri mod_pow by simp
    show ?thesis
    proof (cases "i < ?ws")
      case True
      have "nat_bit (?n mod 2 ^ w) i = nat_bit ?n i"
      proof -
        have eq: "(2 :: nat) ^ w = 2 ^ i * 2 ^ (w - i)"
          using assms(2) by (simp flip: power_add)
        have "(?n mod (2 ^ i * 2 ^ (w - i))) div 2 ^ i = (?n div 2 ^ i) mod 2 ^ (w - i)"
          by (subst mod_mult2_eq) simp
        moreover have "(2 :: nat) dvd 2 ^ (w - i)" using assms(2) by (cases "w - i") auto
        ultimately show ?thesis by (simp add: eq nat_bit_def mod_mod_cancel)
      qed
      then show ?thesis using True nat_mod nat_bit_read_bits_nat[OF True] by simp
    next
      case False
      with n_lo ws1 have n_lt_i: "?n < 2 ^ i"
      proof -
        have "(2 :: nat) ^ (?ws - 1) \<le> 2 ^ i" using False ws1 by (simp add: power_increasing)
        then show ?thesis using n_lo by linarith
      qed
      have "?n mod 2 ^ w < 2 ^ i" using n_lt_i mod_less_eq_dividend[of ?n "2 ^ w"] by linarith
      then show ?thesis using False nat_mod \<open>\<not> s (last src)\<close> by (simp add: nat_bit_def div_eq_0_iff)
    qed
  next
    case True
    with msb_eq have n_hi: "?n \<ge> 2 ^ (?ws - 1)" by simp
    have ri: "read_bits_int s src = int ?n - 2 ^ ?ws"
    proof -
      have "0 \<le> int ?n - 2 ^ (?ws - 1)" using n_hi by (simp add: of_nat_power[symmetric])
      moreover have "int ?n - 2 ^ (?ws - 1) < 2 ^ ?ws"
      proof -
        have p_pos: "(0 :: int) < 2 ^ (?ws - 1)" by simp
        have n_i: "int ?n < (2 :: int) ^ ?ws"
          using n_lt of_nat_less_iff[where 'a=int, of ?n "2 ^ ?ws"]
          by (simp add: of_nat_power)
        show ?thesis using n_i p_pos by linarith
      qed
      ultimately have "(int ?n + 2 ^ (?ws - 1)) mod 2 ^ ?ws = int ?n - 2 ^ (?ws - 1)"
      proof -
        have p_pos: "(0 :: int) < 2 ^ (?ws - 1)" by simp
        have n_i: "int ?n < (2 :: int) ^ ?ws"
          using n_lt of_nat_less_iff[where 'a=int, of ?n "2 ^ ?ws"]
          by (simp add: of_nat_power)
        have h1: "0 \<le> int ?n - 2 ^ (?ws - 1)"
          using n_hi of_nat_le_iff[where 'a=int, of "2 ^ (?ws - 1)" ?n]
          by (simp add: of_nat_power)
        have h2: "int ?n - 2 ^ (?ws - 1) < 2 ^ ?ws"
          using n_i p_pos by linarith
        have eq: "int ?n + 2 ^ (?ws - 1) = (int ?n - 2 ^ (?ws - 1)) + 2 ^ ?ws"
          using two_wsi by linarith
        show ?thesis
          by (subst eq, subst mod_add_self2, rule mod_pos_pos_trivial[OF h1 h2])
      qed
      then show ?thesis using two_wsi by (simp add: read_bits_int_def smod_bits_def)
    qed
    show ?thesis
    proof (cases "w \<le> ?ws")
      case wle: True
      have dvd_w: "(2 :: int) ^ w dvd 2 ^ ?ws" using wle by (rule le_imp_power_dvd)
      have "(int ?n - 2 ^ ?ws) mod 2 ^ w = (int ?n mod 2 ^ w - (2 ^ ?ws) mod 2 ^ w) mod 2 ^ w"
        by (rule mod_diff_eq[symmetric])
      also have "... = int ?n mod 2 ^ w"
        using dvd_w by (simp add: dvd_eq_mod_eq_0)
      finally have "read_bits_int s src mod 2 ^ w = int ?n mod 2 ^ w"
        using ri by simp
      then have nat_mod: "nat (read_bits_int s src mod 2 ^ w) = ?n mod 2 ^ w"
        using mod_pow by simp
      have iw: "i < ?ws" using assms(2) wle by simp
      have "nat_bit (?n mod 2 ^ w) i = nat_bit ?n i"
        using assms(2)
      proof -
        have eq: "(2 :: nat) ^ w = 2 ^ i * 2 ^ (w - i)"
          using assms(2) by (simp flip: power_add)
        have "(?n mod (2 ^ i * 2 ^ (w - i))) div 2 ^ i = (?n div 2 ^ i) mod 2 ^ (w - i)"
          by (subst mod_mult2_eq) simp
        moreover have "(2 :: nat) dvd 2 ^ (w - i)" using assms(2) by (cases "w - i") auto
        ultimately show ?thesis by (simp add: eq nat_bit_def mod_mod_cancel)
      qed
      then show ?thesis using iw nat_mod nat_bit_read_bits_nat[OF iw] by simp
    next
      case wgt: False
      have wlt: "?ws < w" using wgt by simp
      have m_eq: "nat (read_bits_int s src mod 2 ^ w) = ?n + (2 ^ w - 2 ^ ?ws)"
      proof -
        have n_i: "int ?n < (2 :: int) ^ ?ws"
          using n_lt of_nat_less_iff[where 'a=int, of ?n "2 ^ ?ws"]
          by (simp add: of_nat_power)
        have "0 \<le> int ?n + (2 ^ w - 2 ^ ?ws)" and "int ?n + (2 ^ w - 2 ^ ?ws) < 2 ^ w"
          using n_i power_strict_increasing[OF wlt, of "2::int"] by linarith+
        then have "(int ?n - 2 ^ ?ws) mod 2 ^ w = int ?n + (2 ^ w - 2 ^ ?ws)"
          by (subst mod_add_self2[symmetric]) (simp add: mod_pos_pos_trivial algebra_simps)
        then show ?thesis using ri wlt by (simp add: nat_add_distrib nat_diff_distrib nat_power_eq)
      qed
      show ?thesis
      proof (cases "i < ?ws")
        case True
        have dvd_i: "(2 :: nat) ^ Suc i dvd (2 :: nat) ^ w - (2 :: nat) ^ ?ws"
        proof -
          have d1: "2 ^ Suc i dvd (2 :: nat) ^ w" using Suc_leI[OF assms(2)] by (rule le_imp_power_dvd)
          have d2: "2 ^ Suc i dvd (2 :: nat) ^ ?ws" using Suc_leI[OF True] by (rule le_imp_power_dvd)
          show ?thesis by (rule dvd_diff_nat[OF d1 d2])
        qed
        from dvd_i obtain q :: nat where q_eq: "(2 :: nat) ^ w - (2 :: nat) ^ ?ws = q * 2 ^ Suc i"
          by (auto simp: dvd_def mult.commute)
        have "nat_bit (?n + (2 ^ w - 2 ^ ?ws)) i = nat_bit ?n i"
          using q_eq by (simp add: nat_bit_def div_add1_eq)
        then show ?thesis using True m_eq nat_bit_read_bits_nat[OF True] by simp
      next
        case False
        have n_lt_i: "?n < 2 ^ i"
        proof -
          have "(2 :: nat) ^ ?ws \<le> 2 ^ i" using False by (simp add: power_increasing)
          then show ?thesis using n_lt by linarith
        qed
        have h_sub: "(2 :: nat) ^ ?ws \<le> 2 ^ i" using False by (simp add: power_increasing)
        have h_div_w: "(2 :: nat) ^ w div 2 ^ i = 2 ^ (w - i)"
        proof -
          have "(2 :: nat) ^ w = 2 ^ (w - i) * 2 ^ i"
            using assms(2) by (simp flip: power_add)
          then show ?thesis by simp
        qed
        have h_div: "(?n + (2 ^ w - 2 ^ ?ws)) div 2 ^ i = 2 ^ (w - i) - 1"
        proof -
          have le1: "(2 :: nat) ^ i - (2 :: nat) ^ ?ws < (2 :: nat) ^ i" using h_sub by simp
          have eq1: "(2 :: nat) ^ w - (2 :: nat) ^ ?ws = (2 ^ (w - i) - 1) * 2 ^ i + (2 ^ i - 2 ^ ?ws)"
          proof -
            have p1: "2 ^ (w - i) * 2 ^ i = (2 :: nat) ^ w"
              using assms(2) by (simp flip: power_add)
            have p2: "1 \<le> (2 :: nat) ^ (w - i)" by simp
            have p3: "(2 :: nat) ^ i \<le> 2 ^ w" using assms(2) by (simp add: power_increasing)
            show ?thesis using p1 p2 p3 h_sub by (simp add: diff_mult_distrib)
          qed
          have rem_lt: "?n + (2 ^ i - 2 ^ ?ws) < 2 ^ i"
            using n_lt h_sub by linarith
          have eq2: "?n + (2 ^ w - 2 ^ ?ws) = (2 ^ (w - i) - 1) * 2 ^ i + (?n + (2 ^ i - 2 ^ ?ws))"
            using eq1 by simp
          show ?thesis by (subst eq2, simp add: rem_lt)
        qed
        have odd_val: "(2 ^ (w - i) - 1) mod 2 = (1 :: nat)"
        proof -
          obtain m where wm: "w - i = Suc m" using assms(2) by (cases "w - i") auto
          have pos: "(1 :: nat) \<le> 2 ^ m" by simp
          have eq: "2 * (2 :: nat) ^ m - 1 = 2 * (2 ^ m - 1) + 1" using pos by linarith
          show ?thesis by (simp only: wm power_Suc, subst eq, simp)
        qed
        show ?thesis using False m_eq h_div odd_val \<open>s (last src)\<close> by (simp add: nat_bit_def)
      qed
    qed
  qed
qed

lemma set_bits_nat_cuccaro_eq_set_bits_int:
  assumes "distinct bs" and "length as = length bs" and "bs \<noteq> []"
  shows "set_bits_nat s bs (read_bits_nat s bs + read_bits_nat s as) =
         set_bits_int s bs (read_bits_int s bs + read_bits_int s as)"
proof -
  let ?w = "length bs"
  have mod_eq: "((read_bits_int s bs + read_bits_int s as) mod 2 ^ ?w) =
                int ((read_bits_nat s bs + read_bits_nat s as) mod 2 ^ ?w)"
  proof -
    have "read_bits_int s bs mod 2 ^ ?w = int (read_bits_nat s bs) mod 2 ^ ?w"
      by (simp add: read_bits_int_def smod_bits_def mod_diff_left_eq mod_add_right_eq)
    moreover have "read_bits_int s as mod 2 ^ ?w = int (read_bits_nat s as) mod 2 ^ ?w"
      using assms(2) by (simp add: read_bits_int_def smod_bits_def mod_diff_left_eq mod_add_right_eq)
    ultimately have "(read_bits_int s bs + read_bits_int s as) mod 2 ^ ?w =
                     (int (read_bits_nat s bs) + int (read_bits_nat s as)) mod 2 ^ ?w"
      by (metis mod_add_eq)
    also have "... = int ((read_bits_nat s bs + read_bits_nat s as) mod 2 ^ ?w)"
      by (simp add: zmod_int)
    finally show ?thesis .
  qed
  show ?thesis
    using mod_eq set_bits_nat_mod[of s bs "read_bits_nat s bs + read_bits_nat s as"]
    by (simp add: set_bits_int_def)
qed

lemma apply_gates_cuccaro_rec_int:
  assumes "length bs = length as" and "bs \<noteq> []" and "distinct (c # bs @ as)" and "\<not> s c"
  shows "apply_gates (cuccaro_rec c bs as) (ket s) =
         ket (set_bits_int s bs (read_bits_int s bs + read_bits_int s as))"
  using apply_gates_cuccaro_rec[OF assms(1-3), of s] assms(4)
        set_bits_nat_cuccaro_eq_set_bits_int[of bs as s] assms(1-3)
  by (simp add: bool_bit_def)

lemma smod_bits_add_right_mod[simp]:
  "(a + smod_bits w b) mod 2 ^ w = (a + b) mod 2 ^ w"
proof -
  let ?M = "(2 :: int) ^ w" and ?H = "(2 :: int) ^ (w - 1)"
  have "(a + ((b + ?H) mod ?M - ?H)) mod ?M = ((a - ?H) + (b + ?H) mod ?M) mod ?M"
    by (simp add: algebra_simps)
  also have "... = ((a - ?H) + (b + ?H)) mod ?M"
    by (simp add: mod_add_right_eq)
  also have "... = (a + b) mod ?M" by simp
  finally show ?thesis by (simp add: smod_bits_def)
qed

lemma smod_bits_diff_right_mod[simp]:
  "(a - smod_bits w b) mod 2 ^ w = (a - b) mod 2 ^ w"
proof -
  let ?M = "(2 :: int) ^ w" and ?H = "(2 :: int) ^ (w - 1)"
  have "(a - ((b + ?H) mod ?M - ?H)) mod ?M = ((a + ?H) - (b + ?H) mod ?M) mod ?M"
    by (simp add: algebra_simps)
  also have "... = ((a + ?H) - (b + ?H)) mod ?M"
    by (simp add: mod_diff_right_eq)
  also have "... = (a - b) mod ?M" by simp
  finally show ?thesis by (simp add: smod_bits_def)
qed

lemma smod_bits_add_left_mod[simp]:
  "(smod_bits w a + b) mod 2 ^ w = (a + b) mod 2 ^ w"
  using smod_bits_add_right_mod[of b w a] by (simp add: add.commute)

lemma smod_bits_diff_left_mod[simp]:
  "(smod_bits w a - b) mod 2 ^ w = (a - b) mod 2 ^ w"
  using smod_bits_add_left_mod[of w a "- b"] by simp

lemma apply_gates_cuccaro_rec_rev_int:
  assumes "length bs = length as" and "bs \<noteq> []" and "distinct (c # bs @ as)" and "\<not> s c"
  shows "apply_gates (rev_gate_list (cuccaro_rec c bs as)) (ket s) =
         ket (set_bits_int s bs (read_bits_int s bs - read_bits_int s as))"
proof -
  let ?s' = "set_bits_int s bs (read_bits_int s bs - read_bits_int s as)"
  have wf_c: "\<forall>g \<in> set (cuccaro_rec c bs as). distinct (gate_wires g)"
  proof -
    let ?S = "insert c (set bs \<union> set as)"
    let ?n = "Suc (Max ?S)"
    have bound: "\<forall>q \<in> ?S. q < ?n"
      by (auto simp: less_Suc_eq_le intro!: Max_ge)
    show ?thesis
      using wf_cuccaro_rec[OF assms(1,3), of ?n] bound
      by (auto simp: wf_circ_gate_def)
  qed
  have c_f: "\<not> ?s' c" using assms(3,4) by simp
  have r_as: "read_bits_int ?s' as = read_bits_int s as"
  proof (rule read_bits_int_cong, rule ballI)
    fix q assume hq: "q \<in> set as"
    have "q \<notin> set bs" using assms(3) hq by (auto simp: distinct_append)
    then show "?s' q = s q" by simp
  qed
  have r_bs: "read_bits_int ?s' bs = smod_bits (length bs) (read_bits_int s bs - read_bits_int s as)"
    using assms(3) by simp
  have fwd: "apply_gates (cuccaro_rec c bs as) (ket ?s') = ket s"
  proof -
    have "set_bits_int ?s' bs (read_bits_int ?s' bs + read_bits_int ?s' as) =
          set_bits_int s bs (read_bits_int s bs)"
    proof -
      have smod_add: "(smod_bits (length bs) (read_bits_int s bs - read_bits_int s as) + read_bits_int s as) mod 2 ^ length bs =
                      read_bits_int s bs mod 2 ^ length bs"
      proof -
        let ?M = "(2 :: int) ^ length bs"
        let ?H = "(2 :: int) ^ (length bs - 1)"
        have "(read_bits_int s bs - read_bits_int s as + ?H) mod ?M - ?H + read_bits_int s as =
              ((read_bits_int s bs - read_bits_int s as + ?H) mod ?M) + (read_bits_int s as - ?H)"
          by simp
        then have "((read_bits_int s bs - read_bits_int s as + ?H) mod ?M - ?H + read_bits_int s as) mod ?M =
                   ((read_bits_int s bs - read_bits_int s as + ?H) + (read_bits_int s as - ?H)) mod ?M"
          by (simp only: add_diff_eq[symmetric] add.assoc mod_add_left_eq)
        also have "... = read_bits_int s bs mod ?M" by simp
        finally show ?thesis by (simp add: smod_bits_def)
      qed
      show ?thesis
        using r_bs r_as smod_add assms(3)
        by (simp add: set_bits_int_def set_bits_nat_overwrite)
    qed
    also have "... = s"
    proof -
      have bs_ge: "length bs \<ge> 1" using assms(2) by (cases bs) auto
      show ?thesis by (simp add: set_bits_int_read_bits_int[OF bs_ge])
    qed
    finally show ?thesis
      using apply_gates_cuccaro_rec_int[where c=c and bs=bs and as=as and s="?s'", OF assms(1-3) c_f] by simp
  qed
  show ?thesis
    using apply_gates_inverse[OF wf_c, of "ket ?s'"] fwd by simp
qed

lemma apply_gates_copy_signed_gates:
  assumes "src \<noteq> []" and "dst \<noteq> []" and "distinct dst"
    and "set src \<inter> set dst = {}" and "\<forall>q \<in> set dst. \<not> s q"
  shows "apply_gates (copy_signed_gates src dst) (ket s) =
         ket (set_bits_int s dst (read_bits_int s src))"
proof -
  have step: "\<And>m. m \<le> length dst \<Longrightarrow>
    apply_gates (map (\<lambda>i. GCX (if i < length src then src ! i else last src) (dst ! i)) [0..<m]) (ket s) =
    ket (set_bits_nat s (take m dst) (nat (read_bits_int s src mod 2 ^ length dst)))"
  proof -
    fix m assume "m \<le> length dst"
    then show "apply_gates (map (\<lambda>i. GCX (if i < length src then src ! i else last src) (dst ! i)) [0..<m]) (ket s) =
               ket (set_bits_nat s (take m dst) (nat (read_bits_int s src mod 2 ^ length dst)))"
    proof (induction m)
      case 0 then show ?case by simp
    next
      case (Suc m)
      let ?src_m = "if m < length src then src ! m else last src"
      let ?st_m = "set_bits_nat s (take m dst) (nat (read_bits_int s src mod 2 ^ length dst))"
      have mlt: "m < length dst" using Suc.prems by simp
      have tk: "take (Suc m) dst = take m dst @ [dst ! m]" by (simp add: take_Suc_conv_app_nth[OF mlt])
      have sm_in: "?src_m \<in> set src" using assms(1) by (auto simp: last_in_set)
      have dm_in: "dst ! m \<in> set dst" using mlt by simp
      have ne: "?src_m \<noteq> dst ! m" using sm_in dm_in assms(4) by auto
      have sm_n_tk: "?src_m \<notin> set (take m dst)"
        using sm_in assms(4) by (auto dest!: in_set_takeD)
      have dm_f: "\<not> ?st_m (dst ! m)"
      proof -
        have "distinct (take m dst @ [dst ! m])"
          using distinct_take[OF assms(3), of "Suc m"] tk by simp
        then have "dst ! m \<notin> set (take m dst)" by simp
        then show ?thesis using assms(5) dm_in by simp
      qed
      have sm_val: "?st_m ?src_m = nat_bit (nat (read_bits_int s src mod 2 ^ length dst)) m"
      proof -
        have h1: "?st_m ?src_m = s ?src_m" using sm_n_tk by simp
        have h2: "s ?src_m = (if m < length src then s (src ! m) else s (last src))" by simp
        show ?thesis using h1 h2 sign_ext_bit_eq_nat_bit[OF assms(1) mlt, of s] by simp
      qed
      have upd_res: "(if ?st_m ?src_m then ?st_m(dst ! m := \<not> ?st_m (dst ! m)) else ?st_m) =
                     set_bits_nat s (take (Suc m) dst) (nat (read_bits_int s src mod 2 ^ length dst))"
        using dm_f sm_val tk set_bits_nat_snoc[of s "take m dst" "dst ! m" "nat (read_bits_int s src mod 2 ^ length dst)"] mlt
        by (auto simp: fun_upd_idem)
      show ?case
        using Suc.IH Suc.prems ne upd_res
        by (simp add: apply_gate_GCX_ket)
    qed
  qed
  show ?thesis
    using step[OF le_refl] by (simp add: copy_signed_gates_def set_bits_int_def)
qed

lemma apply_gates_add_const_gates:
  assumes "acc \<noteq> []" and "length tmp = length acc" and "distinct (carry_q # acc @ tmp)"
    and "\<not> s carry_q" and "\<forall>q \<in> set tmp. \<not> s q"
  shows "apply_gates (add_const_gates acc c tmp carry_q) (ket s) =
         ket (set_bits_int s acc (read_bits_int s acc + c))"
proof (cases "c mod 2 ^ length acc = 0")
  case True
  have mod_eq: "(read_bits_int s acc + c) mod 2 ^ length acc = read_bits_int s acc mod 2 ^ length acc"
    by (subst mod_add_right_eq[symmetric]) (simp add: True)
  have acc_ge: "length acc \<ge> 1" using assms(1) by (cases acc) auto
  have "set_bits_int s acc (read_bits_int s acc + c) = set_bits_int s acc (read_bits_int s acc)"
    using mod_eq by (simp add: set_bits_int_def)
  also have "... = s" using acc_ge by (simp add: set_bits_int_read_bits_int)
  finally show ?thesis using True by (simp add: add_const_gates_def)
next
  case False
  let ?lgs = "load_const_gates tmp c"
  have dt: "distinct tmp" using assms(3) by simp
  have wf_l: "\<forall>g \<in> set ?lgs. distinct (gate_wires g)"
  proof -
    let ?n = "Suc (Max (insert 0 (set tmp)))"
    have bound: "set tmp \<subseteq> {..<?n}" by (auto simp: less_Suc_eq_le intro!: Max_ge)
    show ?thesis
      using wf_load_const_gates[OF dt bound, of _ c]
      by (auto simp: wf_circ_gate_def)
  qed
  let ?s1 = "set_bits_int s tmp c"
  have s1_c: "\<not> ?s1 carry_q" using assms(3,4) by simp
  have s1_acc: "read_bits_int ?s1 acc = read_bits_int s acc"
  proof (rule read_bits_int_cong, rule ballI)
    fix q assume hq: "q \<in> set acc"
    have "q \<notin> set tmp" using assms(3) hq by (auto simp: distinct_append)
    then show "?s1 q = s q" by simp
  qed
  have s1_tmp: "read_bits_int ?s1 tmp = smod_bits (length acc) c"
    using dt assms(2) by simp
  let ?s2 = "set_bits_int ?s1 acc (read_bits_int s acc + c)"
  have s2_eq: "?s2 = set_bits_int (set_bits_int s acc (read_bits_int s acc + c)) tmp c"
    using assms(3) by (simp add: set_bits_int_def set_bits_nat_comm)
  have s2_acc_f: "\<forall>q \<in> set tmp. \<not> set_bits_int s acc (read_bits_int s acc + c) q"
  proof
    fix q assume hq: "q \<in> set tmp"
    have "q \<notin> set acc" using assms(3) hq by (auto simp: distinct_append)
    then show "\<not> set_bits_int s acc (read_bits_int s acc + c) q" using assms(5) hq by simp
  qed
  have "apply_gates (add_const_gates acc c tmp carry_q) (ket s) =
        apply_gates (rev_gate_list ?lgs) (apply_gates (cuccaro_rec carry_q acc tmp) (ket ?s1))"
    using False apply_gates_load_const_gates[OF dt assms(5), of c]
    by (simp add: add_const_gates_def Let_def)
  also have "... = apply_gates (rev_gate_list ?lgs) (ket ?s2)"
    using apply_gates_cuccaro_rec_int[where c=carry_q and bs=acc and as=tmp and s="?s1", OF assms(2)[symmetric] assms(1) assms(3) s1_c]
          s1_acc s1_tmp
    by (simp add: set_bits_int_def)
  also have "... = ket (set_bits_int s acc (read_bits_int s acc + c))"
    using s2_eq apply_gates_load_const_gates[OF dt s2_acc_f, of c]
          apply_gates_inverse[OF wf_l, of "ket (set_bits_int s acc (read_bits_int s acc + c))"]
    by simp
  finally show ?thesis .
qed

lemma apply_gates_add_const_gates_rev:
  assumes "acc \<noteq> []" and "length tmp = length acc" and "distinct (carry_q # acc @ tmp)"
    and "\<not> s carry_q" and "\<forall>q \<in> set tmp. \<not> s q"
  shows "apply_gates (rev_gate_list (add_const_gates acc c tmp carry_q)) (ket s) =
         ket (set_bits_int s acc (read_bits_int s acc - c))"
proof -
  let ?s' = "set_bits_int s acc (read_bits_int s acc - c)"
  have wf_a: "\<forall>g \<in> set (add_const_gates acc c tmp carry_q). distinct (gate_wires g)"
  proof -
    let ?S = "insert carry_q (set acc \<union> set tmp)"
    let ?n = "Suc (Max ?S)"
    have bound: "\<forall>q \<in> ?S. q < ?n" by (auto simp: less_Suc_eq_le intro!: Max_ge)
    show ?thesis
      using wf_add_const_gates[OF assms(2,3), of ?n _ c] bound
      by (auto simp: wf_circ_gate_def)
  qed
  have s'_c: "\<not> ?s' carry_q" using assms(3,4) by simp
  have s'_t: "\<forall>q \<in> set tmp. \<not> ?s' q"
  proof
    fix q assume hq: "q \<in> set tmp"
    have "q \<notin> set acc" using assms(3) hq by (auto simp: distinct_append)
    then show "\<not> ?s' q" using assms(5) hq by simp
  qed
  have acc_ge: "length acc \<ge> 1" using assms(1) by (cases acc) auto
  have fwd: "apply_gates (add_const_gates acc c tmp carry_q) (ket ?s') = ket s"
  proof -
    have dt_acc: "distinct acc" using assms(3) by simp
    have s'_acc: "read_bits_int ?s' acc = smod_bits (length acc) (read_bits_int s acc - c)"
      using dt_acc by simp
    have eq_s: "set_bits_int ?s' acc (read_bits_int ?s' acc + c) = s"
    proof -
      let ?M = "(2 :: int) ^ length acc"
      let ?H = "(2 :: int) ^ (length acc - 1)"
      have "set_bits_int ?s' acc (read_bits_int ?s' acc + c) = set_bits_int s acc (read_bits_int s acc)"
        using s'_acc by (simp add: set_bits_int_def set_bits_nat_overwrite[OF dt_acc])
      also have "... = s" using acc_ge by (simp add: set_bits_int_read_bits_int)
      finally show ?thesis .
    qed
    show ?thesis
      using apply_gates_add_const_gates[OF assms(1-3) s'_c s'_t, of c] eq_s by simp
  qed
  show ?thesis
    using apply_gates_inverse[OF wf_a, of "ket ?s'"] fwd by simp
qed

lemma apply_gates_add_signed_gates:
  assumes "src \<noteq> []" and "acc \<noteq> []" and "length tmp = length acc"
    and "distinct (carry_q # acc @ tmp)" and "distinct src"
    and "carry_q \<notin> set src"
    and "set src \<inter> set acc = {}" and "set src \<inter> set tmp = {}"
    and "\<not> s carry_q" and "\<forall>q \<in> set tmp. \<not> s q"
  shows "apply_gates (add_signed_gates acc src tmp carry_q) (ket s) =
         ket (set_bits_int s acc (read_bits_int s acc + read_bits_int s src))"
proof (cases "length src = length acc")
  case True
  have d_src: "distinct (carry_q # acc @ src)"
    using assms(4-7) by auto
  show ?thesis
    using True apply_gates_cuccaro_rec_int[where c=carry_q and bs=acc and as=src and s=s]
          True[symmetric] assms(2) d_src assms(9)
    by (simp add: add_signed_gates_def)
next
  case False
  let ?cgs = "copy_signed_gates src tmp"
  have dt: "distinct tmp" using assms(4) by simp
  have t_ne: "tmp \<noteq> []" using assms(2,3) by auto
  have wf_c: "\<forall>g \<in> set ?cgs. distinct (gate_wires g)"
  proof -
    let ?n = "Suc (Max (set src \<union> set tmp))"
    have b1: "set src \<subseteq> {..<?n}" and b2: "set tmp \<subseteq> {..<?n}"
      by (auto simp: less_Suc_eq_le intro!: Max_ge)
    show ?thesis
      using wf_copy_signed_gates[OF assms(1) b1 b2 assms(8)]
      by (auto simp: wf_circ_gate_def)
  qed
  let ?s1 = "set_bits_int s tmp (read_bits_int s src)"
  have s1_c: "\<not> ?s1 carry_q" using assms(4,9) by simp
  have s1_acc: "read_bits_int ?s1 acc = read_bits_int s acc"
  proof (rule read_bits_int_cong, rule ballI)
    fix q assume hq: "q \<in> set acc"
    have "q \<notin> set tmp" using assms(4) hq by (auto simp: distinct_append)
    then show "?s1 q = s q" by simp
  qed
  have s1_tmp: "read_bits_int ?s1 tmp = smod_bits (length acc) (read_bits_int s src)"
    using dt assms(3) by simp
  let ?res = "set_bits_int s acc (read_bits_int s acc + read_bits_int s src)"
  have res_src: "read_bits_int ?res src = read_bits_int s src"
  proof (rule read_bits_int_cong, rule ballI)
    fix q assume hq: "q \<in> set src"
    have "q \<notin> set acc" using assms(7) hq by auto
    then show "?res q = s q" by simp
  qed
  have res_tmp_f: "\<forall>q \<in> set tmp. \<not> ?res q"
  proof
    fix q assume hq: "q \<in> set tmp"
    have "q \<notin> set acc" using assms(4) hq by (auto simp: distinct_append)
    then show "\<not> ?res q" using assms(10) hq by simp
  qed
  have s2_eq: "set_bits_int ?s1 acc (read_bits_int s acc + read_bits_int s src) =
               set_bits_int ?res tmp (read_bits_int ?res src)"
    using assms(4) res_src by (simp add: set_bits_int_def set_bits_nat_comm)
  have "apply_gates (add_signed_gates acc src tmp carry_q) (ket s) =
        apply_gates (rev_gate_list ?cgs) (apply_gates (cuccaro_rec carry_q acc tmp) (ket ?s1))"
    using False apply_gates_copy_signed_gates[OF assms(1) t_ne dt assms(8,10)]
    by (simp add: add_signed_gates_def Let_def)
  also have "... = apply_gates (rev_gate_list ?cgs)
                     (ket (set_bits_int ?s1 acc (read_bits_int s acc + read_bits_int s src)))"
    using apply_gates_cuccaro_rec_int[where c=carry_q and bs=acc and as=tmp and s="?s1", OF assms(3)[symmetric] assms(2) assms(4) s1_c]
          s1_acc s1_tmp
    by (simp add: set_bits_int_def)
  also have "... = ket ?res"
    using s2_eq apply_gates_copy_signed_gates[OF assms(1) t_ne dt assms(8) res_tmp_f]
          apply_gates_inverse[OF wf_c, of "ket ?res"]
    by simp
  finally show ?thesis .
qed

lemma apply_gates_sub_signed_gates:
  assumes "src \<noteq> []" and "acc \<noteq> []" and "length tmp = length acc"
    and "distinct (carry_q # acc @ tmp)" and "distinct src"
    and "carry_q \<notin> set src"
    and "set src \<inter> set acc = {}" and "set src \<inter> set tmp = {}"
    and "\<not> s carry_q" and "\<forall>q \<in> set tmp. \<not> s q"
  shows "apply_gates (sub_signed_gates acc src tmp carry_q) (ket s) =
         ket (set_bits_int s acc (read_bits_int s acc - read_bits_int s src))"
proof (cases "length src = length acc")
  case True
  have d_src: "distinct (carry_q # acc @ src)"
    using assms(4-7) by auto
  show ?thesis
    using True apply_gates_cuccaro_rec_rev_int[where c=carry_q and bs=acc and as=src and s=s]
          True[symmetric] assms(2) d_src assms(9)
    by (simp add: sub_signed_gates_def)
next
  case False
  let ?cgs = "copy_signed_gates src tmp"
  have dt: "distinct tmp" using assms(4) by simp
  have t_ne: "tmp \<noteq> []" using assms(2,3) by auto
  have wf_c: "\<forall>g \<in> set ?cgs. distinct (gate_wires g)"
  proof -
    let ?n = "Suc (Max (set src \<union> set tmp))"
    have b1: "set src \<subseteq> {..<?n}" and b2: "set tmp \<subseteq> {..<?n}"
      by (auto simp: less_Suc_eq_le intro!: Max_ge)
    show ?thesis
      using wf_copy_signed_gates[OF assms(1) b1 b2 assms(8)]
      by (auto simp: wf_circ_gate_def)
  qed
  let ?s1 = "set_bits_int s tmp (read_bits_int s src)"
  have s1_c: "\<not> ?s1 carry_q" using assms(4,9) by simp
  have s1_acc: "read_bits_int ?s1 acc = read_bits_int s acc"
  proof (rule read_bits_int_cong, rule ballI)
    fix q assume hq: "q \<in> set acc"
    have "q \<notin> set tmp" using assms(4) hq by (auto simp: distinct_append)
    then show "?s1 q = s q" by simp
  qed
  have s1_tmp: "read_bits_int ?s1 tmp = smod_bits (length acc) (read_bits_int s src)"
    using dt assms(3) by simp
  let ?res = "set_bits_int s acc (read_bits_int s acc - read_bits_int s src)"
  have res_src: "read_bits_int ?res src = read_bits_int s src"
  proof (rule read_bits_int_cong, rule ballI)
    fix q assume hq: "q \<in> set src"
    have "q \<notin> set acc" using assms(7) hq by auto
    then show "?res q = s q" by simp
  qed
  have res_tmp_f: "\<forall>q \<in> set tmp. \<not> ?res q"
  proof
    fix q assume hq: "q \<in> set tmp"
    have "q \<notin> set acc" using assms(4) hq by (auto simp: distinct_append)
    then show "\<not> ?res q" using assms(10) hq by simp
  qed
  have s2_eq: "set_bits_int ?s1 acc (read_bits_int s acc - read_bits_int s src) =
               set_bits_int ?res tmp (read_bits_int ?res src)"
    using assms(4) res_src by (simp add: set_bits_int_def set_bits_nat_comm)
  have "apply_gates (sub_signed_gates acc src tmp carry_q) (ket s) =
        apply_gates (rev_gate_list ?cgs) (apply_gates (rev_gate_list (cuccaro_rec carry_q acc tmp)) (ket ?s1))"
    using False apply_gates_copy_signed_gates[OF assms(1) t_ne dt assms(8,10)]
    by (simp add: sub_signed_gates_def Let_def)
  also have "... = apply_gates (rev_gate_list ?cgs)
                     (ket (set_bits_int ?s1 acc (read_bits_int s acc - read_bits_int s src)))"
    using apply_gates_cuccaro_rec_rev_int[where c=carry_q and bs=acc and as=tmp and s="?s1", OF assms(3)[symmetric] assms(2) assms(4) s1_c]
          s1_acc s1_tmp
    by (simp add: set_bits_int_def)
  also have "... = ket ?res"
    using s2_eq apply_gates_copy_signed_gates[OF assms(1) t_ne dt assms(8) res_tmp_f]
          apply_gates_inverse[OF wf_c, of "ket ?res"]
    by simp
  finally show ?thesis .
qed

lemma set_bits_nat_shift_zero:
  assumes "distinct tmp" and "j \<le> length tmp" and "\<forall>q \<in> set tmp. \<not> s q"
  shows "set_bits_nat s (drop j tmp) v = set_bits_nat s tmp (v * 2 ^ j)"
proof -
  have len_tk: "length (take j tmp) = j" using assms(2) by simp
  have tk_f: "set_bits_nat s (take j tmp) 0 = s"
    using assms(1,3) set_bits_nat_zero_eq_set_false[of "take j tmp" s]
    by (auto dest!: in_set_takeD simp: distinct_take)
  show ?thesis
    using set_bits_nat_append[of s "take j tmp" "drop j tmp" "v * 2 ^ j"] len_tk tk_f
    by simp
qed

lemma apply_gates_copy_ctrl_shifted_gates:
  assumes "lhs \<noteq> []" and "tmp \<noteq> []" and "distinct tmp"
    and "set lhs \<inter> set tmp = {}" and "ctrl \<notin> set tmp"
    and "\<forall>q \<in> set tmp. \<not> s q" and "j < length tmp"
  shows "apply_gates (copy_ctrl_shifted_gates ctrl lhs tmp j) (ket s) =
         ket (set_bits_int s tmp (if s ctrl then read_bits_int s lhs * 2 ^ j else 0))"
proof (cases "s ctrl")
  case False
  have noop: "\<And>m. m \<le> length tmp - j \<Longrightarrow>
    apply_gates (map (\<lambda>i. let sl = if i < length lhs then lhs ! i else last lhs
                           in if sl = ctrl then GCX sl (tmp ! (i + j))
                              else GCCX ctrl sl (tmp ! (i + j))) [0..<m]) (ket s) = ket s"
  proof -
    fix m assume "m \<le> length tmp - j"
    then show "apply_gates (map (\<lambda>i. let sl = if i < length lhs then lhs ! i else last lhs
                                      in if sl = ctrl then GCX sl (tmp ! (i + j))
                                         else GCCX ctrl sl (tmp ! (i + j))) [0..<m]) (ket s) = ket s"
    proof (induction m)
      case 0 then show ?case by simp
    next
      case (Suc m)
      let ?sl = "if m < length lhs then lhs ! m else last lhs"
      have mlt: "m + j < length tmp" using Suc.prems by simp
      have tm: "tmp ! (m + j) \<in> set tmp" using mlt by simp
      have slm: "?sl \<in> set lhs" using assms(1) by (auto simp: last_in_set)
      have st: "?sl \<noteq> tmp ! (m + j)" using slm tm assms(4) by auto
      have ct: "ctrl \<noteq> tmp ! (m + j)" using tm assms(5) by auto
      show ?case
        using Suc.IH Suc.prems False st ct
        by (cases "?sl = ctrl") (simp_all add: Let_def apply_gate_GCX_ket apply_gate_GCCX_ket)
    qed
  qed
  have s0: "set_bits_int s tmp 0 = s"
    using assms(3,6) set_bits_nat_zero_eq_set_false[OF assms(3), of s]
    by (simp add: set_bits_int_def)
  show ?thesis using False noop[OF le_refl] s0 by (simp add: copy_ctrl_shifted_gates_def)
next
  case True
  have step: "\<And>m. m \<le> length tmp - j \<Longrightarrow>
    apply_gates (map (\<lambda>i. let sl = if i < length lhs then lhs ! i else last lhs
                           in if sl = ctrl then GCX sl (tmp ! (i + j))
                              else GCCX ctrl sl (tmp ! (i + j))) [0..<m]) (ket s) =
    ket (set_bits_nat s (take m (drop j tmp)) (nat (read_bits_int s lhs mod 2 ^ length tmp)))"
  proof -
    fix m assume "m \<le> length tmp - j"
    then show "apply_gates (map (\<lambda>i. let sl = if i < length lhs then lhs ! i else last lhs
                                      in if sl = ctrl then GCX sl (tmp ! (i + j))
                                         else GCCX ctrl sl (tmp ! (i + j))) [0..<m]) (ket s) =
               ket (set_bits_nat s (take m (drop j tmp)) (nat (read_bits_int s lhs mod 2 ^ length tmp)))"
    proof (induction m)
      case 0 then show ?case by simp
    next
      case (Suc m)
      let ?sl = "if m < length lhs then lhs ! m else last lhs"
      let ?n = "nat (read_bits_int s lhs mod 2 ^ length tmp)"
      let ?st_m = "set_bits_nat s (take m (drop j tmp)) ?n"
      have mlt: "m < length (drop j tmp)" using Suc.prems by simp
      have mw: "m < length tmp" using Suc.prems by simp
      have tk: "take (Suc m) (drop j tmp) = take m (drop j tmp) @ [tmp ! (m + j)]"
        using take_Suc_conv_app_nth[OF mlt] nth_drop[of j tmp m] Suc.prems
        by (simp add: add.commute)
      have slm: "?sl \<in> set lhs" using assms(1) by (auto simp: last_in_set)
      have tm: "tmp ! (m + j) \<in> set tmp" using Suc.prems by simp
      have st: "?sl \<noteq> tmp ! (m + j)" using slm tm assms(4) by auto
      have ct: "ctrl \<noteq> tmp ! (m + j)" using tm assms(5) by auto
      have sl_n: "?sl \<notin> set (take m (drop j tmp))"
        using slm assms(4) by (auto dest!: in_set_takeD in_set_dropD)
      have ctrl_n: "ctrl \<notin> set (take m (drop j tmp))"
        using assms(5) by (auto dest!: in_set_takeD in_set_dropD)
      have tm_f: "\<not> ?st_m (tmp ! (m + j))"
      proof -
        have "distinct (take m (drop j tmp) @ [tmp ! (m + j)])"
          using distinct_take[OF distinct_drop[OF assms(3), of j], of "Suc m"] tk by simp
        then have "tmp ! (m + j) \<notin> set (take m (drop j tmp))" by simp
        then show ?thesis using assms(6) tm by simp
      qed
      have sl_v: "?st_m ?sl = nat_bit ?n m"
      proof -
        have h1: "?st_m ?sl = s ?sl" using sl_n by simp
        have h2: "s ?sl = (if m < length lhs then s (lhs ! m) else s (last lhs))" by simp
        show ?thesis using h1 h2 sign_ext_bit_eq_nat_bit[OF assms(1) mw, of s] by simp
      qed
      have ctrl_v: "?st_m ctrl" using ctrl_n True by simp
      have upd_res: "(if ?st_m ?sl then ?st_m(tmp ! (m + j) := \<not> ?st_m (tmp ! (m + j))) else ?st_m) =
                     set_bits_nat s (take (Suc m) (drop j tmp)) ?n"
        using tm_f sl_v tk set_bits_nat_snoc[of s "take m (drop j tmp)" "tmp ! (m + j)" ?n] mlt
        by (auto simp: fun_upd_idem)
      show ?case
        using Suc.IH Suc.prems st ct ctrl_v upd_res
        by (cases "?sl = ctrl") (simp_all add: Let_def apply_gate_GCX_ket apply_gate_GCCX_ket)
    qed
  qed
  have mod_mul: "nat ((read_bits_int s lhs * 2 ^ j) mod 2 ^ length tmp) =
                 (nat (read_bits_int s lhs mod 2 ^ length tmp) * 2 ^ j) mod 2 ^ length tmp"
  proof -
    have "((read_bits_int s lhs * 2 ^ j) mod 2 ^ length tmp) =
          int ((nat (read_bits_int s lhs mod 2 ^ length tmp) * 2 ^ j) mod 2 ^ length tmp)"
    proof -
      have nn: "0 \<le> read_bits_int s lhs mod (2 :: int) ^ length tmp" by simp
      show ?thesis
        by (simp add: of_nat_mod of_nat_mult of_nat_power nn mod_mult_left_eq)
    qed
    then show ?thesis by simp
  qed
  have fin_eq: "set_bits_nat s (drop j tmp) (nat (read_bits_int s lhs mod 2 ^ length tmp)) =
                set_bits_int s tmp (read_bits_int s lhs * 2 ^ j)"
    using set_bits_nat_shift_zero[OF assms(3) less_imp_le[OF assms(7)] assms(6)]
          set_bits_nat_mod[of s tmp "nat (read_bits_int s lhs mod 2 ^ length tmp) * 2 ^ j"]
          mod_mul
    by (simp add: set_bits_int_def)
  show ?thesis
    using True step[OF le_refl] fin_eq
    by (simp add: copy_ctrl_shifted_gates_def)
qed

lemma apply_gates_mul_signed_gates:
  assumes "dst \<noteq> []" and "lhs \<noteq> []" and "rhs \<noteq> []" and "length tmp = length dst"
    and "distinct (carry_q # dst @ tmp)"
    and "set dst \<inter> set lhs = {}" and "set dst \<inter> set rhs = {}"
    and "set tmp \<inter> set lhs = {}" and "set tmp \<inter> set rhs = {}"
    and "carry_q \<notin> set lhs" and "carry_q \<notin> set rhs"
    and "\<not> s carry_q" and "\<forall>q \<in> set tmp. \<not> s q" and "\<forall>q \<in> set dst. \<not> s q"
  shows "apply_gates (mul_signed_gates dst lhs rhs tmp carry_q) (ket s) =
         ket (set_bits_int s dst (read_bits_int s lhs * read_bits_int s rhs))"
proof -
  let ?w = "length dst"
  let ?xl = "read_bits_int s lhs"
  let ?yr = "read_bits_int s rhs"
  let ?n = "nat (?yr mod 2 ^ ?w)"
  have step: "\<And>m. m \<le> ?w \<Longrightarrow>
    apply_gates (concat (map (\<lambda>j. let ctrl = if j < length rhs then rhs ! j else last rhs;
                                      cgs = copy_ctrl_shifted_gates ctrl lhs tmp j
                                  in cgs @ cuccaro_rec carry_q dst tmp @ rev_gate_list cgs) [0..<m])) (ket s) =
    ket (set_bits_int s dst (\<Sum>j < m. if nat_bit ?n j then ?xl * 2 ^ j else 0))"
  proof -
    fix m assume "m \<le> ?w"
    then show "apply_gates (concat (map (\<lambda>j. let ctrl = if j < length rhs then rhs ! j else last rhs;
                                                 cgs = copy_ctrl_shifted_gates ctrl lhs tmp j
                                             in cgs @ cuccaro_rec carry_q dst tmp @ rev_gate_list cgs) [0..<m])) (ket s) =
               ket (set_bits_int s dst (\<Sum>j < m. if nat_bit ?n j then ?xl * 2 ^ j else 0))"
    proof (induction m)
      case 0
      have s0: "set_bits_int s dst 0 = s"
        using assms(5,14) set_bits_nat_zero_eq_set_false[of dst s]
        by (simp add: set_bits_int_def)
      show ?case using s0 by simp
    next
      case (Suc m)
      let ?acc_m = "\<Sum>j < m. if nat_bit ?n j then ?xl * 2 ^ j else 0"
      let ?sm = "set_bits_int s dst ?acc_m"
      let ?ctrl = "if m < length rhs then rhs ! m else last rhs"
      let ?cgs = "copy_ctrl_shifted_gates ?ctrl lhs tmp m"
      let ?add = "if ?sm ?ctrl then ?xl * 2 ^ m else 0"
      have mlt: "m < ?w" using Suc.prems by simp
      have mt: "m < length tmp" using mlt assms(4) by simp
      have dt: "distinct tmp" using assms(5) by simp
      have t_ne: "tmp \<noteq> []" using assms(1,4) by auto
      have cm: "?ctrl \<in> set rhs" using assms(3) by (auto simp: last_in_set)
      have cn_t: "?ctrl \<notin> set tmp" using cm assms(9) by auto
      have cn_d: "?ctrl \<notin> set dst" using cm assms(7) by auto
      have sm_t: "\<forall>q \<in> set tmp. \<not> ?sm q"
      proof
        fix q assume hq: "q \<in> set tmp"
        have "q \<notin> set dst" using assms(5) hq by (auto simp: distinct_append)
        then show "\<not> ?sm q" using assms(13) hq by simp
      qed
      have sm_c: "\<not> ?sm carry_q" using assms(5,12) by simp
      have sm_lhs: "read_bits_int ?sm lhs = ?xl"
      proof (rule read_bits_int_cong, rule ballI)
        fix q assume hq: "q \<in> set lhs"
        have "q \<notin> set dst" using assms(6) hq by auto
        then show "?sm q = s q" by simp
      qed
      have sm_ctrl: "?sm ?ctrl = nat_bit ?n m"
      proof -
        have h1: "?sm ?ctrl = s ?ctrl" using cn_d by simp
        have h2: "s ?ctrl = (if m < length rhs then s (rhs ! m) else s (last rhs))" by simp
        show ?thesis using h1 h2 sign_ext_bit_eq_nat_bit[OF assms(3) mlt, of s] by simp
      qed
      have dj_lt: "set lhs \<inter> set tmp = {}" using assms(8) by auto
      have wf_c: "\<forall>g \<in> set ?cgs. distinct (gate_wires g)"
      proof -
        let ?S = "set (carry_q # dst @ lhs @ rhs @ tmp)"
        let ?n = "Suc (Max ?S)"
        have bl: "set lhs \<subseteq> {..<?n}" and bt: "set tmp \<subseteq> {..<?n}"
          by (auto simp: less_Suc_eq_le intro!: Max_ge)
        have hc: "?ctrl < ?n" using cm by (auto simp: less_Suc_eq_le intro!: Max_ge)
        show ?thesis
          using wf_copy_ctrl_shifted_gates[OF assms(2) bl bt hc cn_t dj_lt, of _ m]
          by (auto simp: wf_circ_gate_def)
      qed
      let ?s1 = "set_bits_int ?sm tmp ?add"
      have s1_c: "\<not> ?s1 carry_q" using assms(5) sm_c by simp
      have s1_dst: "read_bits_int ?s1 dst = smod_bits ?w ?acc_m"
      proof -
        have eq: "read_bits_int ?s1 dst = read_bits_int ?sm dst"
        proof (rule read_bits_int_cong, rule ballI)
          fix q assume hq: "q \<in> set dst"
          have "q \<notin> set tmp" using assms(5) hq by (auto simp: distinct_append)
          then show "?s1 q = ?sm q" by simp
        qed
        have dd: "distinct dst" using assms(5) by simp
        show ?thesis using eq dd by simp
      qed
      have s1_tmp: "read_bits_int ?s1 tmp = smod_bits ?w ?add"
        using dt assms(4) by simp
      let ?res = "set_bits_int s dst (?acc_m + ?add)"
      have res_t: "\<forall>q \<in> set tmp. \<not> ?res q"
      proof
        fix q assume hq: "q \<in> set tmp"
        have "q \<notin> set dst" using assms(5) hq by (auto simp: distinct_append)
        then show "\<not> ?res q" using assms(13) hq by simp
      qed
      have res_ctrl: "?res ?ctrl = ?sm ?ctrl" using cn_d by simp
      have res_lhs: "read_bits_int ?res lhs = ?xl"
      proof (rule read_bits_int_cong, rule ballI)
        fix q assume hq: "q \<in> set lhs"
        have "q \<notin> set dst" using assms(6) hq by auto
        then show "?res q = s q" by simp
      qed
      have s2_eq: "set_bits_int ?s1 dst (?acc_m + ?add) =
                   set_bits_int ?res tmp (if ?res ?ctrl then read_bits_int ?res lhs * 2 ^ m else 0)"
      proof -
        have dj: "set tmp \<inter> set dst = {}" using assms(5) by auto
        have dd: "distinct dst" using assms(5) by simp
        have lhs_eq: "set_bits_int ?s1 dst (?acc_m + ?add) = set_bits_int ?res tmp ?add"
          unfolding set_bits_int_def
          by (rule trans[OF set_bits_nat_comm[OF dj]]) (simp only: set_bits_nat_overwrite[OF dd])
        have add_eq: "(if ?res ?ctrl then read_bits_int ?res lhs * 2 ^ m else 0) = ?add"
        proof (rule if_cong[OF res_ctrl _ refl])
          show "read_bits_int ?res lhs * 2 ^ m = read_bits_int s lhs * 2 ^ m"
            by (simp only: res_lhs)
        qed
        show ?thesis using lhs_eq add_eq by simp
      qed
      have "apply_gates (?cgs @ cuccaro_rec carry_q dst tmp @ rev_gate_list ?cgs) (ket ?sm) =
            apply_gates (rev_gate_list ?cgs) (apply_gates (cuccaro_rec carry_q dst tmp) (ket ?s1))"
        using apply_gates_copy_ctrl_shifted_gates[OF assms(2) t_ne dt dj_lt cn_t sm_t mt] sm_lhs
        by simp
      also have "... = apply_gates (rev_gate_list ?cgs) (ket (set_bits_int ?s1 dst (?acc_m + ?add)))"
        using apply_gates_cuccaro_rec_int[where c=carry_q and bs=dst and as=tmp and s="?s1", OF assms(4)[symmetric] assms(1) assms(5) s1_c]
              s1_dst s1_tmp
        by (simp only: set_bits_int_def smod_bits_add_left_mod smod_bits_add_right_mod)
      also have "... = ket ?res"
        using s2_eq
              apply_gates_copy_ctrl_shifted_gates[OF assms(2) t_ne dt dj_lt cn_t res_t mt]
              apply_gates_inverse[OF wf_c, of "ket ?res"]
        by simp
      also have "... = ket (set_bits_int s dst (\<Sum>j < Suc m. if nat_bit ?n j then ?xl * 2 ^ j else 0))"
        using sm_ctrl by simp
      finally show ?case
        using Suc.IH Suc.prems by (simp add: Let_def)
    qed
  qed
  have sum_eq: "(\<Sum>j < ?w. if nat_bit ?n j then ?xl * 2 ^ j else 0) = ?xl * int ?n"
  proof -
    have "(\<Sum>j < ?w. if nat_bit ?n j then ?xl * 2 ^ j else 0) =
          (\<Sum>j < ?w. ?xl * (if nat_bit ?n j then (2 :: int) ^ j else 0))"
      by (rule sum.cong[OF refl]) simp
    also have "... = ?xl * (\<Sum>j < ?w. if nat_bit ?n j then (2 :: int) ^ j else 0)"
      by (simp add: sum_distrib_left)
    also have "... = ?xl * int (\<Sum>j < ?w. if nat_bit ?n j then 2 ^ j else 0)"
      by (rule arg_cong[where f="(*) ?xl"], subst of_nat_sum, rule sum.cong[OF refl], simp add: of_nat_power)
    finally have "(\<Sum>j < ?w. if nat_bit ?n j then ?xl * 2 ^ j else 0) =
                  ?xl * int (\<Sum>j < ?w. if nat_bit ?n j then 2 ^ j else 0)" .
    moreover have "(\<Sum>j < ?w. if nat_bit ?n j then 2 ^ j else 0) = ?n"
    proof -
      let ?bn = "set_bits_nat (\<lambda>_. False) [0..<?w] ?n"
      have "read_bits_nat ?bn [0..<?w] = ?n mod 2 ^ ?w" by simp
      also have "... = ?n" by (simp add: nat_mod_distrib)
      finally have h1: "read_bits_nat ?bn [0..<?w] = ?n" .
      have "read_bits_nat ?bn [0..<?w] = (\<Sum>j < ?w. if ?bn j then 2 ^ j else 0)"
        using read_bits_nat_eq_sum[of ?bn "[0..<?w]"] by simp
      also have "... = (\<Sum>j < ?w. if nat_bit ?n j then 2 ^ j else 0)"
      proof (rule sum.cong[OF refl])
        fix j assume hj: "j \<in> {..<?w}"
        have "?bn j = ?bn ([0..<?w] ! j)" using hj by simp
        also have "... = nat_bit ?n j"
          by (rule set_bits_nat_nth) (use hj in simp_all)
        finally show "(if ?bn j then 2 ^ j else 0) = (if nat_bit ?n j then 2 ^ j else 0)" by simp
      qed
      finally show ?thesis using h1 by simp
    qed
    ultimately show ?thesis by simp
  qed
  show ?thesis
    using step[OF le_refl] sum_eq
    by (simp add: mul_signed_gates_def set_bits_int_def mod_mult_right_eq)
qed

lemma apply_gates_prep_dist_gates:
  assumes "distinct qs" and "qs \<noteq> []" and "k \<le> length qs"
    and "lo < hi" and "hi - lo = 2 ^ k"
    and "in_sbits (length qs) lo" and "in_sbits (length qs) (hi - 1)"
    and "length tmp = length qs" and "distinct (carry_q # qs @ tmp)"
    and "\<not> s carry_q" and "\<forall>q \<in> set qs. \<not> s q" and "\<forall>q \<in> set tmp. \<not> s q"
  shows "apply_gates (prep_dist_gates qs lo k tmp carry_q) (ket s) =
         (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ k))) *
               (\<Sum>u < 2 ^ k. ket (set_bits_int s qs (lo + int u)) b'))"
proof -
  have tk_f: "\<forall>q \<in> set (take k qs). \<not> s q" using assms(11) by (auto dest!: in_set_takeD)
  have h_res: "apply_gates (hadamard_low_gates qs k) (ket s) =
               (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ k))) *
                     (\<Sum>u < 2 ^ k. ket (set_bits_nat s (take k qs) u) b'))"
    by (rule apply_gates_hadamard_low_gates[OF assms(1,3) tk_f])
  have branch:
    "apply_gates (if lo mod 2 ^ k = 0 then load_const_gates qs lo else add_const_gates qs lo tmp carry_q)
                 (ket (set_bits_nat s (take k qs) u)) =
     ket (set_bits_int s qs (lo + int u))"
    if hu: "u < 2 ^ k" for u :: nat
  proof -
    let ?su = "set_bits_nat s (take k qs) u"
    have len_tk: "length (take k qs) = k" using assms(3) by simp
    have su_c: "\<not> ?su carry_q"
    proof -
      have "carry_q \<notin> set (take k qs)" using assms(9) by (auto dest!: in_set_takeD)
      then show ?thesis using assms(10) by simp
    qed
    have su_t: "\<forall>q \<in> set tmp. \<not> ?su q"
    proof
      fix q assume hq: "q \<in> set tmp"
      have "q \<notin> set (take k qs)" using assms(9) hq by (auto dest!: in_set_takeD)
      then show "\<not> ?su q" using assms(12) hq by simp
    qed
    have su_drop: "\<forall>q \<in> set (drop k qs). \<not> ?su q"
    proof
      fix q assume qd: "q \<in> set (drop k qs)"
      have "q \<notin> set (take k qs)"
        using assms(1) qd by (metis append_take_drop_id distinct_append disjoint_iff)
      then show "\<not> ?su q" using assms(11) qd by (auto dest!: in_set_dropD)
    qed
    have rb_su_tk: "read_bits_nat ?su (take k qs) = u"
      using assms(1) len_tk hu by (simp add: distinct_take)
    have rb_su_qs: "read_bits_nat ?su qs = u"
    proof -
      have "read_bits_nat ?su (take k qs @ drop k qs) =
            read_bits_nat ?su (take k qs) + 2 ^ k * read_bits_nat ?su (drop k qs)"
        using read_bits_nat_append[of ?su "take k qs" "drop k qs"] len_tk by simp
      then show ?thesis using rb_su_tk su_drop by simp
    qed
    show ?thesis
    proof (cases "lo mod 2 ^ k = 0")
      case True
      have dvd_lo: "(2 :: int) ^ k dvd lo" using True by (simp add: dvd_eq_mod_eq_0)
      have dvd_nat: "2 ^ k dvd nat (lo mod 2 ^ length qs)"
      proof -
        have dvd_w: "(2 :: int) ^ k dvd 2 ^ length qs" using assms(3) by (rule le_imp_power_dvd)
        have "(2 :: int) ^ k dvd lo mod 2 ^ length qs"
          using dvd_lo dvd_w by (simp add: dvd_mod_iff)
        then obtain q :: int where "lo mod 2 ^ length qs = 2 ^ k * q" by auto
        then show ?thesis by (simp add: nat_mult_distrib nat_power_eq)
      qed
      have mod_eq: "(lo + int u) mod 2 ^ length qs = int ((u + nat (lo mod 2 ^ length qs)) mod 2 ^ length qs)"
        by (simp add: mod_add_right_eq zmod_int int_plus add.commute)
      have set_eq: "set_bits_nat ?su qs (u + nat (lo mod 2 ^ length qs)) = set_bits_int s qs (lo + int u)"
      proof -
        have ov: "set_bits_nat ?su qs (u + nat (lo mod 2 ^ length qs)) =
                  set_bits_nat s qs (u + nat (lo mod 2 ^ length qs))"
        proof -
          have set_tk_ov:
            "set_bits_nat (set_bits_nat b' q1 v1) (q1 @ q2) v2 = set_bits_nat b' (q1 @ q2) v2"
            if dj: "set q1 \<inter> set q2 = {}" and dq1: "distinct q1"
            for b' and q1 q2 :: "nat list" and v1 v2 :: nat
          proof -
            have "\<And>b'' q1' v1' v2'. distinct q1' \<Longrightarrow>
                  set_bits_nat (set_bits_nat b'' q1' v1') q1' v2' = set_bits_nat b'' q1' v2'"
              using set_bits_nat_overwrite by blast
            then show ?thesis using dj dq1
              by (simp add: set_bits_nat_append set_bits_nat_comm)
          qed
          have q_dj: "set (take k qs) \<inter> set (drop k qs) = {}"
            using assms(1) by (metis append_take_drop_id distinct_append)
          show ?thesis
            using set_tk_ov[OF q_dj, of s u "u + nat (lo mod 2 ^ length qs)"] assms(1)
            by (simp add: distinct_take)
        qed
        show ?thesis
          using ov set_bits_nat_mod[of s qs "u + nat (lo mod 2 ^ length qs)"] mod_eq
          by (simp add: set_bits_int_def)
      qed
      show ?thesis
        using True apply_gates_load_nat_gates_aligned[OF assms(1,3) su_drop dvd_nat]
              rb_su_tk set_eq
        by (simp add: load_const_gates_def)
    next
      case False
      have ov: "set_bits_int ?su qs (read_bits_int ?su qs + lo) = set_bits_int s qs (lo + int u)"
      proof -
        have set_tk_ov:
          "set_bits_nat (set_bits_nat b' q1 v1) (q1 @ q2) v2 = set_bits_nat b' (q1 @ q2) v2"
          if dj: "set q1 \<inter> set q2 = {}" and dq1: "distinct q1"
          for b' and q1 q2 :: "nat list" and v1 v2 :: nat
          using dj dq1 by (simp add: set_bits_nat_append set_bits_nat_comm set_bits_nat_overwrite)
        have q_dj: "set (take k qs) \<inter> set (drop k qs) = {}"
          using assms(1) by (metis append_take_drop_id distinct_append)
        show ?thesis
          using rb_su_qs set_tk_ov[OF q_dj distinct_take[OF assms(1)], of s u]
          by (simp add: read_bits_int_def set_bits_int_def add.commute)
      qed
      show ?thesis
        using False apply_gates_add_const_gates[OF assms(2,8,9) su_c su_t, of lo] ov
        by simp
    qed
  qed
  show ?thesis
  proof (cases "lo mod 2 ^ k = 0")
    case True
    have b_t: "\<And>u. u < 2 ^ k \<Longrightarrow>
      apply_gates (load_const_gates qs lo) (ket (set_bits_nat s (take k qs) u)) =
      ket (set_bits_int s qs (lo + int u))"
      using branch True by simp
    show "apply_gates (prep_dist_gates qs lo k tmp carry_q) (ket s) =
          (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ k))) *
                (\<Sum>u < 2 ^ k. ket (set_bits_int s qs (lo + int u)) b'))"
      unfolding prep_dist_gates_def
      using True h_res
      apply (simp add: apply_gates_scale apply_gates_sum divide_inverse mult.commute)
      apply (intro ext)
      apply (simp add: sum_distrib_left b_t)
      done
  next
    case False
    have b_f: "\<And>u. u < 2 ^ k \<Longrightarrow>
      apply_gates (add_const_gates qs lo tmp carry_q) (ket (set_bits_nat s (take k qs) u)) =
      ket (set_bits_int s qs (lo + int u))"
      using branch False by simp
    show "apply_gates (prep_dist_gates qs lo k tmp carry_q) (ket s) =
          (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ k))) *
                (\<Sum>u < 2 ^ k. ket (set_bits_int s qs (lo + int u)) b'))"
      unfolding prep_dist_gates_def
      using False h_res
      apply (simp add: apply_gates_scale apply_gates_sum divide_inverse mult.commute)
      apply (intro ext)
      apply (simp add: sum_distrib_left b_f)
      done
  qed
qed

section \<open>Reversible Locality Frame Lemma\<close>

fun gate_is_pure_rev :: "circ_gate \<Rightarrow> bool" where
  "gate_is_pure_rev (GX _) = True"
| "gate_is_pure_rev (GCX _ _) = True"
| "gate_is_pure_rev (GCCX _ _ _) = True"
| "gate_is_pure_rev _ = False"

fun gate_target :: "circ_gate \<Rightarrow> nat" where
  "gate_target (GX t) = t"
| "gate_target (GCX _ t) = t"
| "gate_target (GCCX _ _ t) = t"
| "gate_target g = hd (gate_wires g)"

lemma gate_target_inverse[simp]: "gate_target (inverse_gate g) = gate_target g"
  by (cases g) simp_all

lemma gate_is_pure_rev_inverse[simp]: "gate_is_pure_rev (inverse_gate g) = gate_is_pure_rev g"
  by (cases g) simp_all

definition gates_pure_rev :: "circ_gate list \<Rightarrow> bool" where
  "gates_pure_rev gs \<longleftrightarrow> (\<forall>g \<in> set gs. gate_is_pure_rev g \<and> distinct (gate_wires g))"

definition apply_rev_gate_bits :: "circ_gate \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> bool)" where
  "apply_rev_gate_bits g b =
     (case g of
        GX t \<Rightarrow> b(t := \<not> b t)
      | GCX c t \<Rightarrow> if b c then b(t := \<not> b t) else b
      | GCCX c1 c2 t \<Rightarrow> if b c1 \<and> b c2 then b(t := \<not> b t) else b
      | _ \<Rightarrow> b)"

fun apply_rev_gates_bits :: "circ_gate list \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> bool)" where
  "apply_rev_gates_bits [] b = b"
| "apply_rev_gates_bits (g # gs) b = apply_rev_gates_bits gs (apply_rev_gate_bits g b)"

lemma apply_rev_gates_bits_append[simp]:
  "apply_rev_gates_bits (gs1 @ gs2) b = apply_rev_gates_bits gs2 (apply_rev_gates_bits gs1 b)"
  by (induction gs1 arbitrary: b) simp_all

lemma apply_gate_pure_rev_ket:
  assumes "gate_is_pure_rev g" and "distinct (gate_wires g)"
  shows "apply_gate g (ket b) = ket (apply_rev_gate_bits g b)"
  using assms by (cases g) (simp_all add: apply_rev_gate_bits_def)

lemma apply_gates_pure_rev_ket:
  assumes "gates_pure_rev gs"
  shows "apply_gates gs (ket b) = ket (apply_rev_gates_bits gs b)"
  using assms
  by (induction gs arbitrary: b) (auto simp: gates_pure_rev_def apply_gate_pure_rev_ket)

lemma gates_pure_rev_rev[simp]:
  "gates_pure_rev (rev_gate_list gs) = gates_pure_rev gs"
  by (auto simp: gates_pure_rev_def rev_gate_list_def)

lemma apply_rev_gates_bits_inverse:
  assumes "gates_pure_rev gs"
  shows "apply_rev_gates_bits (rev_gate_list gs) (apply_rev_gates_bits gs b) = b"
proof -
  have "ket (apply_rev_gates_bits (rev_gate_list gs) (apply_rev_gates_bits gs b)) =
        apply_gates (rev_gate_list gs) (apply_gates gs (ket b))"
    using assms by (simp add: apply_gates_pure_rev_ket)
  also have "... = ket b"
    using assms by (intro apply_gates_inverse) (auto simp: gates_pure_rev_def)
  finally show ?thesis
    by (metis fun_cong ket_def one_neq_zero)
qed

lemma apply_rev_gates_bits_inverse_rev:
  assumes "gates_pure_rev gs"
  shows "apply_rev_gates_bits gs (apply_rev_gates_bits (rev_gate_list gs) b) = b"
  using apply_rev_gates_bits_inverse[of "rev_gate_list gs" b] assms
  by (simp add: rev_gate_list_involutive)

definition gates_rev_frame_on :: "circ_gate list \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> bool" where
  "gates_rev_frame_on gs rd wr \<longleftrightarrow>
     gates_pure_rev gs \<and>
     (\<forall>g \<in> set gs. set (gate_wires g) \<subseteq> rd \<union> wr) \<and>
     (\<forall>b q. q \<notin> wr \<longrightarrow> apply_rev_gates_bits gs b q = b q)"

lemma gates_rev_frame_on_Nil[simp]: "gates_rev_frame_on [] rd wr"
  by (simp add: gates_rev_frame_on_def gates_pure_rev_def)

lemma gates_rev_frame_on_append:
  "gates_rev_frame_on gs1 rd wr \<Longrightarrow> gates_rev_frame_on gs2 rd wr \<Longrightarrow>
   gates_rev_frame_on (gs1 @ gs2) rd wr"
  by (auto simp: gates_rev_frame_on_def gates_pure_rev_def)

lemma gates_rev_frame_on_mono:
  "gates_rev_frame_on gs rd wr \<Longrightarrow> rd \<subseteq> rd' \<union> wr' \<Longrightarrow> wr \<subseteq> wr' \<Longrightarrow>
   gates_rev_frame_on gs rd' wr'"
  unfolding gates_rev_frame_on_def by blast

lemma gates_rev_frame_on_rev[simp]:
  "gates_rev_frame_on (rev_gate_list gs) rd wr = gates_rev_frame_on gs rd wr"
proof -
  have dir: "\<And>gs. gates_rev_frame_on gs rd wr \<Longrightarrow> gates_rev_frame_on (rev_gate_list gs) rd wr"
  proof -
    fix gs assume h: "gates_rev_frame_on gs rd wr"
    then have pr: "gates_pure_rev gs" and ws: "\<forall>g \<in> set gs. set (gate_wires g) \<subseteq> rd \<union> wr"
      and fix_out: "\<forall>b q. q \<notin> wr \<longrightarrow> apply_rev_gates_bits gs b q = b q"
      unfolding gates_rev_frame_on_def by blast+
    have fix_inv: "\<forall>b q. q \<notin> wr \<longrightarrow> apply_rev_gates_bits (rev_gate_list gs) b q = b q"
    proof (intro allI impI)
      fix b q assume hq: "q \<notin> wr"
      let ?b' = "apply_rev_gates_bits (rev_gate_list gs) b"
      have "apply_rev_gates_bits gs ?b' q = ?b' q"
        using fix_out hq by simp
      moreover have "apply_rev_gates_bits gs ?b' = b"
        by (rule apply_rev_gates_bits_inverse_rev[OF pr])
      ultimately show "?b' q = b q" by simp
    qed
    show "gates_rev_frame_on (rev_gate_list gs) rd wr"
      using pr ws fix_inv
      unfolding gates_rev_frame_on_def
      by (simp add: gates_pure_rev_rev) (auto simp: rev_gate_list_def)
  qed
  show ?thesis
    using dir[of gs] dir[of "rev_gate_list gs"] by (auto simp: rev_gate_list_involutive)
qed

lemma gates_rev_frame_on_targets:
  assumes "gates_pure_rev gs"
    and "\<forall>g \<in> set gs. set (gate_wires g) \<subseteq> rd \<union> wr \<and> gate_target g \<in> wr"
  shows "gates_rev_frame_on gs rd wr"
proof -
  have out: "\<And>b q. q \<notin> wr \<Longrightarrow> apply_rev_gates_bits gs b q = b q"
    using assms
  proof (induction gs arbitrary: b)
    case Nil then show ?case by simp
  next
    case (Cons g gs)
    have g_pr: "gate_is_pure_rev g" and g_t: "gate_target g \<in> wr"
      and gs_pr: "gates_pure_rev gs"
      and gs_w: "\<forall>g \<in> set gs. set (gate_wires g) \<subseteq> rd \<union> wr \<and> gate_target g \<in> wr"
      using Cons.prems(2,3) by (auto simp: gates_pure_rev_def)
    have step: "apply_rev_gate_bits g b q = b q"
      using g_pr g_t Cons.prems(1) by (cases g) (auto simp: apply_rev_gate_bits_def)
    show ?case using step Cons.IH[OF Cons.prems(1) gs_pr gs_w, of "apply_rev_gate_bits g b"] by simp
  qed
  show ?thesis using assms out by (auto simp: gates_rev_frame_on_def)
qed

lemma apply_rev_gates_bits_agree:
  assumes "gates_pure_rev gs"
    and "\<forall>g \<in> set gs. set (gate_wires g) \<subseteq> S"
    and "\<forall>q \<in> S. b1 q = b2 q"
  shows "\<forall>q \<in> S. apply_rev_gates_bits gs b1 q = apply_rev_gates_bits gs b2 q"
  using assms
proof (induction gs arbitrary: b1 b2)
  case Nil then show ?case by simp
next
  case (Cons g gs)
  from Cons.prems(1) have g_pr: "gate_is_pure_rev g" and gs_pr: "gates_pure_rev gs"
    by (auto simp: gates_pure_rev_def)
  from Cons.prems(2) have g_w: "set (gate_wires g) \<subseteq> S" and gs_w: "\<forall>g \<in> set gs. set (gate_wires g) \<subseteq> S"
    by simp_all
  have step: "\<forall>q \<in> S. apply_rev_gate_bits g b1 q = apply_rev_gate_bits g b2 q"
    using g_pr g_w Cons.prems(3)
    by (cases g) (auto simp: apply_rev_gate_bits_def)
  show ?case using Cons.IH[OF gs_pr gs_w step] by simp
qed

lemma apply_gates_rev_frame_ket:
  assumes "gates_rev_frame_on gs rd wr"
    and "apply_gates gs (ket b1) = ket b1'"
    and "\<forall>q \<in> rd \<union> wr. b1 q = b2 q"
  shows "apply_gates gs (ket b2) = ket (\<lambda>q. if q \<in> wr then b1' q else b2 q)"
proof -
  from assms(1) have pr: "gates_pure_rev gs"
    and ws: "\<forall>g \<in> set gs. set (gate_wires g) \<subseteq> rd \<union> wr"
    and fix_out: "\<forall>b q. q \<notin> wr \<longrightarrow> apply_rev_gates_bits gs b q = b q"
    unfolding gates_rev_frame_on_def by blast+
  have b1'_eq: "b1' = apply_rev_gates_bits gs b1"
    using apply_gates_pure_rev_ket[OF pr, of b1] assms(2)
    by (metis fun_cong ket_def one_neq_zero)
  have b2'_eq: "apply_rev_gates_bits gs b2 = (\<lambda>q. if q \<in> wr then b1' q else b2 q)"
  proof (intro ext)
    fix q
    show "apply_rev_gates_bits gs b2 q = (if q \<in> wr then b1' q else b2 q)"
    proof (cases "q \<in> wr")
      case True
      then show ?thesis using b1'_eq apply_rev_gates_bits_agree[OF pr ws assms(3)] by simp
    next
      case False
      then show ?thesis using fix_out False by simp
    qed
  qed
  show ?thesis
    using apply_gates_pure_rev_ket[OF pr, of b2] b2'_eq by simp
qed

lemma gates_rev_frame_on_load_nat:
  "distinct qs \<Longrightarrow> gates_rev_frame_on (load_nat_gates qs n) {} (set qs)"
proof (intro gates_rev_frame_on_targets)
  assume "distinct qs"
  then show "gates_pure_rev (load_nat_gates qs n)"
    by (induction qs arbitrary: n) (auto simp: gates_pure_rev_def split: if_splits)
next
  show "\<forall>g \<in> set (load_nat_gates qs n). set (gate_wires g) \<subseteq> {} \<union> set qs \<and> gate_target g \<in> set qs"
    by (induction qs arbitrary: n) (auto split: if_splits)
qed

lemma gates_rev_frame_on_load_const:
  "distinct qs \<Longrightarrow> gates_rev_frame_on (load_const_gates qs c) {} (set qs)"
  by (simp add: load_const_gates_def gates_rev_frame_on_load_nat)

lemma gates_rev_frame_on_copy_signed:
  "src \<noteq> [] \<Longrightarrow> set src \<inter> set dst = {} \<Longrightarrow>
   gates_rev_frame_on (copy_signed_gates src dst) (set src) (set dst)"
proof (intro gates_rev_frame_on_targets)
  assume sn: "src \<noteq> []" and dj: "set src \<inter> set dst = {}"
  show "gates_pure_rev (copy_signed_gates src dst)"
    unfolding gates_pure_rev_def copy_signed_gates_def
  proof
    fix g assume "g \<in> set (map (\<lambda>i. GCX (if i < length src then src ! i else last src) (dst ! i)) [0..<length dst])"
    then obtain i where hi: "i < length dst"
      and geq: "g = GCX (if i < length src then src ! i else last src) (dst ! i)" by auto
    have s_in: "(if i < length src then src ! i else last src) \<in> set src"
      using sn by (auto simp: last_in_set)
    have d_in: "dst ! i \<in> set dst" using hi by simp
    have ne: "(if i < length src then src ! i else last src) \<noteq> dst ! i"
      using s_in d_in dj by auto
    show "gate_is_pure_rev g \<and> distinct (gate_wires g)" using geq ne by simp
  qed
next
  assume sn: "src \<noteq> []"
  show "\<forall>g \<in> set (copy_signed_gates src dst). set (gate_wires g) \<subseteq> set src \<union> set dst \<and> gate_target g \<in> set dst"
    using sn by (auto simp: copy_signed_gates_def last_in_set)
qed

lemma gates_rev_frame_on_cuccaro_rec:
  assumes "length bs = length as" and "bs \<noteq> []" and "distinct (c # bs @ as)"
  shows "gates_rev_frame_on (cuccaro_rec c bs as) (set as \<union> {c}) (set bs)"
proof -
  have pr: "gates_pure_rev (cuccaro_rec c bs as)"
    using assms
  proof (induction bs arbitrary: c as)
    case Nil then show ?case by (simp add: gates_pure_rev_def)
  next
    case (Cons b bs)
    from Cons.prems(1) obtain a as' where as_eq: "as = a # as'" and len: "length bs = length as'"
      by (cases as) auto
    from Cons.prems(3) as_eq have d: "distinct (c # b # bs @ a # as')" by simp
    show ?case
    proof (cases bs)
      case Nil
      with len have "as' = []" by simp
      with Nil as_eq d show ?thesis by (auto simp: gates_pure_rev_def)
    next
      case (Cons b' bs'')
      from len Cons obtain a' as'' where as'_eq: "as' = a' # as''" by (cases as') auto
      have d3: "distinct [c, b, a]" using d by auto
      have dr: "distinct (a # bs @ as')" using d by auto
      show ?thesis
        using Cons.IH[OF len _ dr] d3 as_eq Cons as'_eq
        by (auto simp: gates_pure_rev_def maj_gates_def uma_gates_def)
    qed
  qed
  have ws: "\<forall>g \<in> set (cuccaro_rec c bs as). set (gate_wires g) \<subseteq> (set as \<union> {c}) \<union> set bs"
    using assms
  proof (induction bs arbitrary: c as)
    case Nil then show ?case by simp
  next
    case (Cons b bs)
    from Cons.prems(1) obtain a as' where as_eq: "as = a # as'" and len: "length bs = length as'"
      by (cases as) auto
    from Cons.prems(3) as_eq have d: "distinct (c # b # bs @ a # as')" by simp
    show ?case
    proof (cases bs)
      case Nil
      with len have "as' = []" by simp
      with Nil as_eq show ?thesis by auto
    next
      case (Cons b' bs'')
      from len Cons obtain a' as'' where as'_eq: "as' = a' # as''" by (cases as') auto
      have dr: "distinct (a # bs @ as')" using d by auto
      show ?thesis
        using Cons.IH[OF len _ dr] as_eq Cons as'_eq
        by (auto simp: maj_gates_def uma_gates_def)
    qed
  qed
  have fix_out: "\<forall>b q. q \<notin> set bs \<longrightarrow> apply_rev_gates_bits (cuccaro_rec c bs as) b q = b q"
  proof (intro allI impI)
    fix b q assume hq: "q \<notin> set bs"
    have "ket (apply_rev_gates_bits (cuccaro_rec c bs as) b) =
          ket (set_bits_nat b bs (read_bits_nat b bs + read_bits_nat b as + bool_bit (b c)))"
      using apply_gates_pure_rev_ket[OF pr, of b]
            apply_gates_cuccaro_rec[OF assms, of b]
      by simp
    then have "apply_rev_gates_bits (cuccaro_rec c bs as) b =
               set_bits_nat b bs (read_bits_nat b bs + read_bits_nat b as + bool_bit (b c))"
      by (metis fun_cong ket_def one_neq_zero)
    then show "apply_rev_gates_bits (cuccaro_rec c bs as) b q = b q"
      using hq by simp
  qed
  show ?thesis using pr ws fix_out by (auto simp: gates_rev_frame_on_def)
qed

lemma gates_rev_frame_on_add_const:
  assumes "acc \<noteq> []" and "length tmp = length acc" and "distinct (carry_q # acc @ tmp)"
  shows "gates_rev_frame_on (add_const_gates acc c tmp carry_q) {carry_q} (set acc \<union> set tmp)"
proof -
  have dt: "distinct tmp" using assms(3) by simp
  have l_fr: "gates_rev_frame_on (load_const_gates tmp c) {carry_q} (set acc \<union> set tmp)"
    by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_load_const[OF dt]]) auto
  have c_fr: "gates_rev_frame_on (cuccaro_rec carry_q acc tmp) {carry_q} (set acc \<union> set tmp)"
    by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_cuccaro_rec[OF assms(2)[symmetric] assms(1) assms(3)]]) auto
  show ?thesis
    by (simp add: add_const_gates_def Let_def gates_rev_frame_on_append l_fr c_fr)
qed

lemma gates_rev_frame_on_add_signed:
  assumes "src \<noteq> []" and "acc \<noteq> []" and "length tmp = length acc"
    and "distinct (carry_q # acc @ tmp)" and "distinct src"
    and "carry_q \<notin> set src" and "set src \<inter> set acc = {}" and "set src \<inter> set tmp = {}"
  shows "gates_rev_frame_on (add_signed_gates acc src tmp carry_q) (set src \<union> {carry_q}) (set acc \<union> set tmp)"
proof (cases "length src = length acc")
  case True
  have d: "distinct (carry_q # acc @ src)" using assms(4-7) by auto
  have c_fr: "gates_rev_frame_on (cuccaro_rec carry_q acc src) (set src \<union> {carry_q}) (set acc)"
    by (rule gates_rev_frame_on_cuccaro_rec[OF True[symmetric] assms(2) d])
  show ?thesis
    by (simp add: add_signed_gates_def True, rule gates_rev_frame_on_mono[OF c_fr]) auto
next
  case False
  have cp_fr: "gates_rev_frame_on (copy_signed_gates src tmp) (set src \<union> {carry_q}) (set acc \<union> set tmp)"
    by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_copy_signed[OF assms(1) assms(8)]]) auto
  have cu_fr: "gates_rev_frame_on (cuccaro_rec carry_q acc tmp) (set src \<union> {carry_q}) (set acc \<union> set tmp)"
    by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_cuccaro_rec[OF assms(3)[symmetric] assms(2) assms(4)]]) auto
  show ?thesis
    unfolding add_signed_gates_def Let_def
    using False cp_fr cu_fr
    by (simp add: gates_rev_frame_on_append)
qed

lemma gates_rev_frame_on_sub_signed:
  assumes "src \<noteq> []" and "acc \<noteq> []" and "length tmp = length acc"
    and "distinct (carry_q # acc @ tmp)" and "distinct src"
    and "carry_q \<notin> set src" and "set src \<inter> set acc = {}" and "set src \<inter> set tmp = {}"
  shows "gates_rev_frame_on (sub_signed_gates acc src tmp carry_q) (set src \<union> {carry_q}) (set acc \<union> set tmp)"
proof (cases "length src = length acc")
  case True
  have d: "distinct (carry_q # acc @ src)" using assms(4-7) by auto
  have c_fr: "gates_rev_frame_on (cuccaro_rec carry_q acc src) (set src \<union> {carry_q}) (set acc)"
    by (rule gates_rev_frame_on_cuccaro_rec[OF True[symmetric] assms(2) d])
  show ?thesis
    by (simp add: sub_signed_gates_def True, rule gates_rev_frame_on_mono[OF c_fr]) auto
next
  case False
  have cp_fr: "gates_rev_frame_on (copy_signed_gates src tmp) (set src \<union> {carry_q}) (set acc \<union> set tmp)"
    by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_copy_signed[OF assms(1) assms(8)]]) auto
  have cu_fr: "gates_rev_frame_on (cuccaro_rec carry_q acc tmp) (set src \<union> {carry_q}) (set acc \<union> set tmp)"
    by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_cuccaro_rec[OF assms(3)[symmetric] assms(2) assms(4)]]) auto
  show ?thesis
    unfolding sub_signed_gates_def Let_def
    using False cp_fr cu_fr
    by (simp add: gates_rev_frame_on_append)
qed

lemma gates_rev_frame_on_copy_ctrl_shifted:
  assumes "lhs \<noteq> []" and "set lhs \<inter> set tmp = {}" and "ctrl \<notin> set tmp"
  shows "gates_rev_frame_on (copy_ctrl_shifted_gates ctrl lhs tmp j) (set lhs \<union> {ctrl}) (set tmp)"
proof (intro gates_rev_frame_on_targets)
  show "gates_pure_rev (copy_ctrl_shifted_gates ctrl lhs tmp j)"
    unfolding gates_pure_rev_def copy_ctrl_shifted_gates_def
  proof
    fix g assume "g \<in> set (map (\<lambda>i. let s = if i < length lhs then lhs ! i else last lhs in if s = ctrl then GCX s (tmp ! (i + j)) else GCCX ctrl s (tmp ! (i + j))) [0..<length tmp - j])"
    then obtain i where hi: "i < length tmp - j"
      and geq: "g = (let s = if i < length lhs then lhs ! i else last lhs in if s = ctrl then GCX s (tmp ! (i + j)) else GCCX ctrl s (tmp ! (i + j)))" by auto
    let ?s = "if i < length lhs then lhs ! i else last lhs"
    have s_in: "?s \<in> set lhs" using assms(1) by (auto simp: last_in_set)
    have t_in: "tmp ! (i + j) \<in> set tmp" using hi by simp
    have st: "?s \<noteq> tmp ! (i + j)" using s_in t_in assms(2) by auto
    have ct: "ctrl \<noteq> tmp ! (i + j)" using t_in assms(3) by auto
    show "gate_is_pure_rev g \<and> distinct (gate_wires g)"
      using geq st ct by (cases "?s = ctrl") (simp_all add: Let_def)
  qed
next
  show "\<forall>g \<in> set (copy_ctrl_shifted_gates ctrl lhs tmp j).
          set (gate_wires g) \<subseteq> (set lhs \<union> {ctrl}) \<union> set tmp \<and> gate_target g \<in> set tmp"
    using assms by (auto simp: copy_ctrl_shifted_gates_def Let_def last_in_set)
qed

lemma gates_rev_frame_on_mul_signed:
  assumes "dst \<noteq> []" and "lhs \<noteq> []" and "rhs \<noteq> []" and "length tmp = length dst"
    and "distinct (carry_q # dst @ tmp)"
    and "set tmp \<inter> set lhs = {}" and "set tmp \<inter> set rhs = {}"
  shows "gates_rev_frame_on (mul_signed_gates dst lhs rhs tmp carry_q)
           (set lhs \<union> set rhs \<union> {carry_q}) (set dst \<union> set tmp)"
proof -
  have each: "gates_rev_frame_on
    (let ctrl = if j < length rhs then rhs ! j else last rhs;
         cgs = copy_ctrl_shifted_gates ctrl lhs tmp j
     in cgs @ cuccaro_rec carry_q dst tmp @ rev_gate_list cgs)
    (set lhs \<union> set rhs \<union> {carry_q}) (set dst \<union> set tmp)" for j :: nat
  proof -
    let ?ctrl = "if j < length rhs then rhs ! j else last rhs"
    have cm: "?ctrl \<in> set rhs" using assms(3) by (auto simp: last_in_set)
    have cnt: "?ctrl \<notin> set tmp" using cm assms(7) by auto
    have dj_lt: "set lhs \<inter> set tmp = {}" using assms(6) by auto
    have c_fr: "gates_rev_frame_on (copy_ctrl_shifted_gates ?ctrl lhs tmp j)
                  (set lhs \<union> set rhs \<union> {carry_q}) (set dst \<union> set tmp)"
      by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_copy_ctrl_shifted[OF assms(2) dj_lt cnt]])
         (use cm in auto)
    have a_fr: "gates_rev_frame_on (cuccaro_rec carry_q dst tmp)
                  (set lhs \<union> set rhs \<union> {carry_q}) (set dst \<union> set tmp)"
      by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_cuccaro_rec[OF assms(4)[symmetric] assms(1) assms(5)]])
         auto
    show ?thesis
      by (cases "j < length rhs")
         (simp_all add: Let_def, (rule gates_rev_frame_on_append[OF _ gates_rev_frame_on_append],
          use c_fr a_fr in \<open>simp_all add: gates_rev_frame_on_rev\<close>)+)
  qed
  have concat_fr: "(\<forall>x \<in> set xs. gates_rev_frame_on x (set lhs \<union> set rhs \<union> {carry_q}) (set dst \<union> set tmp)) \<Longrightarrow>
                   gates_rev_frame_on (concat xs) (set lhs \<union> set rhs \<union> {carry_q}) (set dst \<union> set tmp)"
    for xs
    by (induction xs) (auto intro: gates_rev_frame_on_append)
  show ?thesis
    unfolding mul_signed_gates_def
    by (rule concat_fr) (use each in auto)
qed

section \<open>Joint Simulation Invariant and Release Restoration\<close>

type_synonym src_meta = "int \<times> int \<times> nat \<times> reg_id"
type_synonym src_map = "nat \<Rightarrow> src_meta option"

definition src_lo :: "src_meta \<Rightarrow> int" where "src_lo m = fst m"
definition src_hi :: "src_meta \<Rightarrow> int" where "src_hi m = fst (snd m)"
definition src_bits :: "src_meta \<Rightarrow> nat" where "src_bits m = fst (snd (snd m))"
definition src_owner :: "src_meta \<Rightarrow> reg_id" where "src_owner m = snd (snd (snd m))"

definition live_srcs :: "reg_state \<Rightarrow> src_map \<Rightarrow> nat set" where
  "live_srcs rst srcs =
     {s. \<exists>lo hi k r. srcs s = Some (lo, hi, k, r) \<and> r \<in> dom (rs_regs rst)}"

definition src_dom :: "src_map \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> nat) set" where
  "src_dom srcs S =
     PiE S (\<lambda>s. case srcs s of Some (_, _, k, _) \<Rightarrow> {..<2 ^ k} | None \<Rightarrow> {})"

definition lift_outcome :: "src_map \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> outcome" where
  "lift_outcome srcs u s =
     (case srcs s of Some (lo, _, _, _) \<Rightarrow> Some (of_int (lo + int (u s))) | None \<Rightarrow> Some 0)"

definition valid_outcome :: "src_map \<Rightarrow> outcome \<Rightarrow> bool" where
  "valid_outcome srcs \<omega> \<longleftrightarrow>
     (\<forall>s lo hi k r. srcs s = Some (lo, hi, k, r) \<longrightarrow>
        (\<exists>u < 2 ^ k. \<omega> s = Some (of_int (lo + int u))))"

definition unlift_outcome :: "src_map \<Rightarrow> nat set \<Rightarrow> outcome \<Rightarrow> (nat \<Rightarrow> nat)" where
  "unlift_outcome srcs S \<omega> s =
     (if s \<in> S then
        case (srcs s, to_int_opt (\<omega> s)) of
          (Some (lo, _, _, _), Some z) \<Rightarrow> nat (z - lo)
        | _ \<Rightarrow> 0
      else undefined)"

lemma finite_src_dom[simp]:
  "finite S \<Longrightarrow> finite (src_dom srcs S)"
  unfolding src_dom_def
  by (rule finite_PiE) (auto split: option.splits)

lemma card_src_dom:
  "finite S \<Longrightarrow> S \<subseteq> dom srcs \<Longrightarrow>
   card (src_dom srcs S) = (\<Prod>s \<in> S. 2 ^ src_bits (the (srcs s)))"
  unfolding src_dom_def
  by (subst card_PiE, simp)
     (intro prod.cong[OF refl], auto simp: src_bits_def split: option.splits)

lemma card_src_dom_pos:
  "finite S \<Longrightarrow> S \<subseteq> dom srcs \<Longrightarrow> card (src_dom srcs S) > 0"
  by (simp add: card_src_dom prod_pos)

lemma src_dom_empty[simp]: "src_dom srcs {} = {\<lambda>_. undefined}"
  by (simp add: src_dom_def)

lemma lift_unlift_outcome_agree:
  assumes "valid_outcome srcs \<omega>" and "s \<in> S" and "srcs s = Some (lo, hi, k, r)"
  shows "lift_outcome srcs (unlift_outcome srcs S \<omega>) s = \<omega> s"
proof -
  from assms(1,3) obtain u where u: "u < 2 ^ k" and ws: "\<omega> s = Some (of_int (lo + int u))"
    unfolding valid_outcome_def by blast
  have "unlift_outcome srcs S \<omega> s = u"
    using assms(2,3) ws by (simp add: unlift_outcome_def flip: of_int_add)
  then show ?thesis using assms(3) ws by (simp add: lift_outcome_def)
qed

lemma unlift_outcome_in_src_dom:
  assumes "valid_outcome srcs \<omega>" and "S \<subseteq> dom srcs"
  shows "unlift_outcome srcs S \<omega> \<in> src_dom srcs S"
  unfolding src_dom_def PiE_def Pi_def extensional_def
  apply (intro IntI CollectI)
  subgoal
    proof (intro allI impI)
      fix s assume hs: "s \<in> S"
      with assms(2) obtain lo hi k r where sm: "srcs s = Some (lo, hi, k, r)" by auto
      from assms(1) sm obtain u where u: "u < 2 ^ k" and ws: "\<omega> s = Some (of_int (lo + int u))"
        unfolding valid_outcome_def by blast
      have ws_int: "to_int_opt (\<omega> s) = Some (lo + int u)"
        using ws by (simp flip: of_int_add)
      have "unlift_outcome srcs S \<omega> s = u"
        using hs sm ws_int by (simp add: unlift_outcome_def)
      then show "unlift_outcome srcs S \<omega> s \<in> (case srcs s of Some (_, _, k, _) \<Rightarrow> {..<2 ^ k} | None \<Rightarrow> {})"
        using sm u by simp
    qed
  subgoal
    by (simp add: unlift_outcome_def)
  done

lemma unlift_lift_outcome[simp]:
  assumes "u \<in> src_dom srcs S" and "S \<subseteq> dom srcs"
  shows "unlift_outcome srcs S (lift_outcome srcs u) = u"
proof (intro ext)
  fix s
  show "unlift_outcome srcs S (lift_outcome srcs u) s = u s"
  proof (cases "s \<in> S")
    case False
    with assms(1) show ?thesis by (simp add: unlift_outcome_def src_dom_def PiE_def extensional_def)
  next
    case True
    with assms(2) obtain lo hi k r where sm: "srcs s = Some (lo, hi, k, r)" by auto
    have "to_int_opt (lift_outcome srcs u s) = Some (lo + int (u s))"
      using sm by (simp add: lift_outcome_def flip: of_int_add)
    then show ?thesis using True sm by (simp add: unlift_outcome_def)
  qed
qed

lemma src_dom_split:
  assumes "finite S" and "s0 \<in> S" and "srcs s0 = Some (lo, hi, k, r)"
  shows "bij_betw (\<lambda>(u_rest, v). u_rest(s0 := v))
           (src_dom srcs (S - {s0}) \<times> {..<2 ^ k}) (src_dom srcs S)"
  apply (rule bij_betwI[of _ _ _ "\<lambda>u. (restrict u (S - {s0}), u s0)"])
  subgoal using assms(2,3) by (auto simp: src_dom_def PiE_def Pi_def extensional_def)
  subgoal using assms(2,3) by (auto simp: src_dom_def PiE_def Pi_def extensional_def restrict_def)
  subgoal for p
    by (cases p) (auto simp: src_dom_def PiE_def Pi_def extensional_def restrict_def fun_eq_iff)
  subgoal for u
    by (auto simp: src_dom_def PiE_def Pi_def extensional_def restrict_def fun_eq_iff)
  done

definition encodes_ket :: "reg_state \<Rightarrow> circ_lower_state \<Rightarrow> src_map \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "encodes_ket rst cst srcs u b \<longleftrightarrow>
     (\<forall>q \<ge> cl_total cst. \<not> b q) \<and>
     (\<forall>q \<in> cl_free cst. \<not> b q) \<and>
     \<not> b (cl_carry cst) \<and>
     (\<forall>q \<in> set (cl_tmp cst). \<not> b q) \<and>
     (\<forall>r er. rs_regs rst r = Some er \<longrightarrow>
        (\<exists>z. re_val er (lift_outcome srcs u) = Some z \<and> read_bits_int b (re_qubits er) = z))"

lemma encodes_ket_unique:
  assumes "wf_circ_lower_state cst"
    and "cl_pool cst = rs_pool rst" and "cl_free cst = rs_free rst"
    and "dom (cl_regs cst) = dom (rs_regs rst)"
    and "\<forall>r er ce. rs_regs rst r = Some er \<longrightarrow> cl_regs cst r = Some ce \<longrightarrow> cre_qubits ce = re_qubits er"
    and "(\<forall>q < rs_pool rst. q \<in> rs_free rst \<or> (\<exists>r er. rs_regs rst r = Some er \<and> q \<in> set (re_qubits er)))"
    and "encodes_ket rst cst srcs u b1" and "encodes_ket rst cst srcs u b2"
  shows "b1 = b2"
proof (intro ext)
  fix q
  from assms(1) have hcarry: "cl_carry cst = cl_pool cst"
    and htmp: "cl_tmp cst = [cl_pool cst + 1 ..< cl_total cst]"
    and hlt: "cl_pool cst < cl_total cst"
    and hregs: "\<forall>r ce. cl_regs cst r = Some ce \<longrightarrow> distinct (cre_qubits ce)"
    unfolding wf_circ_lower_state_def by blast+
  show "b1 q = b2 q"
  proof (cases "q \<ge> cl_total cst")
    case True
    with assms(7,8) show ?thesis by (simp add: encodes_ket_def)
  next
    case False
    then have qlt: "q < cl_total cst" by simp
    show ?thesis
    proof (cases "q < cl_pool cst")
      case False
      with qlt hcarry htmp have "q = cl_carry cst \<or> q \<in> set (cl_tmp cst)" by auto
      with assms(7,8) show ?thesis by (auto simp: encodes_ket_def)
    next
      case True
      with assms(2) have qp: "q < rs_pool rst" by simp
      from assms(6)[rule_format, OF qp] show ?thesis
      proof
        assume "q \<in> rs_free rst"
        with assms(3,7,8) show ?thesis by (simp add: encodes_ket_def)
      next
        assume "\<exists>r er. rs_regs rst r = Some er \<and> q \<in> set (re_qubits er)"
        then obtain r er where hr: "rs_regs rst r = Some er" and qm: "q \<in> set (re_qubits er)" by blast
        from assms(4) hr obtain ce where hce: "cl_regs cst r = Some ce" by auto
        from assms(5) hr hce have qeq: "cre_qubits ce = re_qubits er" by simp
        have dq: "distinct (re_qubits er)" using hregs[rule_format, OF hce] qeq by simp
        from assms(7) hr obtain z1 where hz1: "re_val er (lift_outcome srcs u) = Some z1"
          and rb1: "read_bits_int b1 (re_qubits er) = z1" unfolding encodes_ket_def by blast
        from assms(8) hr obtain z2 where hz2: "re_val er (lift_outcome srcs u) = Some z2"
          and rb2: "read_bits_int b2 (re_qubits er) = z2" unfolding encodes_ket_def by blast
        from hz1 hz2 rb1 rb2 have rbeq: "read_bits_int b1 (re_qubits er) = read_bits_int b2 (re_qubits er)" by simp
        have lge: "length (re_qubits er) \<ge> 1" using qm by (cases "re_qubits er") auto
        have "b1 q = set_bits_int b1 (re_qubits er) (read_bits_int b2 (re_qubits er)) q"
          using rbeq[symmetric] by (simp add: set_bits_int_read_bits_int[OF lge])
        also have "... = set_bits_int b2 (re_qubits er) (read_bits_int b2 (re_qubits er)) q"
          using qm dq by (auto simp: set_bits_int_def in_set_conv_nth)
        also have "... = b2 q"
          by (simp add: set_bits_int_read_bits_int[OF lge])
        finally show ?thesis .
      qed
    qed
  qed
qed

definition encode_ket :: "reg_state \<Rightarrow> circ_lower_state \<Rightarrow> src_map \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> bool)" where
  "encode_ket rst cst srcs u = (THE b. encodes_ket rst cst srcs u b)"

definition writer_rd_set :: "circ_lower_state \<Rightarrow> circ_reg_entry \<Rightarrow> nat set" where
  "writer_rd_set cst ce =
     {cl_carry cst} \<union>
     (\<Union>(inp, _) \<in> set (cre_writers ce).
        case cl_regs cst inp of Some ei \<Rightarrow> set (cre_qubits ei) | None \<Rightarrow> {})"

definition reg_writer_ok :: "reg_state \<Rightarrow> circ_lower_state \<Rightarrow> src_map \<Rightarrow> reg_id \<Rightarrow> reg_entry \<Rightarrow> circ_reg_entry \<Rightarrow> bool" where
  "reg_writer_ok rst cst srcs r er ce \<longleftrightarrow>
     r \<notin> fst ` set (cre_writers ce) \<and>
     (cl_writers_intact (cl_regs cst) (cre_writers ce) \<longrightarrow>
        (if \<not> cre_prepared ce then
           gates_rev_frame_on (cre_gates ce) (writer_rd_set cst ce) (set (cre_qubits ce) \<union> set (cl_tmp cst)) \<and>
           (\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates (cre_gates ce) (ket (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits ce) 0)) =
              ket (encode_ket rst cst srcs u))
         else
           (\<exists>s_r lo hi k tail_gs.
              srcs s_r = Some (lo, hi, k, r) \<and> k \<le> cre_width ce \<and>
              cre_gates ce = hadamard_low_gates (cre_qubits ce) k @ tail_gs \<and>
              gates_rev_frame_on tail_gs (writer_rd_set cst ce) (set (cre_qubits ce) \<union> set (cl_tmp cst)) \<and>
              (\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
                 apply_gates tail_gs
                   (ket (set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits ce) 0)
                                      (take k (cre_qubits ce)) (u s_r))) =
                 ket (encode_ket rst cst srcs u)))))"

lemma reg_writer_ok_intro:
  assumes "r \<notin> fst ` set (cre_writers ce)"
    and "\<lbrakk>r \<notin> fst ` set (cre_writers ce); cl_writers_intact (cl_regs cst) (cre_writers ce)\<rbrakk> \<Longrightarrow> reg_writer_ok rst cst srcs r er ce"
  shows "reg_writer_ok rst cst srcs r er ce"
  using assms by (auto simp: reg_writer_ok_def split: if_splits)

definition sim_inv :: "reg_state \<Rightarrow> circ_lower_state \<Rightarrow> src_map \<Rightarrow> bool" where
  "sim_inv rst cst srcs \<longleftrightarrow>
     wf_reg_state rst \<and>
     wf_circ_lower_state cst \<and>
     rs_pool rst = cl_pool cst \<and>
     rs_free rst = cl_free cst \<and>
     rs_released rst = cl_released cst \<and>
     dom (rs_regs rst) = dom (cl_regs cst) \<and>
     (\<forall>q < rs_pool rst. q \<in> rs_free rst \<or> (\<exists>r er. rs_regs rst r = Some er \<and> q \<in> set (re_qubits er))) \<and>
     dom srcs = dom (rs_table rst) \<and>
     (\<forall>s lo hi k r. srcs s = Some (lo, hi, k, r) \<longrightarrow>
        lo < hi \<and> hi - lo = 2 ^ k \<and>
        rs_table rst s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
        r \<in> dom (rs_regs rst) \<union> rs_released rst \<and>
        (\<forall>er. rs_regs rst r = Some er \<longrightarrow> re_prepared er \<and> r \<in> re_origins er) \<and>
        (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', r) \<longrightarrow> s' = s)) \<and>
     (\<forall>r er. rs_regs rst r = Some er \<longrightarrow>
        (\<forall>(inp, ep) \<in> set (re_writers er).
           inp \<in> dom (rs_regs rst) \<union> rs_released rst \<and>
           (\<forall>ei. rs_regs rst inp = Some ei \<longrightarrow> ep \<le> re_epoch ei))) \<and>
     (\<forall>r er ce. rs_regs rst r = Some er \<longrightarrow> cl_regs cst r = Some ce \<longrightarrow>
        cre_qubits ce = re_qubits er \<and>
        cre_width ce = re_width er \<and>
        cre_epoch ce = re_epoch er \<and>
        cre_writers ce = re_writers er \<and>
        cre_prepared ce = re_prepared er \<and>
        cre_origins ce = re_origins er \<and>
        (re_prepared er \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, r))) \<and>
        (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val er \<omega> = Some z \<and> in_sbits (re_width er) z)) \<and>
        (\<not> re_is_rv er \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val er \<omega>1 = re_val er \<omega>2)) \<and>
        (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins er \<longrightarrow> u1 s = u2 s) \<longrightarrow>
           re_val er (lift_outcome srcs u1) = re_val er (lift_outcome srcs u2)) \<and>
        reg_writer_ok rst cst srcs r er ce) \<and>
     (\<forall>u \<in> src_dom srcs (live_srcs rst srcs). encodes_ket rst cst srcs u (encode_ket rst cst srcs u)) \<and>
     inj_on (encode_ket rst cst srcs) (src_dom srcs (live_srcs rst srcs)) \<and>
     apply_gates (cl_gates cst) (ket (\<lambda>_. False)) =
       (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst srcs)))))) *
            (\<Sum>u \<in> src_dom srcs (live_srcs rst srcs). ket (encode_ket rst cst srcs u) b))"

lemma sim_inv_E:
  assumes "sim_inv rst cst srcs"
  obtains
    "wf_reg_state rst"
    "wf_circ_lower_state cst"
    "rs_pool rst = cl_pool cst"
    "rs_free rst = cl_free cst"
    "rs_released rst = cl_released cst"
    "dom (rs_regs rst) = dom (cl_regs cst)"
    "\<forall>q < rs_pool rst. q \<in> rs_free rst \<or> (\<exists>r er. rs_regs rst r = Some er \<and> q \<in> set (re_qubits er))"
    "dom srcs = dom (rs_table rst)"
    "\<forall>s lo hi k r. srcs s = Some (lo, hi, k, r) \<longrightarrow>
       lo < hi \<and> hi - lo = 2 ^ k \<and>
       rs_table rst s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
       r \<in> dom (rs_regs rst) \<union> rs_released rst \<and>
       (\<forall>er. rs_regs rst r = Some er \<longrightarrow> re_prepared er \<and> r \<in> re_origins er) \<and>
       (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', r) \<longrightarrow> s' = s)"
    "\<forall>r er. rs_regs rst r = Some er \<longrightarrow>
       (\<forall>(inp, ep) \<in> set (re_writers er).
          inp \<in> dom (rs_regs rst) \<union> rs_released rst \<and>
          (\<forall>ei. rs_regs rst inp = Some ei \<longrightarrow> ep \<le> re_epoch ei))"
    "\<forall>r er ce. rs_regs rst r = Some er \<longrightarrow> cl_regs cst r = Some ce \<longrightarrow>
       cre_qubits ce = re_qubits er \<and> cre_width ce = re_width er \<and>
       cre_epoch ce = re_epoch er \<and> cre_writers ce = re_writers er \<and>
       cre_prepared ce = re_prepared er \<and> cre_origins ce = re_origins er \<and>
       (re_prepared er \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, r))) \<and>
       (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val er \<omega> = Some z \<and> in_sbits (re_width er) z)) \<and>
       (\<not> re_is_rv er \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val er \<omega>1 = re_val er \<omega>2)) \<and>
       (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins er \<longrightarrow> u1 s = u2 s) \<longrightarrow>
          re_val er (lift_outcome srcs u1) = re_val er (lift_outcome srcs u2)) \<and>
       reg_writer_ok rst cst srcs r er ce"
    "\<forall>u \<in> src_dom srcs (live_srcs rst srcs). encodes_ket rst cst srcs u (encode_ket rst cst srcs u)"
    "inj_on (encode_ket rst cst srcs) (src_dom srcs (live_srcs rst srcs))"
    "apply_gates (cl_gates cst) (ket (\<lambda>_. False)) =
       (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst srcs)))))) *
            (\<Sum>u \<in> src_dom srcs (live_srcs rst srcs). ket (encode_ket rst cst srcs u) b))"
  using assms unfolding sim_inv_def by (elim conjE)

lemma sim_inv_init:
  "sim_inv (init_reg_state pool) (init_circ_lower_state pool tmp_w) Map.empty"
proof -
  have enc0: "encodes_ket (init_reg_state pool) (init_circ_lower_state pool tmp_w) Map.empty (\<lambda>_. undefined) (\<lambda>_. False)"
    by (simp add: encodes_ket_def init_reg_state_def init_circ_lower_state_def)
  have uniq0: "\<And>b. encodes_ket (init_reg_state pool) (init_circ_lower_state pool tmp_w) Map.empty (\<lambda>_. undefined) b \<Longrightarrow> b = (\<lambda>_. False)"
    by (rule encodes_ket_unique[OF wf_circ_lower_state_init _ _ _ _ _ _ enc0])
       (auto simp: init_reg_state_def init_circ_lower_state_def)
  have ek0: "encode_ket (init_reg_state pool) (init_circ_lower_state pool tmp_w) Map.empty (\<lambda>_. undefined) = (\<lambda>_. False)"
    unfolding encode_ket_def
    by (rule the_equality) (rule enc0, rule uniq0)
  show ?thesis
    unfolding sim_inv_def
  proof (intro conjI)
    show "wf_reg_state (init_reg_state pool)" by simp
    show "wf_circ_lower_state (init_circ_lower_state pool tmp_w)" by (rule wf_circ_lower_state_init)
    show "rs_pool (init_reg_state pool) = cl_pool (init_circ_lower_state pool tmp_w)"
      and "rs_free (init_reg_state pool) = cl_free (init_circ_lower_state pool tmp_w)"
      and "rs_released (init_reg_state pool) = cl_released (init_circ_lower_state pool tmp_w)"
      and "dom (rs_regs (init_reg_state pool)) = dom (cl_regs (init_circ_lower_state pool tmp_w))"
      and "\<forall>q < rs_pool (init_reg_state pool). q \<in> rs_free (init_reg_state pool) \<or>
             (\<exists>r er. rs_regs (init_reg_state pool) r = Some er \<and> q \<in> set (re_qubits er))"
      and "dom Map.empty = dom (rs_table (init_reg_state pool))"
      by (auto simp: init_reg_state_def init_circ_lower_state_def)
    show "\<forall>u \<in> src_dom Map.empty (live_srcs (init_reg_state pool) Map.empty).
            encodes_ket (init_reg_state pool) (init_circ_lower_state pool tmp_w) Map.empty u
              (encode_ket (init_reg_state pool) (init_circ_lower_state pool tmp_w) Map.empty u)"
      using enc0 ek0 by (simp add: live_srcs_def)
    show "inj_on (encode_ket (init_reg_state pool) (init_circ_lower_state pool tmp_w) Map.empty)
            (src_dom Map.empty (live_srcs (init_reg_state pool) Map.empty))"
      by (simp add: live_srcs_def)
    show "apply_gates (cl_gates (init_circ_lower_state pool tmp_w)) (ket (\<lambda>_. False)) =
          (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom Map.empty (live_srcs (init_reg_state pool) Map.empty)))))) *
               (\<Sum>u \<in> src_dom Map.empty (live_srcs (init_reg_state pool) Map.empty).
                  ket (encode_ket (init_reg_state pool) (init_circ_lower_state pool tmp_w) Map.empty u) b))"
      using ek0 by (simp add: init_circ_lower_state_def live_srcs_def)
  qed (auto simp: init_reg_state_def init_circ_lower_state_def)
qed

lemma encode_ket_eqI:
  assumes "sim_inv rst cst srcs" and "u \<in> src_dom srcs (live_srcs rst srcs)"
    and "encodes_ket rst cst srcs u b"
  shows "encode_ket rst cst srcs u = b"
proof -
  from assms(1) have hwf: "wf_circ_lower_state cst"
    and hp: "cl_pool cst = rs_pool rst" and hf: "cl_free cst = rs_free rst"
    and hd: "dom (cl_regs cst) = dom (rs_regs rst)"
    and hq: "\<forall>r er ce. rs_regs rst r = Some er \<longrightarrow> cl_regs cst r = Some ce \<longrightarrow> cre_qubits ce = re_qubits er"
    and hcov: "\<forall>q < rs_pool rst. q \<in> rs_free rst \<or> (\<exists>r er. rs_regs rst r = Some er \<and> q \<in> set (re_qubits er))"
    and henc: "encodes_ket rst cst srcs u (encode_ket rst cst srcs u)"
    using assms(2) unfolding sim_inv_def by auto
  show ?thesis
    by (rule encodes_ket_unique[OF hwf hp hf hd hq hcov henc assms(3)])
qed

lemma apply_gates_hadamard_low_gates_rev:
  assumes "distinct qs" and "k \<le> length qs" and "\<forall>q \<in> set (take k qs). \<not> b q"
  shows "apply_gates (rev_gate_list (hadamard_low_gates qs k))
           (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ k))) *
                 (\<Sum>u < 2 ^ k. ket (set_bits_nat b (take k qs) u) b')) = ket b"
proof -
  have wf_h: "\<forall>g \<in> set (hadamard_low_gates qs k). distinct (gate_wires g)"
    by (auto simp: hadamard_low_gates_def)
  show ?thesis
    using apply_gates_hadamard_low_gates[OF assms]
          apply_gates_inverse[OF wf_h, of "ket b"]
    by simp
qed

lemma sim_inv_reg_entry_eq:
  assumes "sim_inv rst cst srcs" and "rs_regs rst r = Some er" and "cl_regs cst r = Some ce"
  shows "cre_qubits ce = re_qubits er"
    and "cre_width ce = re_width er"
    and "cre_epoch ce = re_epoch er"
    and "cre_writers ce = re_writers er"
    and "cre_prepared ce = re_prepared er"
    and "cre_origins ce = re_origins er"
proof -
  from assms(1) have h: "\<forall>r er ce. rs_regs rst r = Some er \<longrightarrow> cl_regs cst r = Some ce \<longrightarrow>
    cre_qubits ce = re_qubits er \<and> cre_width ce = re_width er \<and> cre_epoch ce = re_epoch er \<and>
    cre_writers ce = re_writers er \<and> cre_prepared ce = re_prepared er \<and> cre_origins ce = re_origins er"
    unfolding sim_inv_def by auto
  from h assms(2,3) show "cre_qubits ce = re_qubits er" "cre_width ce = re_width er"
    "cre_epoch ce = re_epoch er" "cre_writers ce = re_writers er"
    "cre_prepared ce = re_prepared er" "cre_origins ce = re_origins er"
    by auto
qed

lemma sim_inv_writers_intact_eq:
  assumes "sim_inv rst cst srcs"
  shows "cl_writers_intact (cl_regs cst) ws = reg_writers_intact (rs_regs rst) ws"
proof -
  from assms have dom_eq: "dom (rs_regs rst) = dom (cl_regs cst)"
    and ep_eq: "\<forall>r er ce. rs_regs rst r = Some er \<longrightarrow> cl_regs cst r = Some ce \<longrightarrow> cre_epoch ce = re_epoch er"
    unfolding sim_inv_def by auto
  show ?thesis
    unfolding cl_writers_intact_def reg_writers_intact_def
  proof (intro ball_cong[OF refl])
    fix p assume "p \<in> set ws"
    obtain inp ep where pe: "p = (inp, ep)" by (cases p) auto
    show "(case p of (inp, ep) \<Rightarrow> \<exists>ei. cl_regs cst inp = Some ei \<and> cre_epoch ei = ep) =
          (case p of (inp, ep) \<Rightarrow> \<exists>ei. rs_regs rst inp = Some ei \<and> re_epoch ei = ep)"
      using pe dom_eq ep_eq
      by (cases "rs_regs rst inp"; cases "cl_regs cst inp") (auto simp: domIff)
  qed
qed

lemma sim_inv_no_live_dependents_eq:
  assumes "sim_inv rst cst srcs"
  shows "cl_no_live_dependents (cl_regs cst) r = reg_no_live_dependents (rs_regs rst) r"
proof -
  from assms have dom_eq: "dom (rs_regs rst) = dom (cl_regs cst)"
    and org_eq: "\<forall>r er ce. rs_regs rst r = Some er \<longrightarrow> cl_regs cst r = Some ce \<longrightarrow> cre_origins ce = re_origins er"
    unfolding sim_inv_def by auto
  show ?thesis
    unfolding cl_no_live_dependents_def reg_no_live_dependents_def
  proof (intro iffI allI impI)
    fix d ed assume h: "\<forall>d ed. d \<noteq> r \<longrightarrow> cl_regs cst d = Some ed \<longrightarrow> r \<notin> cre_origins ed"
      and ne: "d \<noteq> r" and hd: "rs_regs rst d = Some ed"
    from dom_eq hd obtain cd where hcd: "cl_regs cst d = Some cd" by auto
    from h ne hcd org_eq hd show "r \<notin> re_origins ed" by blast
  next
    fix d ed assume h: "\<forall>d ed. d \<noteq> r \<longrightarrow> rs_regs rst d = Some ed \<longrightarrow> r \<notin> re_origins ed"
      and ne: "d \<noteq> r" and hcd: "cl_regs cst d = Some ed"
    from dom_eq hcd obtain rd where hrd: "rs_regs rst d = Some rd" by auto
    from h ne hrd org_eq hcd show "r \<notin> cre_origins ed" by blast
  qed
qed

lemma sim_inv_release_ok_eq:
  assumes "sim_inv rst cst srcs" and "rs_regs rst r = Some er" and "cl_regs cst r = Some ce"
  shows "cl_release_ok cst ret_reg r ce = reg_release_ok rst ret_reg r er"
  unfolding cl_release_ok_def reg_release_ok_def
  using sim_inv_reg_entry_eq[OF assms] sim_inv_writers_intact_eq[OF assms(1)]
        sim_inv_no_live_dependents_eq[OF assms(1)]
  by simp

lemma sim_inv_release_step:
  assumes inv: "sim_inv rst cst srcs"
    and hr: "rs_regs rst r = Some er" and hce: "cl_regs cst r = Some ce"
    and rok: "cl_release_ok cst ret_reg r ce"
    and rst'_eq: "rst' = RegState (rs_pool rst) (rs_free rst \<union> set (re_qubits er))
                                 ((rs_regs rst)(r := None)) (insert r (rs_released rst)) (rs_table rst)"
    and cst'_eq: "cst' = CircLowerState (cl_pool cst) (cl_carry cst) (cl_tmp cst) (cl_total cst)
                                        (cl_free cst \<union> set (cre_qubits ce))
                                        ((cl_regs cst)(r := None)) (insert r (cl_released cst))
                                        (cl_gates cst @ rev_gate_list (cre_gates ce))"
  shows "apply_gates (rev_gate_list (cre_gates ce)) (apply_gates (cl_gates cst) (ket (\<lambda>_. False))) =
         (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
              (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). ket (encode_ket rst' cst' srcs u) b))"
    and "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). encodes_ket rst' cst' srcs u (encode_ket rst' cst' srcs u)"
    and "inj_on (encode_ket rst' cst' srcs) (src_dom srcs (live_srcs rst' srcs))"
    and "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). \<forall>q \<in> set (cre_qubits ce). \<not> encode_ket rst' cst' srcs u q"
proof -
  from inv obtain wfr: "wf_reg_state rst" and wfc: "wf_circ_lower_state cst"
    and hpool: "rs_pool rst = cl_pool cst" and hfree: "rs_free rst = cl_free cst"
    and hrel: "rs_released rst = cl_released cst"
    and hdom_r: "dom (rs_regs rst) = dom (cl_regs cst)"
    and hcov: "\<forall>q < rs_pool rst. q \<in> rs_free rst \<or> (\<exists>r' er'. rs_regs rst r' = Some er' \<and> q \<in> set (re_qubits er'))"
    and hdom_s: "dom srcs = dom (rs_table rst)"
    and hsrcs: "\<forall>s lo hi k r'. srcs s = Some (lo, hi, k, r') \<longrightarrow>
        lo < hi \<and> hi - lo = 2 ^ k \<and>
        rs_table rst s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
        r' \<in> dom (rs_regs rst) \<union> rs_released rst \<and>
        (\<forall>er'. rs_regs rst r' = Some er' \<longrightarrow> re_prepared er' \<and> r' \<in> re_origins er') \<and>
        (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', r') \<longrightarrow> s' = s)"
    and h_ep: "\<forall>r' er'. rs_regs rst r' = Some er' \<longrightarrow> (\<forall>(inp, ep) \<in> set (re_writers er'). inp \<in> dom (rs_regs rst) \<union> rs_released rst \<and> (\<forall>ei. rs_regs rst inp = Some ei \<longrightarrow> ep \<le> re_epoch ei))"
    and hreg_all: "\<forall>r' er' ce'. rs_regs rst r' = Some er' \<longrightarrow> cl_regs cst r' = Some ce' \<longrightarrow>
        cre_qubits ce' = re_qubits er' \<and> cre_width ce' = re_width er' \<and>
        cre_epoch ce' = re_epoch er' \<and> cre_writers ce' = re_writers er' \<and>
        cre_prepared ce' = re_prepared er' \<and> cre_origins ce' = re_origins er' \<and>
        (re_prepared er' \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, r'))) \<and>
        (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val er' \<omega> = Some z \<and> in_sbits (re_width er') z)) \<and>
        (\<not> re_is_rv er' \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val er' \<omega>1 = re_val er' \<omega>2)) \<and>
        (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins er' \<longrightarrow> u1 s = u2 s) \<longrightarrow>
           re_val er' (lift_outcome srcs u1) = re_val er' (lift_outcome srcs u2)) \<and>
        reg_writer_ok rst cst srcs r' er' ce'"
    and henc_all: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs). encodes_ket rst cst srcs u (encode_ket rst cst srcs u)"
    and hinj: "inj_on (encode_ket rst cst srcs) (src_dom srcs (live_srcs rst srcs))"
    and state_eq: "apply_gates (cl_gates cst) (ket (\<lambda>_. False)) =
       (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst srcs)))))) *
            (\<Sum>u \<in> src_dom srcs (live_srcs rst srcs). ket (encode_ket rst cst srcs u) b))"
    by (rule sim_inv_E)
  from hreg_all hr hce have w_ok: "reg_writer_ok rst cst srcs r er ce"
    and hreg_eq: "cre_qubits ce = re_qubits er" "cre_width ce = re_width er"
                 "cre_writers ce = re_writers er" "cre_prepared ce = re_prepared er"
                 "cre_origins ce = re_origins er" by auto
  have fin_L: "finite (live_srcs rst srcs)"
  proof -
    have sub: "live_srcs rst srcs \<subseteq> dom srcs" by (auto simp: live_srcs_def)
    have fin_t: "finite (dom (rs_table rst))" using wfr by (simp add: wf_reg_state_def wf_table_def)
    show ?thesis using sub fin_t hdom_s by (simp add: finite_subset)
  qed
  have dq: "distinct (cre_qubits ce)" and lq: "length (cre_qubits ce) = cre_width ce"
    and q_sub: "set (cre_qubits ce) \<subseteq> {..<cl_pool cst}"
    and hcarry: "cl_carry cst = cl_pool cst"
    and htmp: "cl_tmp cst = [cl_pool cst + 1 ..< cl_total cst]"
    and htot: "cl_pool cst < cl_total cst"
    and hcl_regs: "\<forall>r' ce'. cl_regs cst r' = Some ce' \<longrightarrow> distinct (cre_qubits ce') \<and>
                   set (cre_qubits ce') \<subseteq> {..<cl_pool cst} \<and> set (cre_qubits ce') \<inter> cl_free cst = {} \<and>
                   (\<forall>g \<in> set (cre_gates ce'). wf_circ_gate (cl_total cst) g)"
    using wfc hce unfolding wf_circ_lower_state_def by blast+
  have wfc': "wf_circ_lower_state cst'"
    by (rule lower_reg_op_preserves_wf[OF wfc, of ret_reg "VRRelease r"])
       (simp add: lower_reg_op_def hce rok cst'_eq)
  have hcov': "\<forall>q < rs_pool rst'. q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
  proof (intro allI impI)
    fix q assume hq: "q < rs_pool rst'"
    then have "q < rs_pool rst" using rst'_eq by simp
    from hcov[rule_format, OF this] show "q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
    proof
      assume "q \<in> rs_free rst" then show ?thesis using rst'_eq by simp
    next
      assume "\<exists>r' er'. rs_regs rst r' = Some er' \<and> q \<in> set (re_qubits er')"
      then obtain r' er' where hr': "rs_regs rst r' = Some er'" and qm: "q \<in> set (re_qubits er')" by blast
      show ?thesis
      proof (cases "r' = r")
        case True
        with hr' hr qm rst'_eq show ?thesis by simp
      next
        case False
        with hr' qm rst'_eq show ?thesis by auto
      qed
    qed
  qed
  have enc'_zero: "\<And>u b_u. u \<in> src_dom srcs (live_srcs rst srcs) \<Longrightarrow>
    encodes_ket rst cst srcs u b_u \<Longrightarrow>
    (\<forall>d ed. d \<noteq> r \<longrightarrow> rs_regs rst d = Some ed \<longrightarrow>
       re_val ed (lift_outcome srcs u) = re_val ed (lift_outcome srcs (restrict u (live_srcs rst' srcs)))) \<Longrightarrow>
    encodes_ket rst' cst' srcs (restrict u (live_srcs rst' srcs)) (set_bits_nat b_u (cre_qubits ce) 0)"
  proof -
    fix u b_u assume hu: "u \<in> src_dom srcs (live_srcs rst srcs)"
      and hb: "encodes_ket rst cst srcs u b_u"
      and hval: "\<forall>d ed. d \<noteq> r \<longrightarrow> rs_regs rst d = Some ed \<longrightarrow>
                   re_val ed (lift_outcome srcs u) = re_val ed (lift_outcome srcs (restrict u (live_srcs rst' srcs)))"
    let ?b0 = "set_bits_nat b_u (cre_qubits ce) 0"
    have other_ok:
      "\<exists>z. re_val ed (lift_outcome srcs (restrict u (live_srcs rst' srcs))) = Some z \<and> read_bits_int ?b0 (re_qubits ed) = z"
      if ne: "d \<noteq> r" and hd: "rs_regs rst d = Some ed" for d ed
    proof -
      from wfr hr hd ne have disj: "set (re_qubits er) \<inter> set (re_qubits ed) = {}"
        unfolding wf_reg_state_def by blast
      from hb hd obtain z where hz: "re_val ed (lift_outcome srcs u) = Some z"
        and hrb: "read_bits_int b_u (re_qubits ed) = z" unfolding encodes_ket_def by blast
      have hrb2: "read_bits_int ?b0 (re_qubits ed) = z"
        using hrb
      proof (subst read_bits_int_cong[of "re_qubits ed" ?b0 b_u])
        show "\<forall>q \<in> set (re_qubits ed). ?b0 q = b_u q"
        proof
          fix q assume hq: "q \<in> set (re_qubits ed)"
          have "q \<notin> set (cre_qubits ce)" using disj hreg_eq(1) hq by auto
          then show "?b0 q = b_u q" by simp
        qed
      qed simp
      show ?thesis
        by (intro exI[of _ z] conjI) (use hval[rule_format, OF ne hd] hz hrb2 in simp_all)
    qed
    have r_zero: "\<forall>q \<in> set (cre_qubits ce). \<not> ?b0 q"
      using set_bits_nat_zero_eq_set_false[OF dq, of ?b0]
      by (auto simp: set_bits_nat_overwrite[OF dq])
    have carry_n: "cl_carry cst \<notin> set (cre_qubits ce)" using q_sub hcarry by auto
    have tmp_n: "set (cl_tmp cst) \<inter> set (cre_qubits ce) = {}" using q_sub htmp by auto
    have ge_n: "\<forall>q \<ge> cl_total cst. q \<notin> set (cre_qubits ce)" using q_sub htot by auto
    have fr_n: "\<forall>q \<in> cl_free cst. q \<notin> set (cre_qubits ce)"
      using hcl_regs hce by auto
    show "encodes_ket rst' cst' srcs (restrict u (live_srcs rst' srcs)) ?b0"
      unfolding encodes_ket_def
    proof (intro conjI ballI allI impI)
      show "q \<ge> cl_total cst' \<Longrightarrow> \<not> ?b0 q" for q
        using hb ge_n cst'_eq by (auto simp: encodes_ket_def)
      show "q \<in> cl_free cst' \<Longrightarrow> \<not> ?b0 q" for q
        using hb r_zero fr_n cst'_eq by (auto simp: encodes_ket_def)
      show "\<not> ?b0 (cl_carry cst')"
        using hb carry_n cst'_eq by (auto simp: encodes_ket_def)
      show "q \<in> set (cl_tmp cst') \<Longrightarrow> \<not> ?b0 q" for q
        using hb tmp_n cst'_eq by (auto simp: encodes_ket_def disjoint_iff)
      fix d ed assume hd': "rs_regs rst' d = Some ed"
      then have ne: "d \<noteq> r" and old: "rs_regs rst d = Some ed"
        using rst'_eq by (auto split: if_splits)
      show "\<exists>z. re_val ed (lift_outcome srcs (restrict u (live_srcs rst' srcs))) = Some z \<and> read_bits_int ?b0 (re_qubits ed) = z"
        by (rule other_ok[OF ne old])
    qed
  qed
  have enc'_uniq: "\<And>u b1 b2. encodes_ket rst' cst' srcs u b1 \<Longrightarrow> encodes_ket rst' cst' srcs u b2 \<Longrightarrow> b1 = b2"
    by (rule encodes_ket_unique[OF wfc' _ _ _ _ hcov'])
       (use hpool hfree hdom_r hreg_all hr hce rst'_eq cst'_eq in auto)
  have w_intact: "cl_writers_intact (cl_regs cst) (cre_writers ce)"
    using rok by (simp add: cl_release_ok_def)
  have res_all:
    "apply_gates (rev_gate_list (cre_gates ce)) (apply_gates (cl_gates cst) (ket (\<lambda>_. False))) =
         (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
              (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). ket (encode_ket rst' cst' srcs u) b)) \<and>
     (\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). encodes_ket rst' cst' srcs u (encode_ket rst' cst' srcs u)) \<and>
     inj_on (encode_ket rst' cst' srcs) (src_dom srcs (live_srcs rst' srcs)) \<and>
     (\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). \<forall>q \<in> set (cre_qubits ce). \<not> encode_ket rst' cst' srcs u q)"
  proof (cases "cre_prepared ce")
    case False
    have L_eq: "live_srcs rst' srcs = live_srcs rst srcs"
      using rst'_eq hr hsrcs False hreg_eq(4)
      by (auto simp: live_srcs_def)
    have rest_id: "\<And>u. u \<in> src_dom srcs (live_srcs rst' srcs) \<Longrightarrow> restrict u (live_srcs rst' srcs) = u"
      by (intro ext) (auto simp: src_dom_def PiE_def extensional_def restrict_def)
    have enc'_u: "\<And>u. u \<in> src_dom srcs (live_srcs rst' srcs) \<Longrightarrow>
      encodes_ket rst' cst' srcs u (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits ce) 0)"
      using enc'_zero henc_all L_eq rest_id by fastforce
    have ek'_eq:
      "encode_ket rst' cst' srcs u = set_bits_nat (encode_ket rst cst srcs u) (cre_qubits ce) 0"
      if hu: "u \<in> src_dom srcs (live_srcs rst' srcs)" for u
      by (subst encode_ket_def)
         (rule the_equality[where P="encodes_ket rst' cst' srcs u", OF enc'_u[OF hu]],
          erule enc'_uniq[OF _ enc'_u[OF hu]])
    from w_ok w_intact False have pr_g: "gates_rev_frame_on (cre_gates ce) (writer_rd_set cst ce) (set (cre_qubits ce) \<union> set (cl_tmp cst))"
      and fwd: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
                  apply_gates (cre_gates ce) (ket (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits ce) 0)) =
                  ket (encode_ket rst cst srcs u)"
      by (simp_all add: reg_writer_ok_def)
    have wf_g: "\<forall>g \<in> set (cre_gates ce). distinct (gate_wires g)"
      using pr_g by (auto simp: gates_rev_frame_on_def gates_pure_rev_def)
    have rev_step: "\<And>u. u \<in> src_dom srcs (live_srcs rst srcs) \<Longrightarrow>
      apply_gates (rev_gate_list (cre_gates ce)) (ket (encode_ket rst cst srcs u)) =
      ket (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits ce) 0)"
      using fwd apply_gates_inverse[OF wf_g] by metis
    have c1: "apply_gates (rev_gate_list (cre_gates ce)) (apply_gates (cl_gates cst) (ket (\<lambda>_. False))) =
          (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
               (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). ket (encode_ket rst' cst' srcs u) b))"
      using state_eq L_eq
      apply (simp add: apply_gates_scale apply_gates_sum divide_inverse mult.commute)
      apply (intro ext)
      apply (simp add: rev_step ek'_eq)
      done
    have c2: "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). encodes_ket rst' cst' srcs u (encode_ket rst' cst' srcs u)"
      by (metis ek'_eq enc'_u)
    have c3: "inj_on (encode_ket rst' cst' srcs) (src_dom srcs (live_srcs rst' srcs))"
    proof (rule inj_onI)
      fix u1 u2 assume h1: "u1 \<in> src_dom srcs (live_srcs rst' srcs)"
        and h2: "u2 \<in> src_dom srcs (live_srcs rst' srcs)"
        and eq: "encode_ket rst' cst' srcs u1 = encode_ket rst' cst' srcs u2"
      have "ket (encode_ket rst cst srcs u1) = ket (encode_ket rst cst srcs u2)"
        using fwd L_eq h1 h2 ek'_eq eq by metis
      then have "encode_ket rst cst srcs u1 = encode_ket rst cst srcs u2"
        by (metis fun_cong ket_def one_neq_zero)
      then show "u1 = u2" using hinj L_eq h1 h2 by (auto simp: inj_on_def)
    qed
    have c4: "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). \<forall>q \<in> set (cre_qubits ce). \<not> encode_ket rst' cst' srcs u q"
      using ek'_eq enc'_u cst'_eq by (auto simp: encodes_ket_def)
    show ?thesis using c1 c2 c3 c4 by blast
  next
    case True
    from w_ok w_intact True obtain s_r lo hi k tail_gs where
      hs_r: "srcs s_r = Some (lo, hi, k, r)" and kle: "k \<le> cre_width ce" and
      gs_eq: "cre_gates ce = hadamard_low_gates (cre_qubits ce) k @ tail_gs" and
      pr_t: "gates_rev_frame_on tail_gs (writer_rd_set cst ce) (set (cre_qubits ce) \<union> set (cl_tmp cst))" and
      fwd_t: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
                apply_gates tail_gs
                  (ket (set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits ce) 0)
                                     (take k (cre_qubits ce)) (u s_r))) =
                ket (encode_ket rst cst srcs u)"
      by (auto simp: reg_writer_ok_def)
    have s_r_in: "s_r \<in> live_srcs rst srcs" using hs_r hr by (auto simp: live_srcs_def)
    have L_eq: "live_srcs rst' srcs = live_srcs rst srcs - {s_r}"
      using rst'_eq hr hs_r hsrcs
      by (auto simp: live_srcs_def)
    have no_dep: "reg_no_live_dependents (rs_regs rst) r"
      using rok sim_inv_release_ok_eq[OF inv hr hce] True hreg_eq(4)
      by (simp add: reg_release_ok_def)
    have wf_t: "\<forall>g \<in> set tail_gs. distinct (gate_wires g)"
      using pr_t by (auto simp: gates_rev_frame_on_def gates_pure_rev_def)
    have rev_t: "\<And>u. u \<in> src_dom srcs (live_srcs rst srcs) \<Longrightarrow>
      apply_gates (rev_gate_list tail_gs) (ket (encode_ket rst cst srcs u)) =
      ket (set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits ce) 0)
                        (take k (cre_qubits ce)) (u s_r))"
      using fwd_t apply_gates_inverse[OF wf_t] by metis
    have enc'_uv: "\<And>u v. u \<in> src_dom srcs (live_srcs rst' srcs) \<Longrightarrow> v < 2 ^ k \<Longrightarrow>
      encodes_ket rst' cst' srcs u (set_bits_nat (encode_ket rst cst srcs (u(s_r := v))) (cre_qubits ce) 0)"
    proof -
      fix u and v :: nat assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)" and hv: "v < 2 ^ k"
      have uv_in: "u(s_r := v) \<in> src_dom srcs (live_srcs rst srcs)"
        using hu hv hs_r s_r_in L_eq by (auto simp: src_dom_def PiE_def extensional_def)
      have rest_uv: "restrict (u(s_r := v)) (live_srcs rst' srcs) = u"
        using hu L_eq by (intro ext) (auto simp: src_dom_def PiE_def extensional_def restrict_def)
      have hval: "\<forall>d ed. d \<noteq> r \<longrightarrow> rs_regs rst d = Some ed \<longrightarrow>
                   re_val ed (lift_outcome srcs (u(s_r := v))) = re_val ed (lift_outcome srcs u)"
      proof (intro allI impI)
        fix d ed assume ne: "d \<noteq> r" and hd: "rs_regs rst d = Some ed"
        from no_dep ne hd have r_n_org: "r \<notin> re_origins ed"
          by (simp add: reg_no_live_dependents_def)
        from hdom_r hd obtain cd where hcd: "cl_regs cst d = Some cd" by auto
        have agree: "\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins ed \<longrightarrow> (u(s_r := v)) s = u s"
        proof (intro ballI impI)
          fix s assume "s \<in> live_srcs rst srcs" and ho: "src_owner (the (srcs s)) \<in> re_origins ed"
          have "s \<noteq> s_r" using ho hs_r r_n_org by (auto simp: src_owner_def)
          then show "(u(s_r := v)) s = u s" by simp
        qed
        from hreg_all hd hcd agree show "re_val ed (lift_outcome srcs (u(s_r := v))) = re_val ed (lift_outcome srcs u)"
          by blast
      qed
      show "encodes_ket rst' cst' srcs u (set_bits_nat (encode_ket rst cst srcs (u(s_r := v))) (cre_qubits ce) 0)"
        using enc'_zero[OF uv_in] henc_all uv_in rest_uv hval by simp
    qed
    have ek'_eq:
      "encode_ket rst' cst' srcs u = set_bits_nat (encode_ket rst cst srcs (u(s_r := v))) (cre_qubits ce) 0"
      if hu: "u \<in> src_dom srcs (live_srcs rst' srcs)" and hv: "v < 2 ^ k" for u v
      by (subst encode_ket_def)
         (rule the_equality[where P="encodes_ket rst' cst' srcs u", OF enc'_uv[OF hu hv]],
          erule enc'_uniq[OF _ enc'_uv[OF hu hv]])
    have card_eq: "real (card (src_dom srcs (live_srcs rst srcs))) =
                   real (card (src_dom srcs (live_srcs rst' srcs))) * 2 ^ k"
    proof -
      have bij: "bij_betw (\<lambda>(u_rest, v). u_rest(s_r := v))
                   (src_dom srcs (live_srcs rst' srcs) \<times> {..<2 ^ k})
                   (src_dom srcs (live_srcs rst srcs))"
        using src_dom_split[of "live_srcs rst srcs" s_r srcs lo hi k r] fin_L s_r_in hs_r L_eq by simp
      have "card (src_dom srcs (live_srcs rst srcs)) =
            card (src_dom srcs (live_srcs rst' srcs)) * 2 ^ k"
        using bij_betw_same_card[OF bij, symmetric] by (simp add: card_cartesian_product)
      then show ?thesis by simp
    qed
    have sqrt_eq: "1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst srcs))))) =
                   (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
                   (1 / complex_of_real (sqrt (2 ^ k)))"
      using card_eq by (simp add: real_sqrt_mult flip: of_real_mult)
    have sum_split: "\<And>f :: (nat \<Rightarrow> nat) \<Rightarrow> complex. (\<Sum>u \<in> src_dom srcs (live_srcs rst srcs). f u) =
                         (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). \<Sum>v < 2 ^ k. f (u(s_r := v)))"
    proof -
      fix f :: "(nat \<Rightarrow> nat) \<Rightarrow> complex"
      have bij: "bij_betw (\<lambda>(u_rest, v). u_rest(s_r := v))
                   (src_dom srcs (live_srcs rst' srcs) \<times> {..<2 ^ k})
                   (src_dom srcs (live_srcs rst srcs))"
        using src_dom_split[of "live_srcs rst srcs" s_r srcs lo hi k r] fin_L s_r_in hs_r L_eq by simp
      have "(\<Sum>u \<in> src_dom srcs (live_srcs rst srcs). f u) =
            (\<Sum>p \<in> src_dom srcs (live_srcs rst' srcs) \<times> {..<2 ^ k}. f (case p of (u, v) \<Rightarrow> u(s_r := v)))"
        by (rule sum.reindex_bij_betw[OF bij, symmetric])
      also have "... = (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). \<Sum>v < 2 ^ k. f (u(s_r := v)))"
        by (subst sum.cartesian_product, rule sum.cong[OF refl]) (auto split: prod.splits)
      finally show "(\<Sum>u \<in> src_dom srcs (live_srcs rst srcs). f u) =
                    (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). \<Sum>v < 2 ^ k. f (u(s_r := v)))" .
    qed
    have b0_tk_f:
      "\<forall>q \<in> set (take k (cre_qubits ce)). \<not> encode_ket rst' cst' srcs u q"
      if hu: "u \<in> src_dom srcs (live_srcs rst' srcs)" for u
    proof -
      have zero_p: "(0 :: nat) < 2 ^ k" by simp
      show ?thesis
        using ek'_eq[OF hu zero_p] enc'_uv[OF hu zero_p] cst'_eq
        by (auto simp: encodes_ket_def dest!: in_set_takeD)
    qed
    have klq: "k \<le> length (cre_qubits ce)" using kle lq by simp
    have "apply_gates (rev_gate_list (cre_gates ce)) (apply_gates (cl_gates cst) (ket (\<lambda>_. False))) =
          apply_gates (rev_gate_list (hadamard_low_gates (cre_qubits ce) k))
            (apply_gates (rev_gate_list tail_gs)
              (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst srcs)))))) *
                   (\<Sum>u \<in> src_dom srcs (live_srcs rst srcs). ket (encode_ket rst cst srcs u) b)))"
      using gs_eq state_eq by simp
    also have "... =
          apply_gates (rev_gate_list (hadamard_low_gates (cre_qubits ce) k))
            (apply_gates (rev_gate_list tail_gs)
              (\<lambda>b'. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs))))) *
                     (1 / complex_of_real (sqrt (2 ^ k)))) *
                    (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs).
                       \<Sum>v < 2 ^ k. ket (encode_ket rst cst srcs (u(s_r := v))) b')))"
      using sqrt_eq sum_split by simp
    also have "... =
          (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
               (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs).
                  apply_gates (rev_gate_list (hadamard_low_gates (cre_qubits ce) k))
                    (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ k))) *
                          (\<Sum>v < 2 ^ k. ket (set_bits_nat (encode_ket rst' cst' srcs u) (take k (cre_qubits ce)) v) b')) b))"
    proof (intro ext)
      fix b
      have uv_in: "\<And>u v. u \<in> src_dom srcs (live_srcs rst' srcs) \<Longrightarrow> v < 2 ^ k \<Longrightarrow>
                          u(s_r := v) \<in> src_dom srcs (live_srcs rst srcs)"
        using hs_r s_r_in L_eq by (auto simp: src_dom_def PiE_def extensional_def)
      show "apply_gates (rev_gate_list (hadamard_low_gates (cre_qubits ce) k))
              (apply_gates (rev_gate_list tail_gs)
                (\<lambda>b'. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs))))) *
                       (1 / complex_of_real (sqrt (2 ^ k)))) *
                      (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs).
                         \<Sum>v < 2 ^ k. ket (encode_ket rst cst srcs (u(s_r := v))) b'))) b =
            (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
            (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs).
               apply_gates (rev_gate_list (hadamard_low_gates (cre_qubits ce) k))
                 (\<lambda>b'. (1 / complex_of_real (sqrt (2 ^ k))) *
                       (\<Sum>v < 2 ^ k. ket (set_bits_nat (encode_ket rst' cst' srcs u) (take k (cre_qubits ce)) v) b')) b)"
      proof -
        have inner_eq:
          "apply_gates (rev_gate_list tail_gs)
             (\<lambda>b'. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs))))) *
                    (1 / complex_of_real (sqrt (2 ^ k)))) *
                   (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs).
                      \<Sum>v < 2 ^ k. ket (encode_ket rst cst srcs (u(s_r := v))) b')) =
           (\<lambda>b'. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
                 (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs).
                    (1 / complex_of_real (sqrt (2 ^ k))) *
                    (\<Sum>v < 2 ^ k. ket (set_bits_nat (encode_ket rst' cst' srcs u) (take k (cre_qubits ce)) v) b')))"
          apply (intro ext)
          apply (subst apply_gates_scale)
          apply (simp only: apply_gates_sum)
          apply (simp only: mult.assoc sum_distrib_left)
          apply (intro sum.cong[OF refl] arg_cong[where f="\<lambda>x. _ * x"])
          apply (simp add: rev_t ek'_eq uv_in)
          done
        show ?thesis
          by (subst inner_eq, simp add: apply_gates_scale apply_gates_sum divide_inverse mult.commute)
      qed
    qed
    also have "... =
          (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
               (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). ket (encode_ket rst' cst' srcs u) b))"
      using apply_gates_hadamard_low_gates_rev[OF dq klq b0_tk_f]
      by (intro ext arg_cong[where f="\<lambda>x. _ * x"] sum.cong[OF refl]) simp
    finally have c1: "apply_gates (rev_gate_list (cre_gates ce)) (apply_gates (cl_gates cst) (ket (\<lambda>_. False))) =
                  (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
                       (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). ket (encode_ket rst' cst' srcs u) b))" .
    have c2: "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). encodes_ket rst' cst' srcs u (encode_ket rst' cst' srcs u)"
      by (intro ballI) (use ek'_eq[of _ 0] enc'_uv[of _ 0] in simp)
    have c3: "inj_on (encode_ket rst' cst' srcs) (src_dom srcs (live_srcs rst' srcs))"
    proof (rule inj_onI)
      fix u1 u2 assume h1: "u1 \<in> src_dom srcs (live_srcs rst' srcs)"
        and h2: "u2 \<in> src_dom srcs (live_srcs rst' srcs)"
        and eq: "encode_ket rst' cst' srcs u1 = encode_ket rst' cst' srcs u2"
      have z1: "u1(s_r := 0) \<in> src_dom srcs (live_srcs rst srcs)"
        and z2: "u2(s_r := 0) \<in> src_dom srcs (live_srcs rst srcs)"
        using h1 h2 hs_r s_r_in L_eq by (auto simp: src_dom_def PiE_def extensional_def)
      have "ket (encode_ket rst cst srcs (u1(s_r := 0))) = ket (encode_ket rst cst srcs (u2(s_r := 0)))"
        using fwd_t[rule_format, OF z1] fwd_t[rule_format, OF z2] ek'_eq[OF h1, of 0] ek'_eq[OF h2, of 0] eq
        by simp
      then have "encode_ket rst cst srcs (u1(s_r := 0)) = encode_ket rst cst srcs (u2(s_r := 0))"
        by (metis fun_cong ket_def one_neq_zero)
      then have ueq: "u1(s_r := 0) = u2(s_r := 0)" using hinj z1 z2 by (auto simp: inj_on_def)
      show "u1 = u2"
      proof (intro ext)
        fix s
        show "u1 s = u2 s"
        proof (cases "s = s_r")
          case True
          with h1 h2 L_eq show ?thesis by (simp add: src_dom_def PiE_def extensional_def)
        next
          case False
          with fun_cong[OF ueq, of s] show ?thesis by simp
        qed
      qed
    qed
    have c4: "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). \<forall>q \<in> set (cre_qubits ce). \<not> encode_ket rst' cst' srcs u q"
      using ek'_eq[of _ 0] enc'_uv[of _ 0] cst'_eq by (auto simp: encodes_ket_def)
    show ?thesis using c1 c2 c3 c4 by blast
  qed
  from res_all show "apply_gates (rev_gate_list (cre_gates ce)) (apply_gates (cl_gates cst) (ket (\<lambda>_. False))) =
         (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
              (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). ket (encode_ket rst' cst' srcs u) b))"
    and "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). encodes_ket rst' cst' srcs u (encode_ket rst' cst' srcs u)"
    and "inj_on (encode_ket rst' cst' srcs) (src_dom srcs (live_srcs rst' srcs))"
    and "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). \<forall>q \<in> set (cre_qubits ce). \<not> encode_ket rst' cst' srcs u q"
    by blast+
qed

section \<open>Cylinder-Set Measure Lemma for Uniform Product Tables\<close>

lemma emeasure_P_table_uniform_cyl:
  assumes wft: "wf_table \<Sigma>"
    and hdom: "dom srcs = dom \<Sigma>"
    and hsrcs: "\<forall>s lo hi k r. srcs s = Some (lo, hi, k, r) \<longrightarrow>
                  lo < hi \<and> hi - lo = 2 ^ k \<and>
                  \<Sigma> s = Some (embed_real_law (uniform_int_range_law lo hi))"
    and hu: "u \<in> src_dom srcs (dom srcs)"
  shows "emeasure (P_table \<Sigma>) {\<omega>. \<forall>s \<in> dom srcs. \<omega> s = lift_outcome srcs u s} =
         ennreal (1 / real (card (src_dom srcs (dom srcs))))"
proof -
  let ?S = "dom srcs"
  have finS: "finite ?S" using wft hdom by (simp add: wf_table_def)
  have space_eq: "\<And>i. space (hat_table \<Sigma> i) = UNIV"
    using is_err_law_hat_table[OF wft] by (simp add: is_err_law_def sets_eq_imp_space_eq)
  have sets_eq: "\<And>i. sets (hat_table \<Sigma> i) = sets real_err_M"
    using is_err_law_hat_table[OF wft] by (simp add: is_err_law_def)
  have cyl_eq: "{\<omega>. \<forall>s \<in> ?S. \<omega> s = lift_outcome srcs u s} =
                prod_emb UNIV (hat_table \<Sigma>) ?S (\<Pi>\<^sub>E s \<in> ?S. {lift_outcome srcs u s})"
    using space_eq by (auto simp: prod_emb_def PiE_def Pi_def restrict_def extensional_def)
  have meas_s: "{lift_outcome srcs u s} \<in> sets (hat_table \<Sigma> s)" if hs: "s \<in> ?S" for s
  proof -
    from hs hsrcs obtain lo hi k r where sm: "srcs s = Some (lo, hi, k, r)" by auto
    have "{lift_outcome srcs u s} = {Some (of_int (lo + int (u s)))}"
      using sm by (simp add: lift_outcome_def)
    also have "... \<in> sets real_err_M"
      using sets_real_err_M_Some_image[of "{of_int (lo + int (u s))}"]
      by (simp add: borel_closed finite_imp_closed)
    finally show ?thesis using sets_eq by simp
  qed
  have prob_s: "emeasure (hat_table \<Sigma> s) {lift_outcome srcs u s} = ennreal (1 / 2 ^ src_bits (the (srcs s)))"
    if hs: "s \<in> ?S" for s
  proof -
    from hs hsrcs obtain lo hi k r where sm: "srcs s = Some (lo, hi, k, r)"
      and lohi: "hi - lo = 2 ^ k"
      and tab: "\<Sigma> s = Some (embed_real_law (uniform_int_range_law lo hi))" by auto
    have hu_s: "u s < 2 ^ k" using hu hs sm by (auto simp: src_dom_def PiE_def Pi_def)
    have bounds: "lo \<le> lo + int (u s) \<and> lo + int (u s) < hi"
    proof -
      have u_i: "int (u s) < (2 :: int) ^ k"
        using hu_s of_nat_less_iff[where 'a=int, of "u s" "2 ^ k"]
        by (simp add: of_nat_power)
      show ?thesis using u_i lohi by linarith
    qed
    have "emeasure (hat_table \<Sigma> s) {lift_outcome srcs u s} =
          emeasure (embed_real_law (uniform_int_range_law lo hi)) {Some (of_int (lo + int (u s)))}"
      using sm tab by (simp add: hat_table_def lift_outcome_def)
    also have "... = ennreal (1 / 2 ^ k)"
      using emeasure_embed_uniform_singleton[OF lohi, of "lo + int (u s)"] bounds by simp
    finally show ?thesis using sm by (simp add: src_bits_def)
  qed
  have ps_hat: "\<And>i. prob_space (hat_table \<Sigma> i)"
    using is_err_law_hat_table[OF wft] by (simp add: is_err_law_def)
  have "emeasure (P_table \<Sigma>) {\<omega>. \<forall>s \<in> ?S. \<omega> s = lift_outcome srcs u s} =
        (\<Prod>s \<in> ?S. emeasure (hat_table \<Sigma> s) {lift_outcome srcs u s})"
    unfolding P_table_def cyl_eq
    by (rule emeasure_PiM_emb[OF ps_hat subset_UNIV finS meas_s])
  also have "... = (\<Prod>s \<in> ?S. ennreal (1 / 2 ^ src_bits (the (srcs s))))"
    using prob_s by (intro prod.cong[OF refl]) simp
  also have "... = ennreal (\<Prod>s \<in> ?S. (1 / 2 ^ src_bits (the (srcs s)) :: real))"
    by (simp add: prod_ennreal)
  also have "... = ennreal (1 / real (card (src_dom srcs ?S)))"
    using card_src_dom[OF finS subset_refl] by (simp add: prod_dividef)
  finally show ?thesis .
qed

lemma emeasure_P_table_uniform_event:
  assumes wft: "wf_table \<Sigma>"
    and hdom: "dom srcs = dom \<Sigma>"
    and hsrcs: "\<forall>s lo hi k r. srcs s = Some (lo, hi, k, r) \<longrightarrow>
                  lo < hi \<and> hi - lo = 2 ^ k \<and>
                  \<Sigma> s = Some (embed_real_law (uniform_int_range_law lo hi))"
    and f_ro: "\<forall>\<omega> \<omega>'. (\<forall>s \<in> dom srcs. \<omega> s = \<omega>' s) \<longrightarrow> f \<omega> = f \<omega>'"
    and f_tot: "\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. f \<omega> = Some z)"
    and f_meas: "(\<lambda>\<omega>. map_option of_int (f \<omega>)) \<in> measurable (P_table \<Sigma>) real_err_M"
  shows "AE \<omega> in P_table \<Sigma>. valid_outcome srcs \<omega>"
    and "\<And>z. emeasure (P_table \<Sigma>) {\<omega>. f \<omega> = Some z} =
              ennreal (real (card {u \<in> src_dom srcs (dom srcs). f (lift_outcome srcs u) = Some z}) /
                       real (card (src_dom srcs (dom srcs))))"
proof -
  let ?S = "dom srcs"
  let ?U = "src_dom srcs ?S"
  have finS: "finite ?S" using wft hdom by (simp add: wf_table_def)
  have finU: "finite ?U" using finS by simp
  have posU: "card ?U > 0" using card_src_dom_pos[OF finS subset_refl] .
  let ?cyl = "\<lambda>u. {\<omega>. \<forall>s \<in> ?S. \<omega> s = lift_outcome srcs u s}"
  have cyl_meas: "\<And>u. ?cyl u \<in> sets (P_table \<Sigma>)"
  proof -
    fix u
    have space_eq: "\<And>i. space (hat_table \<Sigma> i) = UNIV"
      using is_err_law_hat_table[OF wft] by (simp add: is_err_law_def sets_eq_imp_space_eq)
    have sets_eq: "\<And>i. sets (hat_table \<Sigma> i) = sets real_err_M"
      using is_err_law_hat_table[OF wft] by (simp add: is_err_law_def)
    have cyl_eq: "?cyl u = prod_emb UNIV (hat_table \<Sigma>) ?S (\<Pi>\<^sub>E s \<in> ?S. {lift_outcome srcs u s})"
      using space_eq by (auto simp: prod_emb_def PiE_def Pi_def restrict_def extensional_def)
    have ms: "{lift_outcome srcs u s} \<in> sets (hat_table \<Sigma> s)" if hs: "s \<in> ?S" for s
    proof -
      from hs hsrcs obtain lo hi k r where sm: "srcs s = Some (lo, hi, k, r)" by auto
      have "{lift_outcome srcs u s} = {Some (of_int (lo + int (u s)))}"
        using sm by (simp add: lift_outcome_def)
      also have "... \<in> sets real_err_M"
        using sets_real_err_M_Some_image[of "{of_int (lo + int (u s))}"]
        by (simp add: borel_closed finite_imp_closed)
      finally show ?thesis using sets_eq by simp
    qed
    show "?cyl u \<in> sets (P_table \<Sigma>)"
      unfolding P_table_def cyl_eq
      by (rule measurable_prod_emb[where J="?S" and L=UNIV]) (simp_all add: sets_PiM_I_finite finS ms)
  qed
  have cyl_pw: "pairwise (\<lambda>u1 u2. disjnt (?cyl u1) (?cyl u2)) ?U"
  proof (intro pairwiseI)
    fix u1 u2 assume h1: "u1 \<in> ?U" and h2: "u2 \<in> ?U" and ne: "u1 \<noteq> u2"
    show "disjnt (?cyl u1) (?cyl u2)"
      unfolding disjnt_def
    proof (rule equals0I)
      fix \<omega> assume h: "\<omega> \<in> ?cyl u1 \<inter> ?cyl u2"
      have "u1 = u2"
      proof (intro ext)
        fix s
        show "u1 s = u2 s"
        proof (cases "s \<in> ?S")
          case False
          with h1 h2 show ?thesis by (simp add: src_dom_def PiE_def extensional_def)
        next
          case True
          with h obtain lo hi k r where sm: "srcs s = Some (lo, hi, k, r)" by auto
          from h have h_u1: "\<forall>s \<in> ?S. \<omega> s = lift_outcome srcs u1 s"
            and h_u2: "\<forall>s \<in> ?S. \<omega> s = lift_outcome srcs u2 s" by blast+
          have eq: "lift_outcome srcs u1 s = lift_outcome srcs u2 s"
            using bspec[OF h_u1 True] bspec[OF h_u2 True] by simp
          show ?thesis using sm eq by (simp add: lift_outcome_def of_int_eq_iff)
        qed
      qed
      with ne show False by simp
    qed
  qed
  have union_eq: "(\<Union>u \<in> ?U. ?cyl u) = {\<omega>. valid_outcome srcs \<omega>}"
  proof (intro set_eqI iffI)
    fix \<omega> assume "\<omega> \<in> (\<Union>u \<in> ?U. ?cyl u)"
    then obtain u where hu: "u \<in> ?U" and hc: "\<omega> \<in> ?cyl u" by blast
    show "\<omega> \<in> {\<omega>. valid_outcome srcs \<omega>}"
    proof (rule CollectI, unfold valid_outcome_def, intro allI impI)
      fix s lo hi k r assume sm: "srcs s = Some (lo, hi, k, r)"
      have hs: "s \<in> ?S" using sm by auto
      have u_lt: "u s < 2 ^ k" using hu hs sm by (auto simp: src_dom_def PiE_def Pi_def)
      have ws: "\<omega> s = Some (of_int (lo + int (u s)))"
        using hc hs sm by (simp add: lift_outcome_def)
      show "\<exists>v < 2 ^ k. \<omega> s = Some (of_int (lo + int v))"
        using u_lt ws by (intro exI[where x="u s"]) simp
    qed
  next
    fix \<omega> assume hv: "\<omega> \<in> {\<omega>. valid_outcome srcs \<omega>}"
    then have hv': "valid_outcome srcs \<omega>" by simp
    let ?u = "unlift_outcome srcs ?S \<omega>"
    have hu: "?u \<in> ?U" by (rule unlift_outcome_in_src_dom[OF hv' subset_refl])
    have hc: "\<omega> \<in> ?cyl ?u"
    proof (rule CollectI, rule ballI)
      fix s assume hs: "s \<in> ?S"
      then obtain lo hi k r where sm: "srcs s = Some (lo, hi, k, r)" by auto
      show "\<omega> s = lift_outcome srcs ?u s"
        by (rule sym[OF lift_unlift_outcome_agree[OF hv' hs sm]])
    qed
    show "\<omega> \<in> (\<Union>u \<in> ?U. ?cyl u)" using hu hc by blast
  qed
  have valid_meas: "{\<omega>. valid_outcome srcs \<omega>} \<in> sets (P_table \<Sigma>)"
    by (subst union_eq[symmetric], rule sets.finite_UN[OF finU]) (use cyl_meas in auto)
  have valid_one: "emeasure (P_table \<Sigma>) {\<omega>. valid_outcome srcs \<omega>} = 1"
  proof -
    have dj_cyl: "disjoint_family_on ?cyl ?U"
      using cyl_pw by (auto simp: disjoint_family_on_def pairwise_def disjnt_def)
    have "emeasure (P_table \<Sigma>) {\<omega>. valid_outcome srcs \<omega>} = (\<Sum>u \<in> ?U. emeasure (P_table \<Sigma>) (?cyl u))"
      by (subst union_eq[symmetric], rule sum_emeasure[symmetric, OF _ dj_cyl finU]) (use cyl_meas in auto)
    also have "... = (\<Sum>u \<in> ?U. ennreal (1 / real (card ?U)))"
      by (intro sum.cong[OF refl] emeasure_P_table_uniform_cyl[OF wft hdom hsrcs]) simp
    also have "... = 1"
      using posU by (simp add: sum_ennreal ennreal_of_nat_eq_real_of_nat flip: ennreal_mult)
    finally show ?thesis .
  qed
  have null_compl: "emeasure (P_table \<Sigma>) (UNIV - {\<omega>. valid_outcome srcs \<omega>}) = 0"
  proof -
    have ps: "prob_space (P_table \<Sigma>)" by (rule prob_space_P_table[OF wft])
    have "emeasure (P_table \<Sigma>) (UNIV - {\<omega>. valid_outcome srcs \<omega>}) =
          emeasure (P_table \<Sigma>) (space (P_table \<Sigma>) - {\<omega>. valid_outcome srcs \<omega>})"
      using space_P_table[OF wft] by simp
    also have "... = 1 - emeasure (P_table \<Sigma>) {\<omega>. valid_outcome srcs \<omega>}"
      by (simp add: emeasure_compl[OF valid_meas] prob_space.emeasure_space_1[OF ps] valid_one)
    also have "... = 0" using valid_one by simp
    finally show ?thesis .
  qed
  show ae_v: "AE \<omega> in P_table \<Sigma>. valid_outcome srcs \<omega>"
  proof -
    have eq_compl: "{\<omega>. \<not> valid_outcome srcs \<omega>} = UNIV - {\<omega>. valid_outcome srcs \<omega>}" by auto
    have m_compl: "{\<omega>. \<not> valid_outcome srcs \<omega>} \<in> sets (P_table \<Sigma>)"
      using sets.compl_sets[OF valid_meas] space_P_table[OF wft] eq_compl by simp
    have null_set: "{\<omega>. \<not> valid_outcome srcs \<omega>} \<in> null_sets (P_table \<Sigma>)"
      using m_compl null_compl eq_compl by (simp add: null_sets_def)
    show ?thesis using iffD1[OF AE_iff_null_sets[OF m_compl] null_set] by simp
  qed
  fix z :: int
  have f_m: "{\<omega>. f \<omega> = Some z} \<in> sets (P_table \<Sigma>)"
  proof -
    have fm': "f \<in> measurable (P_table \<Sigma>) (count_space UNIV)"
    proof -
      have "(\<lambda>\<omega>. to_int_opt (map_option of_int (f \<omega>))) \<in> measurable (P_table \<Sigma>) (count_space UNIV)"
        by (rule measurable_comp[OF f_meas measurable_to_int_opt, unfolded comp_def])
      moreover have "(\<lambda>\<omega>. to_int_opt (map_option of_int (f \<omega>))) = f"
      proof (intro ext)
        fix x show "to_int_opt (map_option of_int (f x)) = f x"
          by (cases "f x"; simp)
      qed
      ultimately show ?thesis by simp
    qed
    show ?thesis using measurable_sets[OF fm', of "{Some z}"] space_P_table[OF wft]
      by (auto simp: vimage_def)
  qed
  have inter_eq: "{\<omega>. f \<omega> = Some z} \<inter> {\<omega>. valid_outcome srcs \<omega>} =
                  (\<Union>u \<in> {u \<in> ?U. f (lift_outcome srcs u) = Some z}. ?cyl u)"
  proof (intro set_eqI iffI)
    fix \<omega> assume h: "\<omega> \<in> {\<omega>. f \<omega> = Some z} \<inter> {\<omega>. valid_outcome srcs \<omega>}"
    have mem_un: "\<omega> \<in> (\<Union>u \<in> ?U. ?cyl u)" using union_eq h by auto
    then obtain u where hu: "u \<in> ?U" and hc: "\<omega> \<in> ?cyl u" by auto
    have feq: "f (lift_outcome srcs u) = f \<omega>"
      by (rule f_ro[rule_format]) (use hc in auto)
    then show "\<omega> \<in> (\<Union>u \<in> {u \<in> ?U. f (lift_outcome srcs u) = Some z}. ?cyl u)"
      using hu hc h by auto
  next
    fix \<omega> assume "\<omega> \<in> (\<Union>u \<in> {u \<in> ?U. f (lift_outcome srcs u) = Some z}. ?cyl u)"
    then obtain u where hu: "u \<in> ?U" and fz: "f (lift_outcome srcs u) = Some z" and hc: "\<omega> \<in> ?cyl u" by blast
    have feq: "f \<omega> = f (lift_outcome srcs u)"
      by (rule f_ro[rule_format]) (use hc in auto)
    have hv: "valid_outcome srcs \<omega>" using union_eq hu hc by auto
    show "\<omega> \<in> {\<omega>. f \<omega> = Some z} \<inter> {\<omega>. valid_outcome srcs \<omega>}"
      using feq fz hv by simp
  qed
  have ev_sub: "emeasure (P_table \<Sigma>) {\<omega>. f \<omega> = Some z} =
                emeasure (P_table \<Sigma>) ({\<omega>. f \<omega> = Some z} \<inter> {\<omega>. valid_outcome srcs \<omega>})"
  proof -
    have "AE \<omega> in P_table \<Sigma>. (\<omega> \<in> {\<omega>. f \<omega> = Some z}) \<longleftrightarrow> (\<omega> \<in> {\<omega>. f \<omega> = Some z} \<inter> {\<omega>. valid_outcome srcs \<omega>})"
      using ae_v by (rule AE_mp) auto
    then show ?thesis
      by (rule emeasure_eq_AE) (simp_all add: f_m sets.Int[OF f_m valid_meas])
  qed
  let ?Uz = "{u \<in> ?U. f (lift_outcome srcs u) = Some z}"
  have finUz: "finite ?Uz" using finU by simp
  have pwUz: "pairwise (\<lambda>u1 u2. disjnt (?cyl u1) (?cyl u2)) ?Uz"
    using cyl_pw by (auto simp: pairwise_def)
  have dj_Uz: "disjoint_family_on ?cyl ?Uz"
    using pwUz by (auto simp: disjoint_family_on_def pairwise_def disjnt_def)
  show "emeasure (P_table \<Sigma>) {\<omega>. f \<omega> = Some z} =
        ennreal (real (card ?Uz) / real (card ?U))"
  proof -
    have "emeasure (P_table \<Sigma>) {\<omega>. f \<omega> = Some z} = (\<Sum>u \<in> ?Uz. emeasure (P_table \<Sigma>) (?cyl u))"
      by (subst ev_sub, subst inter_eq, rule sum_emeasure[symmetric, OF _ dj_Uz finUz]) (use cyl_meas in auto)
    also have "... = (\<Sum>u \<in> ?Uz. ennreal (1 / real (card ?U)))"
      by (intro sum.cong[OF refl] emeasure_P_table_uniform_cyl[OF wft hdom hsrcs]) simp
    also have "... = ennreal (real (card ?Uz) / real (card ?U))"
      by (simp add: sum_ennreal ennreal_of_nat_eq_real_of_nat flip: ennreal_mult)
    finally show ?thesis .
  qed
qed

lemma card_src_dom_subset_ratio:
  assumes "finite S" and "L \<subseteq> S" and "S \<subseteq> dom srcs"
    and P_ro: "\<forall>u1 u2. (\<forall>s \<in> L. u1 s = u2 s) \<longrightarrow> P u1 = P u2"
  shows "real (card {u \<in> src_dom srcs S. P u}) / real (card (src_dom srcs S)) =
         real (card {u \<in> src_dom srcs L. P u}) / real (card (src_dom srcs L))"
proof -
  let ?R = "S - L"
  have finL: "finite L" and finR: "finite ?R" using assms(1,2) by (auto intro: finite_subset)
  have L_sub: "L \<subseteq> dom srcs" and R_sub: "?R \<subseteq> dom srcs" using assms(2,3) by auto
  let ?fwd = "\<lambda>(uL, uR) s. if s \<in> L then uL s else uR s"
  let ?bwd = "\<lambda>u. (restrict u L, restrict u ?R)"
  have bij: "bij_betw ?fwd (src_dom srcs L \<times> src_dom srcs ?R) (src_dom srcs S)"
  proof (rule bij_betwI[of _ _ _ ?bwd])
    show "?fwd \<in> src_dom srcs L \<times> src_dom srcs ?R \<rightarrow> src_dom srcs S"
      using assms(2) by (auto simp: src_dom_def extensional_def)
    show "?bwd \<in> src_dom srcs S \<rightarrow> src_dom srcs L \<times> src_dom srcs ?R"
      using assms(2) by (auto simp: src_dom_def extensional_def restrict_def)
    fix p assume hp: "p \<in> src_dom srcs L \<times> src_dom srcs ?R"
    obtain a b where p: "p = (a, b)" by (cases p) auto
    have ha: "restrict (\<lambda>s. if s \<in> L then a s else b s) L = a"
      using hp p by (intro ext) (auto simp: src_dom_def extensional_def restrict_def)
    have hb: "restrict (\<lambda>s. if s \<in> L then a s else b s) ?R = b"
      using hp p by (intro ext) (auto simp: src_dom_def extensional_def restrict_def)
    show "?bwd (?fwd p) = p" using p ha hb by simp
  next
    fix u assume hu: "u \<in> src_dom srcs S"
    show "?fwd (?bwd u) = u"
      using hu assms(2) by (intro ext) (auto simp: src_dom_def extensional_def restrict_def)
  qed
  have bij_P: "bij_betw ?fwd ({uL \<in> src_dom srcs L. P uL} \<times> src_dom srcs ?R) {u \<in> src_dom srcs S. P u}"
  proof (rule bij_betwI[of _ _ _ ?bwd])
    show "?fwd \<in> ({uL \<in> src_dom srcs L. P uL} \<times> src_dom srcs ?R) \<rightarrow> {u \<in> src_dom srcs S. P u}"
    proof
      fix p assume hp: "p \<in> {uL \<in> src_dom srcs L. P uL} \<times> src_dom srcs ?R"
      obtain a b where p: "p = (a, b)" by (cases p) auto
      have inS: "?fwd p \<in> src_dom srcs S"
        using hp p assms(2) by (auto simp: src_dom_def extensional_def)
      have Peq: "P (?fwd p) = P a"
        using p by (intro P_ro[rule_format]) auto
      show "?fwd p \<in> {u \<in> src_dom srcs S. P u}" using inS Peq hp p by simp
    qed
    show "?bwd \<in> {u \<in> src_dom srcs S. P u} \<rightarrow> ({uL \<in> src_dom srcs L. P uL} \<times> src_dom srcs ?R)"
    proof
      fix u assume hu: "u \<in> {u \<in> src_dom srcs S. P u}"
      have ha: "restrict u L \<in> src_dom srcs L" using hu assms(2) by (auto simp: src_dom_def extensional_def restrict_def)
      have hb: "restrict u ?R \<in> src_dom srcs ?R" using hu assms(2) by (auto simp: src_dom_def extensional_def restrict_def)
      have Pa: "P (restrict u L) = P u" by (rule P_ro[rule_format]) (simp add: restrict_def)
      show "?bwd u \<in> {uL \<in> src_dom srcs L. P uL} \<times> src_dom srcs ?R" using ha hb Pa hu by simp
    qed
    fix p assume hp: "p \<in> {uL \<in> src_dom srcs L. P uL} \<times> src_dom srcs ?R"
    obtain a b where p: "p = (a, b)" by (cases p) auto
    have ha: "restrict (\<lambda>s. if s \<in> L then a s else b s) L = a"
      using hp p by (intro ext) (auto simp: src_dom_def extensional_def restrict_def)
    have hb: "restrict (\<lambda>s. if s \<in> L then a s else b s) ?R = b"
      using hp p by (intro ext) (auto simp: src_dom_def extensional_def restrict_def)
    show "?bwd (?fwd p) = p" using p ha hb by simp
  next
    fix u assume hu: "u \<in> {u \<in> src_dom srcs S. P u}"
    show "?fwd (?bwd u) = u"
      using hu assms(2) by (intro ext) (auto simp: src_dom_def extensional_def restrict_def)
  qed
  have c_all: "card (src_dom srcs S) = card (src_dom srcs L) * card (src_dom srcs ?R)"
    using bij_betw_same_card[OF bij, symmetric] by (simp add: card_cartesian_product)
  have c_P: "card {u \<in> src_dom srcs S. P u} = card {u \<in> src_dom srcs L. P u} * card (src_dom srcs ?R)"
    using bij_betw_same_card[OF bij_P, symmetric] by (simp add: card_cartesian_product)
  have posR: "card (src_dom srcs ?R) > 0" by (rule card_src_dom_pos[OF finR R_sub])
  show ?thesis using c_all c_P posR by simp
qed

section \<open>Output Distribution Equivalence and Soundness\<close>

lemma sim_inv_circ_out_law:
  assumes inv: "sim_inv rst cst srcs"
    and hr: "rs_regs rst ret_reg = Some er"
    and hce: "cl_regs cst ret_reg = Some ce"
  shows "circ_out_law (CircProg (cl_total cst) (cl_gates cst) (cre_qubits ce)) =
         out_law (rs_table rst) (reg_entry_scalar er)"
proof -
  let ?cp = "CircProg (cl_total cst) (cl_gates cst) (cre_qubits ce)"
  let ?L = "live_srcs rst srcs"
  let ?S = "dom srcs"
  let ?UL = "src_dom srcs ?L"
  let ?US = "src_dom srcs ?S"
  let ?ek = "encode_ket rst cst srcs"
  from inv obtain wfr: "wf_reg_state rst" and wfc: "wf_circ_lower_state cst"
    and h_p: "rs_pool rst = cl_pool cst" and h_f: "rs_free rst = cl_free cst"
    and h_rl: "rs_released rst = cl_released cst"
    and h_dr: "dom (rs_regs rst) = dom (cl_regs cst)"
    and h_cv: "\<forall>q < rs_pool rst. q \<in> rs_free rst \<or> (\<exists>r er. rs_regs rst r = Some er \<and> q \<in> set (re_qubits er))"
    and hdom_s: "?S = dom (rs_table rst)"
    and hsrcs: "\<forall>s lo hi k r. srcs s = Some (lo, hi, k, r) \<longrightarrow>
        lo < hi \<and> hi - lo = 2 ^ k \<and>
        rs_table rst s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
        r \<in> dom (rs_regs rst) \<union> rs_released rst \<and>
        (\<forall>er'. rs_regs rst r = Some er' \<longrightarrow> re_prepared er' \<and> r \<in> re_origins er') \<and>
        (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', r) \<longrightarrow> s' = s)"
    and h_ep: "\<forall>r er. rs_regs rst r = Some er \<longrightarrow> (\<forall>(inp, ep) \<in> set (re_writers er). inp \<in> dom (rs_regs rst) \<union> rs_released rst \<and> (\<forall>ei. rs_regs rst inp = Some ei \<longrightarrow> ep \<le> re_epoch ei))"
    and hreg_all: "\<forall>r er' ce'. rs_regs rst r = Some er' \<longrightarrow> cl_regs cst r = Some ce' \<longrightarrow>
        cre_qubits ce' = re_qubits er' \<and> cre_width ce' = re_width er' \<and>
        cre_epoch ce' = re_epoch er' \<and> cre_writers ce' = re_writers er' \<and>
        cre_prepared ce' = re_prepared er' \<and> cre_origins ce' = re_origins er' \<and>
        (re_prepared er' \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, r))) \<and>
        (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val er' \<omega> = Some z \<and> in_sbits (re_width er') z)) \<and>
        (\<not> re_is_rv er' \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val er' \<omega>1 = re_val er' \<omega>2)) \<and>
        (\<forall>u1 u2. (\<forall>s \<in> ?L. src_owner (the (srcs s)) \<in> re_origins er' \<longrightarrow> u1 s = u2 s) \<longrightarrow>
           re_val er' (lift_outcome srcs u1) = re_val er' (lift_outcome srcs u2)) \<and>
        reg_writer_ok rst cst srcs r er' ce'"
    and henc: "\<forall>u \<in> ?UL. encodes_ket rst cst srcs u (?ek u)"
    and hinj: "inj_on ?ek ?UL"
    and state_eq: "apply_gates (cl_gates cst) (ket (\<lambda>_. False)) =
       (\<lambda>b. (1 / complex_of_real (sqrt (real (card ?UL)))) *
            (\<Sum>u \<in> ?UL. ket (?ek u) b))"
    by (rule sim_inv_E)
  from hreg_all hr hce have q_eq: "cre_qubits ce = re_qubits er"
    and f_tot: "\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val er \<omega> = Some z)"
    and f_const: "\<not> re_is_rv er \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val er \<omega>1 = re_val er \<omega>2)"
    and f_dep: "\<forall>u1 u2. (\<forall>s \<in> ?L. src_owner (the (srcs s)) \<in> re_origins er \<longrightarrow> u1 s = u2 s) \<longrightarrow>
                  re_val er (lift_outcome srcs u1) = re_val er (lift_outcome srcs u2)"
    by blast+
  from wfr have wft: "wf_table (rs_table rst)"
    and f_ro0: "reads_only_int_rv (dom (rs_table rst)) (re_val er)"
    and f_meas: "(\<lambda>\<omega>. map_option of_int (re_val er \<omega>)) \<in> measurable (P_table (rs_table rst)) real_err_M"
    using hr unfolding wf_reg_state_def by blast+
  have finS: "finite ?S" using wft hdom_s by (simp add: wf_table_def)
  have L_sub: "?L \<subseteq> ?S" by (auto simp: live_srcs_def)
  have finL: "finite ?L" by (rule finite_subset[OF L_sub finS])
  have finUL: "finite ?UL" using finL by simp
  have posUL: "card ?UL > 0" using card_src_dom_pos[OF finL L_sub] .
  have f_ro: "\<forall>\<omega> \<omega>'. (\<forall>s \<in> ?S. \<omega> s = \<omega>' s) \<longrightarrow> re_val er \<omega> = re_val er \<omega>'"
  proof (intro allI impI)
    fix \<omega> \<omega>' :: outcome assume ag: "\<forall>s \<in> ?S. \<omega> s = \<omega>' s"
    have "restrict \<omega> (dom (rs_table rst)) = restrict \<omega>' (dom (rs_table rst))"
      using ag hdom_s by (intro ext) (auto simp: restrict_def)
    then show "re_val er \<omega> = re_val er \<omega>'"
      using f_ro0 unfolding reads_only_int_rv_def by blast
  qed
  have hsrcs': "\<forall>s lo hi k r. srcs s = Some (lo, hi, k, r) \<longrightarrow>
                  lo < hi \<and> hi - lo = 2 ^ k \<and>
                  rs_table rst s = Some (embed_real_law (uniform_int_range_law lo hi))"
    using hsrcs by blast
  have wf_cp: "wf_circ_prog ?cp"
  proof -
    from wfc hce have htot: "cl_pool cst < cl_total cst"
      and hgs: "\<forall>g \<in> set (cl_gates cst). wf_circ_gate (cl_total cst) g"
      and hq: "distinct (cre_qubits ce)" "set (cre_qubits ce) \<subseteq> {..<cl_pool cst}"
      unfolding wf_circ_lower_state_def by blast+
    have hq_tot: "set (cre_qubits ce) \<subseteq> {..<cl_total cst}"
      using hq(2) htot by auto
    show ?thesis
      unfolding wf_circ_prog_def using hgs hq(1) hq_tot by auto
  qed
  have prob_ev: "\<And>z. emeasure (P_table (rs_table rst)) {\<omega>. re_val er \<omega> = Some z} = circ_prob ?cp z"
  proof -
    fix z :: int
    have ev1: "emeasure (P_table (rs_table rst)) {\<omega>. re_val er \<omega> = Some z} =
               ennreal (real (card {u \<in> ?US. re_val er (lift_outcome srcs u) = Some z}) / real (card ?US))"
      by (rule emeasure_P_table_uniform_event(2)[OF wft hdom_s hsrcs' f_ro f_tot f_meas])
    have ratio_eq: "real (card {u \<in> ?US. re_val er (lift_outcome srcs u) = Some z}) / real (card ?US) =
                    real (card {u \<in> ?UL. re_val er (lift_outcome srcs u) = Some z}) / real (card ?UL)"
    proof (rule card_src_dom_subset_ratio[OF finS L_sub subset_refl])
      show "\<forall>u1 u2. (\<forall>s \<in> ?L. u1 s = u2 s) \<longrightarrow>
              (re_val er (lift_outcome srcs u1) = Some z) = (re_val er (lift_outcome srcs u2) = Some z)"
      proof (intro allI impI)
        fix u1 u2 :: "nat \<Rightarrow> nat" assume ag: "\<forall>s \<in> ?L. u1 s = u2 s"
        have "re_val er (lift_outcome srcs u1) = re_val er (lift_outcome srcs u2)"
          using ag f_dep by auto
        then show "(re_val er (lift_outcome srcs u1) = Some z) = (re_val er (lift_outcome srcs u2) = Some z)"
          by simp
      qed
    qed
    have circ_eq: "circ_prob ?cp z =
                   ennreal (real (card {u \<in> ?UL. re_val er (lift_outcome srcs u) = Some z}) / real (card ?UL))"
    proof -
      let ?B = "{b \<in> basis_set (cl_total cst). read_bits_int b (cre_qubits ce) = z}"
      let ?ULz = "{u \<in> ?UL. re_val er (lift_outcome srcs u) = Some z}"
      have ek_basis: "\<And>u. u \<in> ?UL \<Longrightarrow> ?ek u \<in> basis_set (cl_total cst)"
        using henc by (auto simp: basis_set_def encodes_ket_def)
      have ek_val: "\<And>u. u \<in> ?UL \<Longrightarrow> read_bits_int (?ek u) (cre_qubits ce) = z \<longleftrightarrow> re_val er (lift_outcome srcs u) = Some z"
        using henc hr q_eq by (auto simp: encodes_ket_def)
      have amp_sq: "\<And>b. (cmod (apply_gates (cl_gates cst) (ket (\<lambda>_. False)) b))\<^sup>2 =
                         (if b \<in> ?ek ` ?UL then 1 / real (card ?UL) else 0)"
      proof -
        fix b
        have sum_ket: "(\<Sum>u \<in> ?UL. ket (?ek u) b) = (if b \<in> ?ek ` ?UL then 1 else 0)"
        proof (cases "b \<in> ?ek ` ?UL")
          case True
          then obtain u0 where hu0: "u0 \<in> ?UL" and hb: "b = ?ek u0" by auto
          have "(\<Sum>u \<in> ?UL. ket (?ek u) b) = (\<Sum>u \<in> {u0}. ket (?ek u) b)"
            by (rule sum.mono_neutral_right[OF finUL]) (use hu0 hinj hb in \<open>auto simp: ket_def inj_on_def\<close>)
          also have "... = 1" using hb by (simp add: ket_def)
          finally show ?thesis using True by simp
        next
          case False
          have "(\<Sum>u \<in> ?UL. ket (?ek u) b) = 0"
            by (rule sum.neutral) (use False in \<open>auto simp: ket_def\<close>)
          then show ?thesis using False by simp
        qed
        show "(cmod (apply_gates (cl_gates cst) (ket (\<lambda>_. False)) b))\<^sup>2 =
              (if b \<in> ?ek ` ?UL then 1 / real (card ?UL) else 0)"
          using state_eq sum_ket posUL
          by (auto simp: norm_divide real_sqrt_pow2 power_divide)
      qed
      have sub_eq: "?B \<inter> ?ek ` ?UL = ?ek ` ?ULz"
        using ek_basis ek_val by auto
      have finB: "finite ?B" using finite_basis_set by simp
      have finULz: "finite ?ULz" using finUL by simp
      have "(\<Sum>b \<in> ?B. (cmod (apply_gates (cl_gates cst) (ket (\<lambda>_. False)) b))\<^sup>2) =
            (\<Sum>b \<in> ?B. if b \<in> ?ek ` ?UL then 1 / real (card ?UL) else 0)"
        by (rule sum.cong[OF refl]) (simp add: amp_sq)
      also have "... = (\<Sum>b \<in> ?ek ` ?ULz. 1 / real (card ?UL))"
        using sub_eq by (simp add: sum.inter_restrict[OF finB, symmetric] Int_commute)
      also have "... = real (card (?ek ` ?ULz)) / real (card ?UL)"
        by (simp add: divide_simps)
      also have "... = real (card ?ULz) / real (card ?UL)"
        using card_image[OF inj_on_subset[OF hinj, of ?ULz]] by auto
      finally show ?thesis by (simp add: circ_prob_def Let_def)
    qed
    show "emeasure (P_table (rs_table rst)) {\<omega>. re_val er \<omega> = Some z} = circ_prob ?cp z"
      using ev1 ratio_eq circ_eq by simp
  qed
  have ae_tot: "AE \<omega> in P_table (rs_table rst). \<exists>z. re_val er \<omega> = Some z"
  proof -
    have ae_v: "AE \<omega> in P_table (rs_table rst). valid_outcome srcs \<omega>"
      by (rule emeasure_P_table_uniform_event(1)[OF wft hdom_s hsrcs' f_ro f_tot f_meas])
    show ?thesis using ae_v by (rule AE_mp) (use f_tot in auto)
  qed
  have circ_distr: "circ_out_law ?cp = distr (P_table (rs_table rst)) real_err_M (\<lambda>\<omega>. map_option of_int (re_val er \<omega>))"
    by (rule circ_out_law_eq_distr_int[OF wf_cp wft ae_tot f_meas prob_ev])
  show ?thesis
  proof (cases "re_is_rv er")
    case True
    then show ?thesis using circ_distr by (simp add: reg_entry_scalar_def)
  next
    case False
    let ?c = "map_option (real_of_int) (re_val er (\<lambda>_. None))"
    have const_eq: "(\<lambda>\<omega>. map_option real_of_int (re_val er \<omega>)) = (\<lambda>_. ?c)"
      by (intro ext, rule arg_cong[where f="map_option real_of_int"]) (use f_const False in simp)
    have ps: "prob_space (P_table (rs_table rst))" by (rule prob_space_P_table[OF wft])
    have "circ_out_law ?cp = distr (P_table (rs_table rst)) real_err_M (\<lambda>_. ?c)"
      using circ_distr const_eq by simp
    also have "... = return real_err_M ?c"
      by (rule prob_space.distr_const[OF ps]) simp
    also have "... = delta_err ?c" by (simp add: delta_err_def)
    finally show ?thesis using False by (simp add: reg_entry_scalar_def)
  qed
qed

lemma lower_reg_op_preserves_sim_inv:
  assumes inv: "sim_inv rst cst srcs"
    and hd: "denote_reg_op L ret_reg rst op = Some rst'"
    and hl: "lower_reg_op ret_reg cst op = Inr cst'"
    and hL: "wf_uniform_pow2_law_env L"
  shows "\<exists>srcs'. sim_inv rst' cst' srcs' \<and>
                 (case op of VRRelease r \<Rightarrow>
                    \<exists>er ce. rs_regs rst r = Some er \<and> cl_regs cst r = Some ce \<and>
                            (\<forall>u \<in> src_dom srcs' (live_srcs rst' srcs').
                               \<forall>q \<in> set (cre_qubits ce). \<not> encode_ket rst' cst' srcs' u q)
                  | _ \<Rightarrow> True)"
proof -
  from inv obtain wfr: "wf_reg_state rst" and wfc: "wf_circ_lower_state cst"
    and hpool: "rs_pool rst = cl_pool cst" and hfree: "rs_free rst = cl_free cst"
    and hrel: "rs_released rst = cl_released cst"
    and hdom_r: "dom (rs_regs rst) = dom (cl_regs cst)"
    and hcov: "\<forall>q < rs_pool rst. q \<in> rs_free rst \<or> (\<exists>r er. rs_regs rst r = Some er \<and> q \<in> set (re_qubits er))"
    and hdom_s: "dom srcs = dom (rs_table rst)"
    and hsrcs: "\<forall>s lo hi k r. srcs s = Some (lo, hi, k, r) \<longrightarrow>
        lo < hi \<and> hi - lo = 2 ^ k \<and>
        rs_table rst s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
        r \<in> dom (rs_regs rst) \<union> rs_released rst \<and>
        (\<forall>er. rs_regs rst r = Some er \<longrightarrow> re_prepared er \<and> r \<in> re_origins er) \<and>
        (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', r) \<longrightarrow> s' = s)"
    and hepoch: "\<forall>r er. rs_regs rst r = Some er \<longrightarrow>
        (\<forall>(inp, ep) \<in> set (re_writers er).
           inp \<in> dom (rs_regs rst) \<union> rs_released rst \<and>
           (\<forall>ei. rs_regs rst inp = Some ei \<longrightarrow> ep \<le> re_epoch ei))"
    and hreg_all: "\<forall>r er ce. rs_regs rst r = Some er \<longrightarrow> cl_regs cst r = Some ce \<longrightarrow>
        cre_qubits ce = re_qubits er \<and> cre_width ce = re_width er \<and>
        cre_epoch ce = re_epoch er \<and> cre_writers ce = re_writers er \<and>
        cre_prepared ce = re_prepared er \<and> cre_origins ce = re_origins er \<and>
        (re_prepared er \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, r))) \<and>
        (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val er \<omega> = Some z \<and> in_sbits (re_width er) z)) \<and>
        (\<not> re_is_rv er \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val er \<omega>1 = re_val er \<omega>2)) \<and>
        (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins er \<longrightarrow> u1 s = u2 s) \<longrightarrow>
           re_val er (lift_outcome srcs u1) = re_val er (lift_outcome srcs u2)) \<and>
        reg_writer_ok rst cst srcs r er ce"
    and henc_all: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs). encodes_ket rst cst srcs u (encode_ket rst cst srcs u)"
    and hinj: "inj_on (encode_ket rst cst srcs) (src_dom srcs (live_srcs rst srcs))"
    and state_eq: "apply_gates (cl_gates cst) (ket (\<lambda>_. False)) =
       (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst srcs)))))) *
            (\<Sum>u \<in> src_dom srcs (live_srcs rst srcs). ket (encode_ket rst cst srcs u) b))"
    by (rule sim_inv_E)
  from hL have wfl_env: "wf_int_range_law_env L"
    and unif_env: "\<forall>lo hi :: int. \<forall>k :: nat. hi - lo = 2 ^ k \<longrightarrow>
                     L (range_law_key lo hi) = uniform_int_range_law lo hi"
    unfolding wf_uniform_pow2_law_env_def by blast+
  have wfr': "wf_reg_state rst'"
    by (rule denote_reg_op_preserves_wf[OF wfr hd])
  have wfc': "wf_circ_lower_state cst'"
    by (rule lower_reg_op_preserves_wf[OF wfc hl])
  from wfc have hcarry: "cl_carry cst = cl_pool cst"
    and htmp: "cl_tmp cst = [cl_pool cst + 1 ..< cl_total cst]"
    and htot: "cl_pool cst < cl_total cst"
    and hcl_regs: "\<forall>r ce. cl_regs cst r = Some ce \<longrightarrow>
        cre_width ce \<ge> 1 \<and> length (cre_qubits ce) = cre_width ce \<and>
        distinct (cre_qubits ce) \<and> set (cre_qubits ce) \<subseteq> {..<cl_pool cst} \<and>
        set (cre_qubits ce) \<inter> cl_free cst = {} \<and>
        (\<forall>r'. r \<noteq> r' \<longrightarrow> (\<forall>ce'. cl_regs cst r' = Some ce' \<longrightarrow>
           set (cre_qubits ce) \<inter> set (cre_qubits ce') = {})) \<and>
        (\<forall>g \<in> set (cre_gates ce). wf_circ_gate (cl_total cst) g)"
    unfolding wf_circ_lower_state_def by blast+
  have tmp_take:
    "length (take w (cl_tmp cst)) = w \<and> set (take w (cl_tmp cst)) \<subseteq> set (cl_tmp cst) \<and>
     distinct (take w (cl_tmp cst)) \<and> (\<forall>q \<in> set (take w (cl_tmp cst)). cl_pool cst < q \<and> q < cl_total cst)"
    if hw: "w \<le> length (cl_tmp cst)" for w
  proof -
    have dt: "distinct (cl_tmp cst)" using htmp by simp
    show ?thesis using hw htmp dt by (auto dest!: in_set_takeD simp: distinct_take)
  qed
  have scratch_dj: "distinct (cl_carry cst # qs @ take w (cl_tmp cst))"
    if dq: "distinct qs" and qp: "set qs \<subseteq> {..<cl_pool cst}" and hw: "w \<le> length (cl_tmp cst)" for qs w
  proof -
    have tp: "distinct (take w (cl_tmp cst))" "\<forall>q \<in> set (take w (cl_tmp cst)). cl_pool cst < q"
      using tmp_take[OF hw] by auto
    have "cl_pool cst \<notin> set qs" and "cl_pool cst \<notin> set (take w (cl_tmp cst))"
      using qp tp(2) by auto
    moreover have "set qs \<inter> set (take w (cl_tmp cst)) = {}"
    proof (rule equals0I)
      fix x assume hx: "x \<in> set qs \<inter> set (take w (cl_tmp cst))"
      have "x < cl_pool cst" and "cl_pool cst < x" using hx qp tp(2) by auto
      then show False by simp
    qed
    ultimately show ?thesis using hcarry dq tp(1) by auto
  qed
  have reg_dj_tmp: "set (cre_qubits ce) \<inter> set (take w (cl_tmp cst)) = {} \<and> cl_carry cst \<notin> set (cre_qubits ce)"
    if hc: "cl_regs cst r = Some ce" and hw: "w \<le> length (cl_tmp cst)" for r ce w
  proof -
    have cp: "set (cre_qubits ce) \<subseteq> {..<cl_pool cst}" using hcl_regs hc by blast
    have tp: "\<forall>q \<in> set (take w (cl_tmp cst)). cl_pool cst < q" using tmp_take[OF hw] by auto
    have dj: "set (cre_qubits ce) \<inter> set (take w (cl_tmp cst)) = {}"
    proof (rule equals0I)
      fix x assume hx: "x \<in> set (cre_qubits ce) \<inter> set (take w (cl_tmp cst))"
      have "x < cl_pool cst" and "cl_pool cst < x" using hx cp tp by auto
      then show False by simp
    qed
    have cn: "cl_carry cst \<notin> set (cre_qubits ce)" using cp hcarry by auto
    show ?thesis using dj cn by simp
  qed
  show ?thesis
  proof (cases op)
    case (VRPrepConst r qs v w)
    with hd have fr: "reg_fresh rst r" and qok: "reg_qubits_ok rst qs w" and
      rst'_eq: "rst' = RegState (rs_pool rst) (rs_free rst - set qs)
                        ((rs_regs rst)(r \<mapsto> RegEntry qs w (\<lambda>_. Some (smod_bits w v)) False 0 [] False {}))
                        (rs_released rst) (rs_table rst)"
      by (auto simp: denote_reg_op_def split: if_splits)
    with hl VRPrepConst have fr_c: "cl_fresh cst r" and qok_c: "cl_qubits_ok cst qs w" and
      cst'_eq: "cst' = CircLowerState (cl_pool cst) (cl_carry cst) (cl_tmp cst) (cl_total cst)
                        (cl_free cst - set qs)
                        ((cl_regs cst)(r \<mapsto> CircRegEntry qs w 0 [] False {} (load_const_gates qs v)))
                        (cl_released cst)
                        (cl_gates cst @ load_const_gates qs v)"
      by (auto simp: lower_reg_op_def Let_def split: if_splits)
    have dq: "distinct qs" and lq: "length qs = w" and w1: "w \<ge> 1"
      and qsub_f: "set qs \<subseteq> cl_free cst" and qsub_p: "set qs \<subseteq> {..<cl_pool cst}"
      using qok_c by (simp_all add: cl_qubits_ok_def)
    have L_eq: "live_srcs rst' srcs = live_srcs rst srcs"
    proof -
      have no_src: "\<And>s lo hi k. srcs s = Some (lo, hi, k, r) \<Longrightarrow> False"
        using hsrcs fr by (force simp: reg_fresh_def domIff)
      show ?thesis
        unfolding live_srcs_def
        using rst'_eq no_src by (intro set_eqI iffI) (auto simp: domIff split: if_splits dest: no_src)
    qed
    have hcov': "\<forall>q < rs_pool rst'. q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
    proof (intro allI impI)
      fix q assume hq: "q < rs_pool rst'"
      have qlt: "q < rs_pool rst" using hq rst'_eq by simp
      show "q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
      proof (cases "q \<in> set qs")
        case True
        then show ?thesis using rst'_eq by auto
      next
        case False
        from hcov[rule_format, OF qlt] show ?thesis
        proof
          assume "q \<in> rs_free rst"
          then show ?thesis using False rst'_eq by simp
        next
          assume "\<exists>r' er'. rs_regs rst r' = Some er' \<and> q \<in> set (re_qubits er')"
          then obtain r' er' where hr': "rs_regs rst r' = Some er'" and qr': "q \<in> set (re_qubits er')" by blast
          have ne: "r' \<noteq> r" using hr' fr by (auto simp: reg_fresh_def)
          then show ?thesis using hr' qr' rst'_eq by auto
        qed
      qed
    qed
    let ?b_new = "\<lambda>u. set_bits_int (encode_ket rst cst srcs u) qs v"
    have enc'_u: "encodes_ket rst' cst' srcs u (?b_new u)"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" for u
    proof -
      have hb: "encodes_ket rst cst srcs u (encode_ket rst cst srcs u)" using henc_all hu by simp
      have q_ge: "\<forall>q \<ge> cl_total cst. q \<notin> set qs" using qsub_p htot by auto
      have q_fr: "\<forall>q \<in> cl_free cst - set qs. q \<notin> set qs" by auto
      have q_ca: "cl_carry cst \<notin> set qs" using qsub_p hcarry by auto
      have q_tp: "\<forall>q \<in> set (cl_tmp cst). q \<notin> set qs" using qsub_p htmp by auto
      have other_ok:
        "\<exists>z. re_val er' (lift_outcome srcs u) = Some z \<and> read_bits_int (?b_new u) (re_qubits er') = z"
        if ne: "r' \<noteq> r" and hr': "rs_regs rst r' = Some er'" for r' er'
      proof -
        from hdom_r hr' obtain ce' where hc': "cl_regs cst r' = Some ce'" by auto
        have q_eq: "cre_qubits ce' = re_qubits er'" using hreg_all hr' hc' by blast
        have ce_dj: "set (cre_qubits ce') \<inter> cl_free cst = {}" using hcl_regs hc' by blast
        have disj: "set qs \<inter> set (re_qubits er') = {}"
        proof (rule equals0I)
          fix q assume "q \<in> set qs \<inter> set (re_qubits er')"
          then have "q \<in> cl_free cst" and "q \<in> set (cre_qubits ce')"
            using qsub_f q_eq by auto
          then show False using ce_dj by auto
        qed
        from hb hr' obtain z where hz: "re_val er' (lift_outcome srcs u) = Some z"
          and hrb: "read_bits_int (encode_ket rst cst srcs u) (re_qubits er') = z"
          unfolding encodes_ket_def by blast
        have "read_bits_int (?b_new u) (re_qubits er') = z"
          by (rule trans[OF read_bits_int_cong hrb], rule ballI, rule set_bits_int_outside)
             (use disj in auto)
        then show ?thesis using hz by blast
      qed
      have r_ok: "read_bits_int (?b_new u) qs = smod_bits w v"
        using dq lq by simp
      show ?thesis
        using hb q_ge q_fr q_ca q_tp other_ok r_ok rst'_eq cst'_eq
        by (auto simp: encodes_ket_def)
    qed
    have ek'_eq: "encode_ket rst' cst' srcs u = ?b_new u"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" for u
      by (subst encode_ket_def)
         (rule the_equality[where P="encodes_ket rst' cst' srcs u", OF enc'_u[OF hu]],
          rule encodes_ket_unique[OF wfc' _ _ _ _ hcov' _ enc'_u[OF hu]],
          use hpool hfree hdom_r hreg_all rst'_eq cst'_eq in auto)
    have step_ket:
      "apply_gates (load_const_gates qs v) (ket (encode_ket rst cst srcs u)) = ket (encode_ket rst' cst' srcs u)"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" for u
    proof -
      have qf: "\<forall>q \<in> set qs. \<not> encode_ket rst cst srcs u q"
        using henc_all hu qsub_f by (auto simp: encodes_ket_def)
      show ?thesis
        using apply_gates_load_const_gates[OF dq qf, of v] ek'_eq[OF hu] by simp
    qed
    have state'_eq: "apply_gates (cl_gates cst') (ket (\<lambda>_. False)) =
      (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
           (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). ket (encode_ket rst' cst' srcs u) b))"
      using cst'_eq state_eq L_eq
      apply (simp add: apply_gates_scale apply_gates_sum divide_inverse mult.commute)
      apply (intro ext)
      apply (simp add: step_ket)
      done
    have hinj': "inj_on (encode_ket rst' cst' srcs) (src_dom srcs (live_srcs rst' srcs))"
    proof (rule inj_onI)
      fix u1 u2 assume h1: "u1 \<in> src_dom srcs (live_srcs rst' srcs)"
        and h2: "u2 \<in> src_dom srcs (live_srcs rst' srcs)"
        and eq: "encode_ket rst' cst' srcs u1 = encode_ket rst' cst' srcs u2"
      have qf1: "\<forall>q \<in> set qs. \<not> encode_ket rst cst srcs u1 q"
        and qf2: "\<forall>q \<in> set qs. \<not> encode_ket rst cst srcs u2 q"
        using henc_all L_eq h1 h2 qsub_f by (auto simp: encodes_ket_def)
      have "encode_ket rst cst srcs u1 = encode_ket rst cst srcs u2"
      proof (intro ext)
        fix q
        show "encode_ket rst cst srcs u1 q = encode_ket rst cst srcs u2 q"
        proof (cases "q \<in> set qs")
          case True then show ?thesis using qf1 qf2 by simp
        next
          case False
          with fun_cong[OF eq, of q] ek'_eq L_eq h1 h2 show ?thesis by simp
        qed
      qed
      then show "u1 = u2" using hinj L_eq h1 h2 by (auto simp: inj_on_def)
    qed
    have w_new: "reg_writer_ok rst' cst' srcs r
      (RegEntry qs w (\<lambda>_. Some (smod_bits w v)) False 0 [] False {})
      (CircRegEntry qs w 0 [] False {} (load_const_gates qs v))"
    proof -
      have rw_ne: "r \<notin> fst ` set []" by simp
      have fr_l: "gates_rev_frame_on (load_const_gates qs v)
                    (writer_rd_set cst' (CircRegEntry qs w 0 [] False {} (load_const_gates qs v)))
                    (set qs \<union> set (cl_tmp cst'))"
        by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_load_const[OF dq]]) auto
      have fwd_l: "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
        apply_gates (load_const_gates qs v) (ket (set_bits_nat (encode_ket rst' cst' srcs u) qs 0)) =
        ket (encode_ket rst' cst' srcs u)"
      proof
        fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
        have zf: "\<forall>q \<in> set qs. \<not> set_bits_nat (encode_ket rst' cst' srcs u) qs 0 q"
          by (auto simp: in_set_conv_nth set_bits_nat_nth[OF dq] nat_bit_def)
        show "apply_gates (load_const_gates qs v) (ket (set_bits_nat (encode_ket rst' cst' srcs u) qs 0)) =
              ket (encode_ket rst' cst' srcs u)"
          using apply_gates_load_const_gates[OF dq zf, of v] ek'_eq L_eq hu
          by (simp add: set_bits_int_def set_bits_nat_overwrite[OF dq])
      qed
      show ?thesis using rw_ne fr_l fwd_l by (simp add: reg_writer_ok_def)
    qed
    have w_old: "reg_writer_ok rst' cst' srcs d ed cd"
      if ne: "d \<noteq> r" and hd': "rs_regs rst d = Some ed" and hc': "cl_regs cst d = Some cd" for d ed cd
    proof -
      from hreg_all hd' hc' have wok: "reg_writer_ok rst cst srcs d ed cd" by blast
      have cd_dj_f: "set (cre_qubits cd) \<inter> cl_free cst = {}" using hcl_regs hc' by blast
      have qs_dj_cd: "set qs \<inter> set (cre_qubits cd) = {}" using qsub_f cd_dj_f by blast
      from qsub_p htmp have qs_dj_tp: "set qs \<inter> set (cl_tmp cst) = {}" by auto
      have no_r: "(r, ep) \<notin> set (cre_writers cd)" for ep
      proof (rule notI)
        have w_eq: "cre_writers cd = re_writers ed" using hreg_all hd' hc' by blast
        assume hmem: "(r, ep) \<in> set (cre_writers cd)"
        then have hmem': "(r, ep) \<in> set (re_writers ed)" using w_eq by simp
        from hepoch hd' hmem' have "r \<in> dom (rs_regs rst) \<union> rs_released rst" by blast
        then show False using fr by (auto simp: reg_fresh_def domIff)
      qed
      have wi_eq: "cl_writers_intact (cl_regs cst') (cre_writers cd) = cl_writers_intact (cl_regs cst) (cre_writers cd)"
        using cst'_eq fr_c no_r
        by (auto simp: cl_writers_intact_def cl_fresh_def split: if_splits)
      have wr_n_qs: "q \<notin> set qs" if hq: "q \<in> writer_rd_set cst cd" for q
      proof -
        from hq have "q = cl_carry cst \<or> (\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei))"
          by (auto simp: writer_rd_set_def split: option.splits)
        then show ?thesis
        proof
          assume "q = cl_carry cst"
          then show ?thesis using qsub_p hcarry by auto
        next
          assume "\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei)"
          then obtain a b ei where hei: "cl_regs cst a = Some ei" and qei: "q \<in> set (cre_qubits ei)" by blast
          have "set (cre_qubits ei) \<inter> cl_free cst = {}" using hcl_regs hei by blast
          then show ?thesis using qsub_f qei by blast
        qed
      qed
      have rd_eq: "writer_rd_set cst' cd = writer_rd_set cst cd"
      proof -
        have h_eq: "\<And>inp ep. (inp, ep) \<in> set (cre_writers cd) \<Longrightarrow> cl_regs cst' inp = cl_regs cst inp"
          using cst'_eq no_r by (auto split: if_splits)
        have c_eq: "cl_carry cst' = cl_carry cst" using cst'_eq by simp
        show ?thesis
          unfolding writer_rd_set_def c_eq
          by (rule arg_cong[where f="(\<union>) {cl_carry cst}"], rule SUP_cong[OF refl])
             (use h_eq in \<open>auto split: prod.splits\<close>)
      qed
      have agree_ek: "encode_ket rst' cst' srcs u q = encode_ket rst cst srcs u q"
        if hu: "u \<in> src_dom srcs (live_srcs rst srcs)"
        and hq: "q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst))" for u q
      proof -
        have "q \<notin> set qs" using hq wr_n_qs qs_dj_cd qs_dj_tp by auto
        then show ?thesis using ek'_eq[OF hu] by simp
      qed
      show ?thesis
      proof (cases "cre_prepared cd")
        case False
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          from wok wi' wi_eq False have fr_cd: "gates_rev_frame_on (cre_gates cd) (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))"
            and fwd_cd: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)) =
              ket (encode_ket rst cst srcs u)"
            by (simp_all add: reg_writer_ok_def)
          have fwd': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0 q =
                        set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0 q"
              using agree_ek[OF hu0] by (auto intro!: set_bits_nat_cong_at)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u q
                            else set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0 q) =
                       encode_ket rst' cst' srcs u"
            proof (intro ext)
              fix q
              show "(if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u q
                     else set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0 q) =
                    encode_ket rst' cst' srcs u q"
                using agree_ek[OF hu0, of q] by auto
            qed
            show "apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)) =
                  ket (encode_ket rst' cst' srcs u)"
              using apply_gates_rev_frame_ket[OF fr_cd fwd_cd[rule_format, OF hu0] ag] res by simp
          qed
          show ?thesis using rw_ne False fr_cd fwd' rd_eq cst'_eq by (simp add: reg_writer_ok_def)
        qed
      next
        case True
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          with wok wi_eq True obtain s_d lo_d hi_d k_d tail_gs where
            hsd: "srcs s_d = Some (lo_d, hi_d, k_d, d)" and kd: "k_d \<le> cre_width cd" and
            gsd: "cre_gates cd = hadamard_low_gates (cre_qubits cd) k_d @ tail_gs" and
            fr_t: "gates_rev_frame_on tail_gs (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))" and
            fwd_t: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates tail_gs
                (ket (set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)
                                   (take k_d (cre_qubits cd)) (u s_d))) =
              ket (encode_ket rst cst srcs u)"
            by (auto simp: reg_writer_ok_def)
          have fwd_t': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates tail_gs
              (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)
                                 (take k_d (cre_qubits cd)) (u s_d))) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q =
                        set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q"
              using agree_ek[OF hu0] by (auto intro!: set_bits_nat_cong_at dest!: in_set_takeD)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u q
                            else set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q) =
                       encode_ket rst' cst' srcs u"
              by (intro ext) (use agree_ek[OF hu0] in \<open>auto simp: set_bits_nat_outside dest!: in_set_takeD\<close>)
            show "apply_gates tail_gs
                    (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)
                                       (take k_d (cre_qubits cd)) (u s_d))) =
                  ket (encode_ket rst' cst' srcs u)"
              using apply_gates_rev_frame_ket[OF fr_t fwd_t[rule_format, OF hu0] ag] res by simp
          qed
          show ?thesis
            using rw_ne True hsd kd gsd fr_t fwd_t' rd_eq cst'_eq
            by (simp add: reg_writer_ok_def) (blast intro: exI)
        qed
      qed
    qed
    have hepoch': "\<forall>ra er. rs_regs rst' ra = Some er \<longrightarrow>
      (\<forall>(inp, ep) \<in> set (re_writers er).
         inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
         (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei))"
    proof (intro allI impI ballI, clarify)
      fix ra er inp ep assume hra: "rs_regs rst' ra = Some er" and hmem: "(inp, ep) \<in> set (re_writers er)"
      from hra hmem have ne_ra: "ra \<noteq> r" and old_ra: "rs_regs rst ra = Some er"
        using rst'_eq by (auto split: if_splits)
      from hepoch old_ra hmem have dom_old: "inp \<in> dom (rs_regs rst) \<union> rs_released rst"
        and le_old: "\<forall>ei. rs_regs rst inp = Some ei \<longrightarrow> ep \<le> re_epoch ei" by blast+
      have ne_inp: "inp \<noteq> r" using dom_old fr by (auto simp: reg_fresh_def domIff)
      show "inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
            (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei)"
        using dom_old le_old ne_inp rst'_eq by (auto simp: domIff split: if_splits)
    qed
    have no_src: "srcs s = Some (lo, hi, k, r) \<Longrightarrow> False" for s lo hi k
      using hsrcs fr by (force simp: reg_fresh_def domIff)
    have "sim_inv rst' cst' srcs"
      unfolding sim_inv_def
      using wfr' wfc' hpool hfree hrel hdom_r hcov' hdom_s hsrcs hepoch' hreg_all
            enc'_u ek'_eq hinj' state'_eq w_new w_old fr fr_c L_eq rst'_eq cst'_eq w1 no_src
      by (auto simp: reg_fresh_def cl_fresh_def smod_bits_in_sbits domIff)
    then show ?thesis using VRPrepConst by (intro exI[where x=srcs]) simp
  next
    case (VRPrepDist r qs lo hi w)
    with hd have fr: "reg_fresh rst r" and qok: "reg_qubits_ok rst qs w" and lt: "lo < hi"
      and s_eq_def: "rst' = RegState (rs_pool rst) (rs_free rst - set qs)
                        ((rs_regs rst)(r \<mapsto> RegEntry qs w
                           (\<lambda>\<omega>. map_option (smod_bits w) (to_int_opt (\<omega> (fresh_inst (rs_table rst)))))
                           True 0 [] True {r}))
                        (rs_released rst)
                        ((rs_table rst)(fresh_inst (rs_table rst) \<mapsto> embed_real_law (L (range_law_key lo hi))))"
      by (auto simp: denote_reg_op_def Let_def split: if_splits)
    from hl VRPrepDist obtain k where fr_c: "cl_fresh cst r" and qok_c: "cl_qubits_ok cst qs w"
      and lo_in: "in_sbits w lo" and hi_in: "in_sbits w (hi - 1)"
      and p2: "pow2_log (hi - lo) = Some k" and kw: "k \<le> w" and wle: "w \<le> length (cl_tmp cst)"
      and cst'_eq: "cst' = CircLowerState (cl_pool cst) (cl_carry cst) (cl_tmp cst) (cl_total cst)
                        (cl_free cst - set qs)
                        ((cl_regs cst)(r \<mapsto> CircRegEntry qs w 0 [] True {r}
                           (prep_dist_gates qs lo k (take w (cl_tmp cst)) (cl_carry cst))))
                        (cl_released cst)
                        (cl_gates cst @ prep_dist_gates qs lo k (take w (cl_tmp cst)) (cl_carry cst))"
      by (auto simp: lower_reg_op_def Let_def split: if_splits option.splits)
    let ?s_new = "fresh_inst (rs_table rst)"
    let ?srcs' = "srcs(?s_new \<mapsto> (lo, hi, k, r))"
    let ?tmp = "take w (cl_tmp cst)"
    let ?gs = "prep_dist_gates qs lo k ?tmp (cl_carry cst)"
    have lohi: "hi - lo = 2 ^ k" using p2 by (simp add: pow2_log_iff)
    have L_val: "L (range_law_key lo hi) = uniform_int_range_law lo hi"
      using unif_env lohi by simp
    have s_fresh: "?s_new \<notin> dom srcs"
    proof -
      have fin_t: "finite (dom (rs_table rst))" using wfr by (simp add: wf_reg_state_def wf_table_def)
      show ?thesis using hdom_s fresh_inst_notin_dom[OF fin_t] by simp
    qed
    have dq: "distinct qs" and lq: "length qs = w" and w1: "w \<ge> 1"
      and qsub_f: "set qs \<subseteq> cl_free cst" and qsub_p: "set qs \<subseteq> {..<cl_pool cst}"
      using qok_c by (simp_all add: cl_qubits_ok_def)
    have q_ne: "qs \<noteq> []" using w1 lq by auto
    have dt_sc: "distinct (cl_carry cst # qs @ ?tmp)" using scratch_dj[OF dq qsub_p wle] .
    have lt_tmp: "length ?tmp = length qs" using tmp_take[OF wle] lq by simp
    have klq: "k \<le> length qs" using kw lq by simp
    have L_eq: "live_srcs rst' ?srcs' = insert ?s_new (live_srcs rst srcs)"
    proof -
      have no_src: "srcs s = Some (lo', hi', k', r) \<Longrightarrow> False" for s lo' hi' k'
        using hsrcs fr by (force simp: reg_fresh_def domIff)
      show ?thesis
        unfolding live_srcs_def
        using s_eq_def s_fresh fr no_src
        by (intro set_eqI iffI) (auto simp: domIff split: if_splits dest: no_src)
    qed
    have fin_L: "finite (live_srcs rst srcs)"
    proof -
      have sub: "live_srcs rst srcs \<subseteq> dom srcs" by (auto simp: live_srcs_def)
      have fin: "finite (dom (rs_table rst))" using wfr by (simp add: wf_reg_state_def wf_table_def)
      show ?thesis by (rule finite_subset[OF sub]) (simp add: hdom_s fin)
    qed
    have s_new_notin_L: "?s_new \<notin> live_srcs rst srcs"
      using s_fresh by (auto simp: live_srcs_def)
    have hcov': "\<forall>q < rs_pool rst'. q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
    proof (intro allI impI)
      fix q assume hq: "q < rs_pool rst'"
      have qlt: "q < rs_pool rst" using hq s_eq_def by simp
      show "q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
      proof (cases "q \<in> set qs")
        case True
        then show ?thesis using s_eq_def by auto
      next
        case False
        from hcov[rule_format, OF qlt] show ?thesis
        proof
          assume "q \<in> rs_free rst"
          then show ?thesis using False s_eq_def by simp
        next
          assume "\<exists>r' er'. rs_regs rst r' = Some er' \<and> q \<in> set (re_qubits er')"
          then obtain r' er' where hr': "rs_regs rst r' = Some er'" and qr': "q \<in> set (re_qubits er')" by blast
          have ne: "r' \<noteq> r" using hr' fr by (auto simp: reg_fresh_def)
          then show ?thesis using hr' qr' s_eq_def by auto
        qed
      qed
    qed
    have eq_rest: "src_dom ?srcs' (live_srcs rst' ?srcs' - {?s_new}) = src_dom srcs (live_srcs rst srcs)"
    proof -
      have set_eq: "live_srcs rst' ?srcs' - {?s_new} = live_srcs rst srcs"
        using L_eq s_new_notin_L by auto
      show ?thesis
        unfolding set_eq src_dom_def PiE_def Pi_def extensional_def
        using s_new_notin_L by (intro set_eqI iffI; auto split: if_splits)
    qed
    have bij_dom: "bij_betw (\<lambda>(u, v). u(?s_new := v))
                     (src_dom srcs (live_srcs rst srcs) \<times> {..<2 ^ k})
                     (src_dom ?srcs' (live_srcs rst' ?srcs'))"
    proof -
      have fin_L': "finite (live_srcs rst' ?srcs')" using fin_L L_eq by simp
      have in_L': "?s_new \<in> live_srcs rst' ?srcs'" using L_eq by simp
      have h_s': "?srcs' ?s_new = Some (lo, hi, k, r)" by simp
      note b0 = src_dom_split[of "live_srcs rst' ?srcs'" ?s_new ?srcs' lo hi k r, OF fin_L' in_L' h_s']
      show ?thesis using b0 eq_rest by simp
    qed
    have s_dom_eq: "src_dom ?srcs' (live_srcs rst' ?srcs') =
                    (\<lambda>(u, v). u(?s_new := v)) ` (src_dom srcs (live_srcs rst srcs) \<times> {..<2 ^ k})"
      using bij_dom by (simp add: bij_betw_def)
    have enc'_uv:
      "encodes_ket rst' cst' ?srcs' (u(?s_new := v))
         (set_bits_int (encode_ket rst cst srcs u) qs (lo + int v))"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" and hv: "v < 2 ^ k" for u and v :: nat
    proof -
      let ?b_uv = "set_bits_int (encode_ket rst cst srcs u) qs (lo + int v)"
      have hb: "encodes_ket rst cst srcs u (encode_ket rst cst srcs u)" using henc_all hu by simp
      have in_lo_hi: "in_sbits w (lo + int v)"
      proof -
        have v_i: "int v < (2 :: int) ^ k"
          using hv of_nat_less_iff[where 'a=int, of v "2 ^ k"] by (simp add: of_nat_power)
        show ?thesis using lo_in hi_in v_i lohi unfolding in_sbits_def by (simp, linarith)
      qed
      have r_ok: "read_bits_int ?b_uv qs = smod_bits w (lo + int v)"
        using dq lq by simp
      have v_ok: "map_option (smod_bits w) (to_int_opt (lift_outcome ?srcs' (u(?s_new := v)) ?s_new)) =
                  Some (smod_bits w (lo + int v))"
        by (simp add: lift_outcome_def flip: of_int_add)
      have other_ok:
        "\<exists>z. re_val er' (lift_outcome ?srcs' (u(?s_new := v))) = Some z \<and> read_bits_int ?b_uv (re_qubits er') = z"
        if ne: "r' \<noteq> r" and hr': "rs_regs rst r' = Some er'" for r' er'
      proof -
        from hdom_r hr' obtain ce' where hc': "cl_regs cst r' = Some ce'" by auto
        have q_eq: "cre_qubits ce' = re_qubits er'" using hreg_all hr' hc' by blast
        have ce_dj: "set (cre_qubits ce') \<inter> cl_free cst = {}" using hcl_regs hc' by blast
        have disj: "set qs \<inter> set (re_qubits er') = {}"
        proof (rule equals0I)
          fix q assume "q \<in> set qs \<inter> set (re_qubits er')"
          then have "q \<in> cl_free cst" and "q \<in> set (cre_qubits ce')"
            using qsub_f q_eq by auto
          then show False using ce_dj by auto
        qed
        from wfr hr' have ro_r': "reads_only_int_rv (dom (rs_table rst)) (re_val er')"
          unfolding wf_reg_state_def by blast
        have agree_s: "\<forall>s \<in> dom (rs_table rst). lift_outcome ?srcs' (u(?s_new := v)) s = lift_outcome srcs u s"
        proof (intro ballI)
          fix s assume hs: "s \<in> dom (rs_table rst)"
          with hdom_s s_fresh have ne_s: "s \<noteq> ?s_new" by auto
          then show "lift_outcome ?srcs' (u(?s_new := v)) s = lift_outcome srcs u s"
            using ne_s by (cases "srcs s") (auto simp: lift_outcome_def)
        qed
        have veq: "re_val er' (lift_outcome ?srcs' (u(?s_new := v))) = re_val er' (lift_outcome srcs u)"
        proof -
          have "restrict (lift_outcome ?srcs' (u(?s_new := v))) (dom (rs_table rst)) =
                restrict (lift_outcome srcs u) (dom (rs_table rst))"
            using agree_s by (intro ext) (auto simp: restrict_def)
          then show ?thesis using ro_r' unfolding reads_only_int_rv_def by blast
        qed
        from hb hr' obtain z where hz: "re_val er' (lift_outcome srcs u) = Some z"
          and hrb: "read_bits_int (encode_ket rst cst srcs u) (re_qubits er') = z"
          unfolding encodes_ket_def by blast
        have rb_eq: "read_bits_int ?b_uv (re_qubits er') = z"
          by (rule trans[OF read_bits_int_cong hrb], rule ballI, rule set_bits_int_outside)
             (use disj in auto)
        show ?thesis by (rule exI[where x=z]) (simp add: veq hz rb_eq)
      qed
      have q_ge: "\<forall>q \<ge> cl_total cst. q \<notin> set qs" using qsub_p htot by auto
      have q_ca: "cl_carry cst \<notin> set qs" using qsub_p hcarry by auto
      have q_tp: "\<forall>q \<in> set (cl_tmp cst). q \<notin> set qs" using qsub_p htmp by auto
      show ?thesis
        using hb q_ge q_ca q_tp htot hcarry htmp other_ok r_ok v_ok s_eq_def cst'_eq
        by (auto simp: encodes_ket_def set_bits_int_outside)
    qed
    have ek'_uv:
      "encode_ket rst' cst' ?srcs' (u(?s_new := v)) =
       set_bits_int (encode_ket rst cst srcs u) qs (lo + int v)"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" and hv: "v < 2 ^ k" for u and v :: nat
      by (subst encode_ket_def)
         (rule the_equality[where P="encodes_ket rst' cst' ?srcs' (u(?s_new := v))", OF enc'_uv[OF hu hv]],
          rule encodes_ket_unique[OF wfc' _ _ _ _ hcov' _ enc'_uv[OF hu hv]],
          use hpool hfree hdom_r hreg_all s_eq_def cst'_eq in auto)
    have step_ket:
      "apply_gates ?gs (ket (encode_ket rst cst srcs u)) =
       (\<lambda>b. (1 / complex_of_real (sqrt (2 ^ k))) *
            (\<Sum>v < 2 ^ k. ket (encode_ket rst' cst' ?srcs' (u(?s_new := v))) b))"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" for u
    proof -
      have hb: "encodes_ket rst cst srcs u (encode_ket rst cst srcs u)" using henc_all hu by simp
      have uc: "\<not> encode_ket rst cst srcs u (cl_carry cst)"
        and uq: "\<forall>q \<in> set qs. \<not> encode_ket rst cst srcs u q"
        and ut: "\<forall>q \<in> set ?tmp. \<not> encode_ket rst cst srcs u q"
        using hb qsub_f by (auto simp: encodes_ket_def dest!: in_set_takeD)
      have lo_in': "in_sbits (length qs) lo" and hi_in': "in_sbits (length qs) (hi - 1)"
        using lo_in hi_in lq by simp_all
      show ?thesis
        using apply_gates_prep_dist_gates[OF dq q_ne klq lt lohi lo_in' hi_in' lt_tmp dt_sc uc uq ut]
              ek'_uv[OF hu]
        by (intro ext arg_cong[where f="\<lambda>x. _ * x"] sum.cong[OF refl]) simp
    qed
    have card_eq: "real (card (src_dom ?srcs' (live_srcs rst' ?srcs'))) =
                   real (card (src_dom srcs (live_srcs rst srcs))) * 2 ^ k"
      using bij_betw_same_card[OF bij_dom, symmetric] by (simp add: card_cartesian_product)
    have state'_eq: "apply_gates (cl_gates cst') (ket (\<lambda>_. False)) =
      (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom ?srcs' (live_srcs rst' ?srcs')))))) *
           (\<Sum>u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs'). ket (encode_ket rst' cst' ?srcs' u') b))"
    proof (intro ext)
      fix b
      have sum_eq: "(\<Sum>u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs'). ket (encode_ket rst' cst' ?srcs' u') b) =
                    (\<Sum>u \<in> src_dom srcs (live_srcs rst srcs). \<Sum>v < 2 ^ k. ket (encode_ket rst' cst' ?srcs' (u(?s_new := v))) b)"
      proof -
        have "(\<Sum>u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs'). ket (encode_ket rst' cst' ?srcs' u') b) =
              (\<Sum>p \<in> src_dom srcs (live_srcs rst srcs) \<times> {..<2 ^ k}. ket (encode_ket rst' cst' ?srcs' (case p of (u, v) \<Rightarrow> u(?s_new := v))) b)"
          by (rule sum.reindex_bij_betw[OF bij_dom, symmetric])
        also have "... = (\<Sum>u \<in> src_dom srcs (live_srcs rst srcs). \<Sum>v < 2 ^ k. ket (encode_ket rst' cst' ?srcs' (u(?s_new := v))) b)"
          by (subst sum.cartesian_product, rule sum.cong[OF refl]) (auto split: prod.splits)
        finally show ?thesis .
      qed
      have sc_eq:
        "1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst srcs))))) *
         (1 / complex_of_real (sqrt (2 ^ k))) =
         1 / complex_of_real (sqrt (real (card (src_dom ?srcs' (live_srcs rst' ?srcs')))))"
        using card_eq by (simp add: real_sqrt_mult flip: of_real_mult)
      have "apply_gates (cl_gates cst') (ket (\<lambda>_. False)) b =
            (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst srcs)))))) *
            (\<Sum>u \<in> src_dom srcs (live_srcs rst srcs).
               (1 / complex_of_real (sqrt (2 ^ k))) *
               (\<Sum>v < 2 ^ k. ket (encode_ket rst' cst' ?srcs' (u(?s_new := v))) b))"
        using cst'_eq state_eq
        apply (simp add: apply_gates_scale apply_gates_sum divide_inverse mult.commute)
        apply (intro disjI2 sum.cong[OF refl])
        apply (simp add: step_ket divide_inverse mult.commute)
        done
      also have "... =
            (1 / complex_of_real (sqrt (real (card (src_dom ?srcs' (live_srcs rst' ?srcs')))))) *
            (\<Sum>u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs'). ket (encode_ket rst' cst' ?srcs' u') b)"
        by (simp only: sum_distrib_left[symmetric] mult.assoc[symmetric] sc_eq sum_eq)
      finally show "apply_gates (cl_gates cst') (ket (\<lambda>_. False)) b =
            (1 / complex_of_real (sqrt (real (card (src_dom ?srcs' (live_srcs rst' ?srcs')))))) *
            (\<Sum>u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs'). ket (encode_ket rst' cst' ?srcs' u') b)" .
    qed
    have henc': "\<forall>u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs'). encodes_ket rst' cst' ?srcs' u' (encode_ket rst' cst' ?srcs' u')"
      using s_dom_eq enc'_uv ek'_uv by auto
    have hinj': "inj_on (encode_ket rst' cst' ?srcs') (src_dom ?srcs' (live_srcs rst' ?srcs'))"
    proof (rule inj_onI)
      fix u1' u2' assume h1: "u1' \<in> src_dom ?srcs' (live_srcs rst' ?srcs')"
        and h2: "u2' \<in> src_dom ?srcs' (live_srcs rst' ?srcs')"
        and eq: "encode_ket rst' cst' ?srcs' u1' = encode_ket rst' cst' ?srcs' u2'"
      from h1 s_dom_eq obtain u1 v1 where u1: "u1 \<in> src_dom srcs (live_srcs rst srcs)" and v1: "v1 < 2 ^ k"
        and e1: "u1' = u1(?s_new := v1)" by auto
      from h2 s_dom_eq obtain u2 v2 where u2: "u2 \<in> src_dom srcs (live_srcs rst srcs)" and v2: "v2 < 2 ^ k"
        and e2: "u2' = u2(?s_new := v2)" by auto
      have qf1: "\<forall>q \<in> set qs. \<not> encode_ket rst cst srcs u1 q"
        and qf2: "\<forall>q \<in> set qs. \<not> encode_ket rst cst srcs u2 q"
        using henc_all u1 u2 qsub_f by (auto simp: encodes_ket_def)
      have b_eq: "encode_ket rst cst srcs u1 = encode_ket rst cst srcs u2"
        by (intro ext) (use ek'_uv[OF u1 v1] ek'_uv[OF u2 v2] e1 e2 eq qf1 qf2 in \<open>metis set_bits_int_outside\<close>)
      have ueq: "u1 = u2" using hinj u1 u2 b_eq by (auto simp: inj_on_def)
      have rb_eq: "smod_bits w (lo + int v1) = smod_bits w (lo + int v2)"
        using ek'_uv[OF u1 v1] ek'_uv[OF u2 v2] e1 e2 eq dq lq by (metis read_bits_int_set_bits_int)
      have veq: "v1 = v2"
      proof -
        have i1: "int v1 < (2 :: int) ^ k"
          using v1 of_nat_less_iff[where 'a=int, of v1 "2 ^ k"] by (simp add: of_nat_power)
        have i2: "int v2 < (2 :: int) ^ k"
          using v2 of_nat_less_iff[where 'a=int, of v2 "2 ^ k"] by (simp add: of_nat_power)
        have in1: "in_sbits w (lo + int v1)" and in2: "in_sbits w (lo + int v2)"
          using lo_in hi_in i1 i2 lohi unfolding in_sbits_def by (simp_all, linarith+)
        show ?thesis using rb_eq in1 in2 by simp
      qed
      show "u1' = u2'" using e1 e2 ueq veq by simp
    qed
    have w_new: "reg_writer_ok rst' cst' ?srcs' r
      (RegEntry qs w (\<lambda>\<omega>. map_option (smod_bits w) (to_int_opt (\<omega> ?s_new))) True 0 [] True {r})
      (CircRegEntry qs w 0 [] True {r} ?gs)"
    proof -
      let ?tail = "if lo mod 2 ^ k = 0 then load_const_gates qs lo else add_const_gates qs lo ?tmp (cl_carry cst)"
      have gs_split: "?gs = hadamard_low_gates qs k @ ?tail"
        by (simp add: prep_dist_gates_def)
      have fr_t: "gates_rev_frame_on ?tail
                    (writer_rd_set cst' (CircRegEntry qs w 0 [] True {r} ?gs))
                    (set qs \<union> set (cl_tmp cst'))"
      proof (cases "lo mod 2 ^ k = 0")
        case True
        show ?thesis using True cst'_eq
          by (simp add: writer_rd_set_def)
             (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_load_const[OF dq]], auto)
      next
        case False
        show ?thesis using False cst'_eq tmp_take[OF wle]
          by (simp add: writer_rd_set_def)
             (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_add_const[OF q_ne lt_tmp dt_sc]], auto)
      qed
      have fwd_t: "\<forall>u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs').
        apply_gates ?tail
          (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' ?srcs' u') qs 0) (take k qs) (u' ?s_new))) =
        ket (encode_ket rst' cst' ?srcs' u')"
      proof
        fix u' assume hu': "u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs')"
        from hu' s_dom_eq obtain u v where hu: "u \<in> src_dom srcs (live_srcs rst srcs)" and hv: "v < 2 ^ k"
          and eu': "u' = u(?s_new := v)" by auto
        have b0_eq: "set_bits_nat (encode_ket rst' cst' ?srcs' u') qs 0 = encode_ket rst cst srcs u"
        proof -
          have qf: "\<forall>q \<in> set qs. \<not> encode_ket rst cst srcs u q"
            using henc_all hu qsub_f by (auto simp: encodes_ket_def)
          show ?thesis
            using ek'_uv[OF hu hv] eu' dq qf
            by (simp add: set_bits_int_def set_bits_nat_overwrite[OF dq]
         sym[OF iffD2[OF set_bits_nat_zero_eq_set_false[OF dq] qf]])
        qed
        let ?b = "encode_ket rst cst srcs u"
        let ?su = "set_bits_nat ?b (take k qs) v"
        have len_tk: "length (take k qs) = k" using klq by simp
        have su_c: "\<not> ?su (cl_carry cst)"
        proof -
          have "cl_carry cst \<notin> set qs" using qsub_p hcarry by auto
          then show ?thesis using henc_all hu by (auto simp: encodes_ket_def)
        qed
        have su_t: "\<forall>q \<in> set ?tmp. \<not> ?su q"
        proof
          fix q assume hq: "q \<in> set ?tmp"
          have "q \<notin> set qs" using qsub_p htmp hq by (auto dest!: in_set_takeD)
          then show "\<not> ?su q" using henc_all hu hq by (auto simp: encodes_ket_def dest!: in_set_takeD)
        qed
        have su_drop: "\<forall>q \<in> set (drop k qs). \<not> ?su q"
        proof
          fix q assume qd: "q \<in> set (drop k qs)"
          have "q \<notin> set (take k qs)"
            using dq qd by (metis append_take_drop_id distinct_append disjoint_iff)
          then show "\<not> ?su q" using henc_all hu qsub_f qd by (auto simp: encodes_ket_def dest!: in_set_dropD)
        qed
        have rb_tk: "read_bits_nat ?su (take k qs) = v" using dq len_tk hv by (simp add: distinct_take)
        have rb_qs: "read_bits_nat ?su qs = v"
          using read_bits_nat_append[of ?su "take k qs" "drop k qs"] len_tk rb_tk su_drop by simp
        have apply_eq: "apply_gates ?tail (ket ?su) = ket (set_bits_int ?b qs (lo + int v))"
        proof (cases "lo mod 2 ^ k = 0")
          case True
          have dvd_nat: "2 ^ k dvd nat (lo mod 2 ^ length qs)"
          proof -
            have d1: "(2 :: int) ^ k dvd lo" using True by (simp add: dvd_eq_mod_eq_0)
            have d2: "(2 :: int) ^ k dvd 2 ^ length qs" using klq by (rule le_imp_power_dvd)
            have d3: "(2 :: int) ^ k dvd lo mod 2 ^ length qs" using d1 d2 by (simp add: dvd_mod_iff)
            then obtain q :: int where "lo mod 2 ^ length qs = 2 ^ k * q" by (auto simp: dvd_def)
            then show ?thesis by (simp add: nat_mult_distrib nat_power_eq)
          qed
          have mod_eq: "(lo + int v) mod 2 ^ length qs = int ((v + nat (lo mod 2 ^ length qs)) mod 2 ^ length qs)"
            by (simp add: mod_add_left_eq mod_add_right_eq zmod_int of_nat_add add.commute)
          have ov: "set_bits_nat ?su qs (v + nat (lo mod 2 ^ length qs)) = set_bits_nat ?b qs (v + nat (lo mod 2 ^ length qs))"
            by (intro ext set_bits_nat_cong_at) (metis set_bits_nat_take_outside)
          show ?thesis
            using True apply_gates_load_nat_gates_aligned[OF dq klq su_drop dvd_nat] rb_tk ov
                  set_bits_nat_mod[of ?b qs "v + nat (lo mod 2 ^ length qs)"] mod_eq
            by (simp add: load_const_gates_def set_bits_int_def)
        next
          case False
          have ov: "set_bits_int ?su qs (read_bits_int ?su qs + lo) = set_bits_int ?b qs (lo + int v)"
          proof -
            have r_eq: "read_bits_int ?su qs = smod_bits (length qs) (int v)"
              using rb_qs by (simp add: read_bits_int_def)
            have s_eq: "set_bits_int ?su qs (read_bits_int ?su qs + lo) = set_bits_int ?b qs (read_bits_int ?su qs + lo)"
              unfolding set_bits_int_def by (intro ext set_bits_nat_cong_at) (metis set_bits_nat_take_outside)
            have m_eq: "(smod_bits (length qs) (int v) + lo) mod 2 ^ length qs = (lo + int v) mod 2 ^ length qs"
              using smod_bits_add_right_mod[of lo "length qs" "int v"] by (simp add: add.commute)
            show ?thesis
              by (subst s_eq, simp only: r_eq set_bits_int_def m_eq)
          qed
          show ?thesis
            using False apply_gates_add_const_gates[OF q_ne lt_tmp dt_sc su_c su_t, of lo] ov by simp
        qed
        show "apply_gates ?tail
                (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' ?srcs' u') qs 0) (take k qs) (u' ?s_new))) =
              ket (encode_ket rst' cst' ?srcs' u')"
          using b0_eq eu' apply_eq ek'_uv[OF hu hv] by simp
      qed
      show ?thesis
        unfolding reg_writer_ok_def
        apply (rule conjI)
         apply simp
        apply (rule impI)
        apply (subst if_not_P, simp)
        apply (rule exI[where x="?s_new"], rule exI[where x=lo], rule exI[where x=hi], rule exI[where x=k], rule exI[where x="?tail"])
        using kw lq gs_split fr_t fwd_t by simp
    qed
    have w_old: "reg_writer_ok rst' cst' ?srcs' d ed cd"
      if ne: "d \<noteq> r" and hd': "rs_regs rst d = Some ed" and hc': "cl_regs cst d = Some cd" for d ed cd
    proof -
      from hreg_all hd' hc' have wok: "reg_writer_ok rst cst srcs d ed cd" by blast
      have cd_dj_f: "set (cre_qubits cd) \<inter> cl_free cst = {}" using hcl_regs hc' by blast
      have qs_dj_cd: "set qs \<inter> set (cre_qubits cd) = {}" using qsub_f cd_dj_f by blast
      from qsub_p htmp have qs_dj_tp: "set qs \<inter> set (cl_tmp cst) = {}" by auto
      have no_r: "(r, ep) \<notin> set (cre_writers cd)" for ep
      proof (rule notI)
        have w_eq: "cre_writers cd = re_writers ed" using hreg_all hd' hc' by blast
        assume hmem: "(r, ep) \<in> set (cre_writers cd)"
        then have hmem': "(r, ep) \<in> set (re_writers ed)" using w_eq by simp
        from hepoch hd' hmem' have "r \<in> dom (rs_regs rst) \<union> rs_released rst" by blast
        then show False using fr by (auto simp: reg_fresh_def domIff)
      qed
      have wi_eq: "cl_writers_intact (cl_regs cst') (cre_writers cd) = cl_writers_intact (cl_regs cst) (cre_writers cd)"
        using cst'_eq fr_c no_r
        by (auto simp: cl_writers_intact_def cl_fresh_def split: if_splits)
      have rd_eq: "writer_rd_set cst' cd = writer_rd_set cst cd"
      proof -
        have h_eq: "\<And>inp ep. (inp, ep) \<in> set (cre_writers cd) \<Longrightarrow> cl_regs cst' inp = cl_regs cst inp"
          using cst'_eq no_r by (auto split: if_splits)
        have c_eq: "cl_carry cst' = cl_carry cst" using cst'_eq by simp
        show ?thesis
          unfolding writer_rd_set_def c_eq
          by (rule arg_cong[where f="(\<union>) {cl_carry cst}"], rule SUP_cong[OF refl])
             (use h_eq in \<open>auto split: prod.splits\<close>)
      qed
      have wr_n_qs: "q \<notin> set qs" if hq: "q \<in> writer_rd_set cst cd" for q
      proof -
        from hq have "q = cl_carry cst \<or> (\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei))"
          by (auto simp: writer_rd_set_def split: option.splits)
        then show ?thesis
        proof
          assume "q = cl_carry cst"
          then show ?thesis using qsub_p hcarry by auto
        next
          assume "\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei)"
          then obtain a b ei where hei: "cl_regs cst a = Some ei" and qei: "q \<in> set (cre_qubits ei)" by blast
          have "set (cre_qubits ei) \<inter> cl_free cst = {}" using hcl_regs hei by blast
          then show ?thesis using qsub_f qei by blast
        qed
      qed
      have agree_ek: "encode_ket rst' cst' ?srcs' (u(?s_new := v)) q = encode_ket rst cst srcs u q"
        if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" and hv: "v < 2 ^ k"
        and hq: "q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst))" for u v q
      proof -
        have "q \<notin> set qs" using hq wr_n_qs qs_dj_cd qs_dj_tp by auto
        then show ?thesis using ek'_uv[OF hu hv] by (simp add: set_bits_int_outside)
      qed
      show ?thesis
      proof (cases "cre_prepared cd")
        case False
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          with wok wi_eq False have fr_cd: "gates_rev_frame_on (cre_gates cd) (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))"
            and fwd_cd: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)) =
              ket (encode_ket rst cst srcs u)"
            by (simp_all add: reg_writer_ok_def)
          have fwd': "\<forall>u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs').
            apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' ?srcs' u') (cre_qubits cd) 0)) =
            ket (encode_ket rst' cst' ?srcs' u')"
          proof
            fix u' assume hu': "u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs')"
            from hu' s_dom_eq obtain u v where hu: "u \<in> src_dom srcs (live_srcs rst srcs)" and hv: "v < 2 ^ k"
              and eu': "u' = u(?s_new := v)" by auto
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0 q =
                        set_bits_nat (encode_ket rst' cst' ?srcs' u') (cre_qubits cd) 0 q"
              using agree_ek[OF hu hv] eu' by (auto intro!: set_bits_nat_cong_at)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u q
                            else set_bits_nat (encode_ket rst' cst' ?srcs' u') (cre_qubits cd) 0 q) =
                       encode_ket rst' cst' ?srcs' u'"
              by (intro ext) (use agree_ek[OF hu hv] eu' in \<open>auto simp: set_bits_nat_outside\<close>)
            show "apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' ?srcs' u') (cre_qubits cd) 0)) =
                  ket (encode_ket rst' cst' ?srcs' u')"
              using apply_gates_rev_frame_ket[OF fr_cd fwd_cd[rule_format, OF hu] ag] res by simp
          qed
          show ?thesis using rw_ne False fr_cd fwd' rd_eq cst'_eq by (simp add: reg_writer_ok_def)
        qed
      next
        case True
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          with wok wi_eq True obtain s_d lo_d hi_d k_d tail_gs where
            hsd: "srcs s_d = Some (lo_d, hi_d, k_d, d)" and kd: "k_d \<le> cre_width cd" and
            gsd: "cre_gates cd = hadamard_low_gates (cre_qubits cd) k_d @ tail_gs" and
            fr_t: "gates_rev_frame_on tail_gs (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))" and
            fwd_t: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates tail_gs
                (ket (set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)
                                   (take k_d (cre_qubits cd)) (u s_d))) =
              ket (encode_ket rst cst srcs u)"
            by (auto simp: reg_writer_ok_def)
          have ne_sd: "s_d \<noteq> ?s_new" using hsd s_fresh by auto
          have fwd_t': "\<forall>u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs').
            apply_gates tail_gs
              (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' ?srcs' u') (cre_qubits cd) 0)
                                 (take k_d (cre_qubits cd)) (u' s_d))) =
            ket (encode_ket rst' cst' ?srcs' u')"
          proof
            fix u' assume hu': "u' \<in> src_dom ?srcs' (live_srcs rst' ?srcs')"
            from hu' s_dom_eq obtain u v where hu: "u \<in> src_dom srcs (live_srcs rst srcs)" and hv: "v < 2 ^ k"
              and eu': "u' = u(?s_new := v)" by auto
            have us_eq: "u' s_d = u s_d" using eu' ne_sd by simp
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q =
                        set_bits_nat (set_bits_nat (encode_ket rst' cst' ?srcs' u') (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u' s_d) q"
              using agree_ek[OF hu hv] eu' us_eq
              by (auto intro!: set_bits_nat_cong_at dest!: in_set_takeD)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u q
                            else set_bits_nat (set_bits_nat (encode_ket rst' cst' ?srcs' u') (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u' s_d) q) =
                       encode_ket rst' cst' ?srcs' u'"
              by (intro ext) (use agree_ek[OF hu hv] eu' in \<open>auto simp: set_bits_nat_outside dest!: in_set_takeD\<close>)
            show "apply_gates tail_gs
                    (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' ?srcs' u') (cre_qubits cd) 0)
                                       (take k_d (cre_qubits cd)) (u' s_d))) =
                  ket (encode_ket rst' cst' ?srcs' u')"
              using apply_gates_rev_frame_ket[OF fr_t fwd_t[rule_format, OF hu] ag] res us_eq by simp
          qed
          show ?thesis
            using rw_ne True hsd ne_sd kd gsd fr_t fwd_t' rd_eq cst'_eq
            by (simp add: reg_writer_ok_def) (blast intro: exI)
        qed
      qed
    qed
    have hepoch': "\<forall>ra er. rs_regs rst' ra = Some er \<longrightarrow>
      (\<forall>(inp, ep) \<in> set (re_writers er).
         inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
         (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei))"
    proof (intro allI impI ballI, clarify)
      fix ra er inp ep assume hra: "rs_regs rst' ra = Some er" and hmem: "(inp, ep) \<in> set (re_writers er)"
      from hra hmem have ne_ra: "ra \<noteq> r" and old_ra: "rs_regs rst ra = Some er"
        using s_eq_def by (auto split: if_splits)
      from hepoch old_ra hmem have dom_old: "inp \<in> dom (rs_regs rst) \<union> rs_released rst"
        and le_old: "\<forall>ei. rs_regs rst inp = Some ei \<longrightarrow> ep \<le> re_epoch ei" by blast+
      have ne_inp: "inp \<noteq> r" using dom_old fr by (auto simp: reg_fresh_def domIff)
      show "inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
            (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei)"
        using dom_old le_old ne_inp s_eq_def by (auto simp: domIff split: if_splits)
    qed
    have hsrcs': "\<forall>s loa hia ka ra. ?srcs' s = Some (loa, hia, ka, ra) \<longrightarrow>
      loa < hia \<and> hia - loa = 2 ^ ka \<and>
      rs_table rst' s = Some (embed_real_law (uniform_int_range_law loa hia)) \<and>
      ra \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
      (\<forall>era. rs_regs rst' ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era) \<and>
      (\<forall>s' lo' hi' k'. ?srcs' s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s)"
    proof (intro allI impI)
      fix s loa hia ka ra assume hs: "?srcs' s = Some (loa, hia, ka, ra)"
      show "loa < hia \<and> hia - loa = 2 ^ ka \<and>
            rs_table rst' s = Some (embed_real_law (uniform_int_range_law loa hia)) \<and>
            ra \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
            (\<forall>era. rs_regs rst' ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era) \<and>
            (\<forall>s' lo' hi' k'. ?srcs' s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s)"
      proof (cases "s = ?s_new")
        case True
        with hs have eq: "loa = lo" "hia = hi" "ka = k" "ra = r" by auto
        have uniq: "\<forall>s' lo' hi' k'. ?srcs' s' = Some (lo', hi', k', r) \<longrightarrow> s' = ?s_new"
        proof (intro allI impI)
          fix s' lo' hi' k' assume hs': "?srcs' s' = Some (lo', hi', k', r)"
          show "s' = ?s_new"
          proof (rule ccontr)
            assume ne: "s' \<noteq> ?s_new"
            with hs' have "srcs s' = Some (lo', hi', k', r)" by simp
            with hsrcs have "r \<in> dom (rs_regs rst) \<union> rs_released rst" by blast
            then show False using fr by (auto simp: reg_fresh_def domIff)
          qed
        qed
        have c3: "rs_table rst' ?s_new = Some (embed_real_law (uniform_int_range_law lo hi))"
          by (simp add: s_eq_def L_val)
        have c4: "r \<in> dom (rs_regs rst') \<union> rs_released rst'"
          by (simp add: s_eq_def)
        have c5: "\<forall>era. rs_regs rst' r = Some era \<longrightarrow> re_prepared era \<and> r \<in> re_origins era"
          by (simp add: s_eq_def)
        show ?thesis
          unfolding eq True
          by (intro conjI lt lohi c3 c4 c5 uniq)
      next
        case False
        with hs have old: "srcs s = Some (loa, hia, ka, ra)" by simp
        from hsrcs old have h1: "loa < hia" and h1b: "hia - loa = 2 ^ ka"
          and h2: "rs_table rst s = Some (embed_real_law (uniform_int_range_law loa hia))"
          and h3: "ra \<in> dom (rs_regs rst) \<union> rs_released rst"
          and h4: "\<forall>era. rs_regs rst ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era"
          and h5: "\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s" by blast+
        have ne_ra: "ra \<noteq> r" using h3 fr by (auto simp: reg_fresh_def domIff)
        have c3: "rs_table rst' s = Some (embed_real_law (uniform_int_range_law loa hia))"
          using False h2 by (simp add: s_eq_def)
        have c4: "ra \<in> dom (rs_regs rst') \<union> rs_released rst'"
          using h3 ne_ra by (auto simp: s_eq_def domIff)
        have c5: "\<forall>era. rs_regs rst' ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era"
          using h4 ne_ra by (simp add: s_eq_def)
        have uniq: "\<forall>s' lo' hi' k'. ?srcs' s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s"
          using h5 ne_ra by (auto split: if_splits)
        show ?thesis
          by (intro conjI h1 h1b c3 c4 c5 uniq)
      qed
    qed
    have hreg_all': "\<forall>ra era ca. rs_regs rst' ra = Some era \<longrightarrow> cl_regs cst' ra = Some ca \<longrightarrow>
      cre_qubits ca = re_qubits era \<and>
      cre_width ca = re_width era \<and>
      cre_epoch ca = re_epoch era \<and>
      cre_writers ca = re_writers era \<and>
      cre_prepared ca = re_prepared era \<and>
      cre_origins ca = re_origins era \<and>
      (re_prepared era \<longrightarrow> (\<exists>s loa hia ka. ?srcs' s = Some (loa, hia, ka, ra))) \<and>
      (\<forall>\<omega>. valid_outcome ?srcs' \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)) \<and>
      (\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)) \<and>
      (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' ?srcs'. src_owner (the (?srcs' s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
         re_val era (lift_outcome ?srcs' u1) = re_val era (lift_outcome ?srcs' u2)) \<and>
      reg_writer_ok rst' cst' ?srcs' ra era ca"
    proof (intro allI impI)
      fix ra era ca assume hra: "rs_regs rst' ra = Some era" and hca: "cl_regs cst' ra = Some ca"
      show "cre_qubits ca = re_qubits era \<and> cre_width ca = re_width era \<and> cre_epoch ca = re_epoch era \<and>
            cre_writers ca = re_writers era \<and> cre_prepared ca = re_prepared era \<and> cre_origins ca = re_origins era \<and>
            (re_prepared era \<longrightarrow> (\<exists>s loa hia ka. ?srcs' s = Some (loa, hia, ka, ra))) \<and>
            (\<forall>\<omega>. valid_outcome ?srcs' \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)) \<and>
            (\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)) \<and>
            (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' ?srcs'. src_owner (the (?srcs' s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
               re_val era (lift_outcome ?srcs' u1) = re_val era (lift_outcome ?srcs' u2)) \<and>
            reg_writer_ok rst' cst' ?srcs' ra era ca"
      proof (cases "ra = r")
        case True
        with hra hca s_eq_def cst'_eq have era_eq: "era = RegEntry qs w (\<lambda>\<omega>. map_option (smod_bits w) (to_int_opt (\<omega> ?s_new))) True 0 [] True {r}"
          and ca_eq: "ca = CircRegEntry qs w 0 [] True {r} ?gs" by auto
        have s_new_live: "?s_new \<in> live_srcs rst' ?srcs'"
          using s_eq_def by (auto simp: live_srcs_def)
        have val_ok: "\<forall>\<omega>. valid_outcome ?srcs' \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)"
        proof (intro allI impI)
          fix \<omega> assume hv: "valid_outcome ?srcs' \<omega>"
          from hv have "\<exists>u < 2 ^ k. \<omega> ?s_new = Some (of_int (lo + int u))"
            by (simp add: valid_outcome_def)
          then obtain u where hu: "u < 2 ^ k" and hw: "\<omega> ?s_new = Some (of_int (lo + int u))" by blast
          have ti: "to_int_opt (\<omega> ?s_new) = Some (lo + int u)"
            using hw by (simp add: to_int_opt_def flip: of_int_add)
          show "\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z"
            using era_eq ti smod_bits_in_sbits[OF w1] by simp
        qed
        have dep_ok: "\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' ?srcs'. src_owner (the (?srcs' s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
          re_val era (lift_outcome ?srcs' u1) = re_val era (lift_outcome ?srcs' u2)"
        proof (intro allI impI)
          fix u1 u2 :: "nat \<Rightarrow> nat" assume ag: "\<forall>s \<in> live_srcs rst' ?srcs'. src_owner (the (?srcs' s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s"
          have "u1 ?s_new = u2 ?s_new" using ag s_new_live era_eq by (simp add: src_owner_def)
          then show "re_val era (lift_outcome ?srcs' u1) = re_val era (lift_outcome ?srcs' u2)"
            using era_eq by (simp add: lift_outcome_def)
        qed
        have hp': "re_prepared era \<longrightarrow> (\<exists>s loa hia ka. ?srcs' s = Some (loa, hia, ka, ra))"
          using True by (auto intro: exI[where x="?s_new"])
        show ?thesis
          by (intro conjI hp' val_ok dep_ok)
             (use True era_eq ca_eq w_new in simp_all)
      next
        case False
        with hra hca s_eq_def cst'_eq have old_r: "rs_regs rst ra = Some era" and old_c: "cl_regs cst ra = Some ca" by auto
        from hreg_all old_r old_c have
          eqs: "cre_qubits ca = re_qubits era" "cre_width ca = re_width era" "cre_epoch ca = re_epoch era"
               "cre_writers ca = re_writers era" "cre_prepared ca = re_prepared era" "cre_origins ca = re_origins era"
          and hp: "re_prepared era \<longrightarrow> (\<exists>s loa hia ka. srcs s = Some (loa, hia, ka, ra))"
          and hv0: "\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)"
          and hnr: "\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)"
          and hd0: "\<forall>u1 u2. (\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
                     re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)" by blast+
        have hp': "re_prepared era \<longrightarrow> (\<exists>s loa hia ka. ?srcs' s = Some (loa, hia, ka, ra))"
        proof
          assume "re_prepared era"
          with hp obtain s loa hia ka where hs: "srcs s = Some (loa, hia, ka, ra)" by blast
          have "s \<noteq> ?s_new" using hs s_fresh by auto
          then show "\<exists>s loa hia ka. ?srcs' s = Some (loa, hia, ka, ra)" using hs by (intro exI[where x=s]) auto
        qed
        have hv': "\<forall>\<omega>. valid_outcome ?srcs' \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)"
        proof (intro allI impI)
          fix \<omega> assume hv: "valid_outcome ?srcs' \<omega>"
          have "valid_outcome srcs \<omega>"
          proof (unfold valid_outcome_def, intro allI impI)
            fix s loa hia ka raa assume hs: "srcs s = Some (loa, hia, ka, raa)"
            have ne: "s \<noteq> ?s_new" using hs s_fresh by auto
            then have "?srcs' s = Some (loa, hia, ka, raa)" using hs by simp
            with hv show "\<exists>u < 2 ^ ka. \<omega> s = Some (of_int (loa + int u))"
              unfolding valid_outcome_def by blast
          qed
          with hv0 show "\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z" by blast
        qed
        have hd': "\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' ?srcs'. src_owner (the (?srcs' s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
          re_val era (lift_outcome ?srcs' u1) = re_val era (lift_outcome ?srcs' u2)"
        proof (intro allI impI)
          fix u1 u2 :: "nat \<Rightarrow> nat" assume ag: "\<forall>s \<in> live_srcs rst' ?srcs'. src_owner (the (?srcs' s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s"
          have ag0: "\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s"
          proof (intro ballI impI)
            fix s assume hs: "s \<in> live_srcs rst srcs" and ho: "src_owner (the (srcs s)) \<in> re_origins era"
            have "s \<noteq> ?s_new" using hs s_fresh by (auto simp: live_srcs_def)
            then have "s \<in> live_srcs rst' ?srcs'" "the (?srcs' s) = the (srcs s)" using hs L_eq by auto
            with ag ho show "u1 s = u2 s" by simp
          qed
          from wfr old_r have ro_r: "reads_only_int_rv (dom (rs_table rst)) (re_val era)"
            unfolding wf_reg_state_def by blast
          have lift_agree: "re_val era (lift_outcome ?srcs' u) = re_val era (lift_outcome srcs u)" for u
          proof -
            have "restrict (lift_outcome ?srcs' u) (dom (rs_table rst)) =
                  restrict (lift_outcome srcs u) (dom (rs_table rst))"
            proof (intro ext)
              fix s
              show "restrict (lift_outcome ?srcs' u) (dom (rs_table rst)) s =
                    restrict (lift_outcome srcs u) (dom (rs_table rst)) s"
              proof (cases "s \<in> dom (rs_table rst)")
                case False then show ?thesis by (simp add: restrict_def)
              next
                case True
                with hdom_s s_fresh have ne_s: "s \<noteq> ?s_new" by auto
                then show ?thesis using True by (cases "srcs s") (auto simp: restrict_def lift_outcome_def)
              qed
            qed
            then show ?thesis using ro_r unfolding reads_only_int_rv_def by blast
          qed
          show "re_val era (lift_outcome ?srcs' u1) = re_val era (lift_outcome ?srcs' u2)"
            using hd0[rule_format, OF ag0[rule_format]] lift_agree[of u1] lift_agree[of u2] by simp
        qed
        show ?thesis using eqs hp' hv' hnr hd' w_old[OF False old_r old_c] by simp
      qed
    qed
    have hdom_s': "dom ?srcs' = dom (rs_table rst')"
      using hdom_s s_eq_def by (auto simp: domIff)
    have "sim_inv rst' cst' ?srcs'"
      unfolding sim_inv_def
      apply (intro conjI)
      apply (rule wfr')
      apply (rule wfc')
      apply (simp add: s_eq_def cst'_eq hpool)
      apply (simp add: s_eq_def cst'_eq hfree)
      apply (simp add: s_eq_def cst'_eq hrel)
      apply (simp add: s_eq_def cst'_eq hdom_r)
      apply (rule hcov')
      apply (rule hdom_s')
      apply (rule hsrcs')
      apply (rule hepoch')
      apply (rule hreg_all')
      apply (rule henc')
      apply (rule hinj')
      apply (rule state'_eq)
      done
    then show ?thesis using VRPrepDist by (intro exI[where x="?srcs'"]) simp
  next
    case (VRBinOp bop dst qs lhs rhs w)
    with hd obtain el er where fr: "reg_fresh rst dst" and qok: "reg_qubits_ok rst qs w"
      and h_lhs: "rs_regs rst lhs = Some el" and h_rhs: "rs_regs rst rhs = Some er"
      and rst'_eq: "rst' = RegState (rs_pool rst) (rs_free rst - set qs)
                        ((rs_regs rst)(dst \<mapsto> RegEntry qs w (apply_int_binop bop w (re_val el) (re_val er))
                           (re_is_rv el \<or> re_is_rv er) 0 [(lhs, re_epoch el), (rhs, re_epoch er)] False
                           (re_origins el \<union> re_origins er)))
                        (rs_released rst) (rs_table rst)"
      by (auto simp: denote_reg_op_def Let_def split: if_splits option.splits)
    from hl VRBinOp hdom_r h_lhs h_rhs obtain cel cer where
      fr_c: "cl_fresh cst dst" and qok_c: "cl_qubits_ok cst qs w" and wle: "w \<le> length (cl_tmp cst)"
      and hc_l: "cl_regs cst lhs = Some cel" and hc_r: "cl_regs cst rhs = Some cer"
      and cst'_eq: "cst' = CircLowerState (cl_pool cst) (cl_carry cst) (cl_tmp cst) (cl_total cst)
                        (cl_free cst - set qs)
                        ((cl_regs cst)(dst \<mapsto> CircRegEntry qs w 0 [(lhs, cre_epoch cel), (rhs, cre_epoch cer)] False
                           (cre_origins cel \<union> cre_origins cer)
                           (binop_gates bop qs (cre_qubits cel) (cre_qubits cer) (take w (cl_tmp cst)) (cl_carry cst))))
                        (cl_released cst)
                        (cl_gates cst @ binop_gates bop qs (cre_qubits cel) (cre_qubits cer) (take w (cl_tmp cst)) (cl_carry cst))"
      by (auto simp: lower_reg_op_def Let_def split: if_splits option.splits)
    let ?tmp = "take w (cl_tmp cst)"
    let ?gs = "binop_gates bop qs (cre_qubits cel) (cre_qubits cer) ?tmp (cl_carry cst)"
    have dq: "distinct qs" and lq: "length qs = w" and w1: "w \<ge> 1"
      and qsub_f: "set qs \<subseteq> cl_free cst" and qsub_p: "set qs \<subseteq> {..<cl_pool cst}"
      using qok_c by (simp_all add: cl_qubits_ok_def)
    have q_ne: "qs \<noteq> []" using w1 lq by auto
    have el_eq: "cre_qubits cel = re_qubits el" "cre_epoch cel = re_epoch el" "cre_origins cel = re_origins el"
      and er_eq: "cre_qubits cer = re_qubits er" "cre_epoch cer = re_epoch er" "cre_origins cer = re_origins er"
      using sim_inv_reg_entry_eq[OF inv h_lhs hc_l] sim_inv_reg_entry_eq[OF inv h_rhs hc_r] by simp_all
    have dl_q: "distinct (cre_qubits cel)" and dr_q: "distinct (cre_qubits cer)"
      and el_ne: "cre_qubits cel \<noteq> []" and er_ne: "cre_qubits cer \<noteq> []"
      and el_dj_qs: "set (cre_qubits cel) \<inter> set qs = {}" and er_dj_qs: "set (cre_qubits cer) \<inter> set qs = {}"
      using hcl_regs[rule_format, OF hc_l] hcl_regs[rule_format, OF hc_r] qsub_f by auto
    have dt_sc: "distinct (cl_carry cst # qs @ ?tmp)" using scratch_dj[OF dq qsub_p wle] .
    have lt_tmp: "length ?tmp = length qs" using tmp_take[OF wle] lq by simp
    have el_dj_t: "set (cre_qubits cel) \<inter> set ?tmp = {}" and carry_nl: "cl_carry cst \<notin> set (cre_qubits cel)"
      using reg_dj_tmp[OF hc_l wle] by auto
    have er_dj_t: "set (cre_qubits cer) \<inter> set ?tmp = {}" and carry_nr: "cl_carry cst \<notin> set (cre_qubits cer)"
      using reg_dj_tmp[OF hc_r wle] by auto
    have qs_dj_el: "set qs \<inter> set (cre_qubits cel) = {}" using el_dj_qs by blast
    have qs_dj_er: "set qs \<inter> set (cre_qubits cer) = {}" using er_dj_qs by blast
    have tmp_dj_el: "set ?tmp \<inter> set (cre_qubits cel) = {}" using el_dj_t by blast
    have tmp_dj_er: "set ?tmp \<inter> set (cre_qubits cer) = {}" using er_dj_t by blast
    have L_eq: "live_srcs rst' srcs = live_srcs rst srcs"
    proof -
      have no_src: "\<And>s lo hi k. srcs s = Some (lo, hi, k, dst) \<Longrightarrow> False"
        using hsrcs fr by (force simp: reg_fresh_def domIff)
      show ?thesis
        unfolding live_srcs_def
        using rst'_eq no_src by (intro set_eqI iffI) (auto simp: domIff split: if_splits dest: no_src)
    qed
    have hcov': "\<forall>q < rs_pool rst'. q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
    proof (intro allI impI)
      fix q assume hq: "q < rs_pool rst'"
      have qlt: "q < rs_pool rst" using hq rst'_eq by simp
      show "q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
      proof (cases "q \<in> set qs")
        case True
        then show ?thesis using rst'_eq by auto
      next
        case False
        from hcov[rule_format, OF qlt] show ?thesis
        proof
          assume "q \<in> rs_free rst"
          then show ?thesis using False rst'_eq by simp
        next
          assume "\<exists>r' er'. rs_regs rst r' = Some er' \<and> q \<in> set (re_qubits er')"
          then obtain r' er' where hr': "rs_regs rst r' = Some er'" and qr': "q \<in> set (re_qubits er')" by blast
          have ne: "r' \<noteq> dst" using hr' fr by (auto simp: reg_fresh_def)
          then show ?thesis using hr' qr' rst'_eq by auto
        qed
      qed
    qed
    have binop_step:
      "apply_gates ?gs (ket b) =
       ket (set_bits_int b qs (eval_int_binop bop (read_bits_int b (cre_qubits cel)) (read_bits_int b (cre_qubits cer))))"
      if bc: "\<not> b (cl_carry cst)" and bq: "\<forall>q \<in> set qs. \<not> b q" and bt: "\<forall>q \<in> set ?tmp. \<not> b q" for b
    proof -
      let ?b1 = "set_bits_int b qs (read_bits_int b (cre_qubits cel))"
      have c_nq: "cl_carry cst \<notin> set qs" using qsub_p hcarry by auto
      have b1_c: "\<not> ?b1 (cl_carry cst)" using bc set_bits_int_outside[OF c_nq] by simp
      have b1_t: "\<forall>q \<in> set ?tmp. \<not> ?b1 q"
      proof (intro ballI)
        fix q assume hq: "q \<in> set ?tmp"
        with qsub_p htmp have q_nq: "q \<notin> set qs" by (auto dest!: in_set_takeD)
        show "\<not> ?b1 q" using bt hq set_bits_int_outside[OF q_nq] by simp
      qed
      have b1_qs: "read_bits_int ?b1 qs = smod_bits w (read_bits_int b (cre_qubits cel))" using dq lq by simp
      have b1_er: "read_bits_int ?b1 (cre_qubits cer) = read_bits_int b (cre_qubits cer)"
        using er_dj_qs by (intro read_bits_int_cong) (auto simp: disjoint_iff)
      show ?thesis
      proof (cases bop)
        case RAdd
        show ?thesis
          using RAdd apply_gates_copy_signed_gates[OF el_ne q_ne dq el_dj_qs bq]
                apply_gates_add_signed_gates[OF er_ne q_ne lt_tmp dt_sc dr_q carry_nr er_dj_qs er_dj_t b1_c b1_t]
                b1_qs b1_er lq
          by (simp add: binop_gates_def set_bits_int_def
                        set_bits_nat_overwrite[OF dq] smod_bits_add_left_mod)
      next
        case RSub
        show ?thesis
          using RSub apply_gates_copy_signed_gates[OF el_ne q_ne dq el_dj_qs bq]
                apply_gates_sub_signed_gates[OF er_ne q_ne lt_tmp dt_sc dr_q carry_nr er_dj_qs er_dj_t b1_c b1_t]
                b1_qs b1_er lq
          by (simp add: binop_gates_def set_bits_int_def
                        set_bits_nat_overwrite[OF dq] smod_bits_diff_left_mod)
      next
        case RMul
        show ?thesis
          using RMul apply_gates_mul_signed_gates[OF q_ne el_ne er_ne lt_tmp dt_sc
                  qs_dj_el qs_dj_er tmp_dj_el tmp_dj_er carry_nl carry_nr bc bt bq]
          by (simp add: binop_gates_def)
      qed
    qed
    let ?b_new = "\<lambda>u. set_bits_int (encode_ket rst cst srcs u) qs
                        (eval_int_binop bop (read_bits_int (encode_ket rst cst srcs u) (cre_qubits cel))
                                           (read_bits_int (encode_ket rst cst srcs u) (cre_qubits cer)))"
    have enc'_u: "encodes_ket rst' cst' srcs u (?b_new u)"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" for u
    proof -
      have hb: "encodes_ket rst cst srcs u (encode_ket rst cst srcs u)" using henc_all hu by simp
      from hb h_lhs obtain zl where hzl: "re_val el (lift_outcome srcs u) = Some zl"
        and rbl: "read_bits_int (encode_ket rst cst srcs u) (cre_qubits cel) = zl"
        unfolding encodes_ket_def el_eq(1) by blast
      from hb h_rhs obtain zr where hzr: "re_val er (lift_outcome srcs u) = Some zr"
        and rbr: "read_bits_int (encode_ket rst cst srcs u) (cre_qubits cer) = zr"
        unfolding encodes_ket_def er_eq(1) by blast
      have other_ok:
        "\<exists>z. re_val er' (lift_outcome srcs u) = Some z \<and> read_bits_int (?b_new u) (re_qubits er') = z"
        if ne: "r' \<noteq> dst" and hr': "rs_regs rst r' = Some er'" for r' er'
      proof -
        from hdom_r hr' obtain ce' where hc': "cl_regs cst r' = Some ce'" by auto
        have disj: "set qs \<inter> set (re_qubits er') = {}"
          using qsub_f hcl_regs[rule_format, OF hc'] sim_inv_reg_entry_eq(1)[OF inv hr' hc'] by auto
        from hb hr' obtain z where hz: "re_val er' (lift_outcome srcs u) = Some z"
          and hrb: "read_bits_int (encode_ket rst cst srcs u) (re_qubits er') = z"
          unfolding encodes_ket_def by blast
        have "read_bits_int (?b_new u) (re_qubits er') = z"
          by (rule trans[OF read_bits_int_cong hrb], rule ballI, rule set_bits_int_outside)
             (use disj in auto)
        then show ?thesis using hz by blast
      qed
      have r_ok: "apply_int_binop bop w (re_val el) (re_val er) (lift_outcome srcs u) = Some (smod_bits w (eval_int_binop bop zl zr))"
        using hzl hzr by (simp add: apply_int_binop_def)
      have out_ge: "\<forall>q \<ge> cl_total cst'. \<not> ?b_new u q"
      proof (intro allI impI)
        fix q assume hq: "q \<ge> cl_total cst'"
        have q_nq: "q \<notin> set qs" using hq qsub_p htot cst'_eq by auto
        show "\<not> ?b_new u q" using hq hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      have out_free: "\<forall>q \<in> cl_free cst'. \<not> ?b_new u q"
      proof (intro ballI)
        fix q assume hq: "q \<in> cl_free cst'"
        have q_nq: "q \<notin> set qs" using hq cst'_eq by auto
        show "\<not> ?b_new u q" using hq hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      have out_carry: "\<not> ?b_new u (cl_carry cst')"
      proof -
        have q_nq: "cl_carry cst \<notin> set qs" using qsub_p hcarry by auto
        show ?thesis using hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      have out_tmp: "\<forall>q \<in> set (cl_tmp cst'). \<not> ?b_new u q"
      proof (intro ballI)
        fix q assume hq: "q \<in> set (cl_tmp cst')"
        have q_nq: "q \<notin> set qs" using hq qsub_p htmp cst'_eq by auto
        show "\<not> ?b_new u q" using hq hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      show ?thesis
        unfolding encodes_ket_def
        using out_ge out_free out_carry out_tmp other_ok r_ok rbl rbr dq lq rst'_eq cst'_eq
        by (intro conjI) simp_all
    qed
    have ek'_eq: "encode_ket rst' cst' srcs u = ?b_new u"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" for u
      by (subst encode_ket_def)
         (rule the_equality[where P="encodes_ket rst' cst' srcs u", OF enc'_u[OF hu]],
          rule encodes_ket_unique[OF wfc' _ _ _ _ hcov' _ enc'_u[OF hu]],
          use hpool hfree hdom_r hreg_all rst'_eq cst'_eq in auto)
    have step_ket:
      "apply_gates ?gs (ket (encode_ket rst cst srcs u)) = ket (encode_ket rst' cst' srcs u)"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" for u
    proof -
      have hb: "encodes_ket rst cst srcs u (encode_ket rst cst srcs u)" using henc_all hu by simp
      show ?thesis
        using binop_step[of "encode_ket rst cst srcs u"] hb qsub_f ek'_eq[OF hu]
        by (auto simp: encodes_ket_def dest!: in_set_takeD)
    qed
    have state'_eq: "apply_gates (cl_gates cst') (ket (\<lambda>_. False)) =
      (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
           (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). ket (encode_ket rst' cst' srcs u) b))"
      using cst'_eq state_eq L_eq
      apply (simp add: apply_gates_scale apply_gates_sum divide_inverse mult.commute)
      apply (intro ext)
      apply (simp add: step_ket)
      done
    have hinj': "inj_on (encode_ket rst' cst' srcs) (src_dom srcs (live_srcs rst' srcs))"
    proof (rule inj_onI)
      fix u1 u2 assume h1: "u1 \<in> src_dom srcs (live_srcs rst' srcs)"
        and h2: "u2 \<in> src_dom srcs (live_srcs rst' srcs)"
        and eq: "encode_ket rst' cst' srcs u1 = encode_ket rst' cst' srcs u2"
      have qf1: "\<forall>q \<in> set qs. \<not> encode_ket rst cst srcs u1 q"
        and qf2: "\<forall>q \<in> set qs. \<not> encode_ket rst cst srcs u2 q"
        using henc_all L_eq h1 h2 qsub_f by (auto simp: encodes_ket_def)
      have "encode_ket rst cst srcs u1 = encode_ket rst cst srcs u2"
        by (intro ext) (use ek'_eq L_eq h1 h2 eq qf1 qf2 in \<open>metis set_bits_int_outside\<close>)
      then show "u1 = u2" using hinj L_eq h1 h2 by (auto simp: inj_on_def)
    qed
    have fr_gs: "gates_rev_frame_on ?gs
                   (writer_rd_set cst' (CircRegEntry qs w 0 [(lhs, cre_epoch cel), (rhs, cre_epoch cer)] False (cre_origins cel \<union> cre_origins cer) ?gs))
                   (set qs \<union> set (cl_tmp cst'))"
    proof -
      have l_ne: "lhs \<noteq> dst" and r_ne: "rhs \<noteq> dst" using fr_c hc_l hc_r by (auto simp: cl_fresh_def domIff)
      have rd_eq: "writer_rd_set cst' (CircRegEntry qs w 0 [(lhs, cre_epoch cel), (rhs, cre_epoch cer)] False (cre_origins cel \<union> cre_origins cer) ?gs) =
                   set (cre_qubits cel) \<union> set (cre_qubits cer) \<union> {cl_carry cst}"
        using cst'_eq l_ne r_ne hc_l hc_r by (auto simp: writer_rd_set_def)
      have core: "gates_rev_frame_on ?gs
                    (set (cre_qubits cel) \<union> set (cre_qubits cer) \<union> {cl_carry cst})
                    (set qs \<union> set (cl_tmp cst'))"
      proof (cases bop)
        case RAdd
        have f1: "gates_rev_frame_on (copy_signed_gates (cre_qubits cel) qs)
                    (set (cre_qubits cel) \<union> set (cre_qubits cer) \<union> {cl_carry cst}) (set qs \<union> set (cl_tmp cst))"
          by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_copy_signed[OF el_ne el_dj_qs]]) auto
        have f2: "gates_rev_frame_on (add_signed_gates qs (cre_qubits cer) ?tmp (cl_carry cst))
                    (set (cre_qubits cel) \<union> set (cre_qubits cer) \<union> {cl_carry cst}) (set qs \<union> set (cl_tmp cst))"
          by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_add_signed[OF er_ne q_ne lt_tmp dt_sc dr_q carry_nr er_dj_qs er_dj_t]])
             (use tmp_take[OF wle] in auto)
        show ?thesis using RAdd gates_rev_frame_on_append[OF f1 f2] cst'_eq by (simp add: binop_gates_def)
      next
        case RSub
        have f1: "gates_rev_frame_on (copy_signed_gates (cre_qubits cel) qs)
                    (set (cre_qubits cel) \<union> set (cre_qubits cer) \<union> {cl_carry cst}) (set qs \<union> set (cl_tmp cst))"
          by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_copy_signed[OF el_ne el_dj_qs]]) auto
        have f2: "gates_rev_frame_on (sub_signed_gates qs (cre_qubits cer) ?tmp (cl_carry cst))
                    (set (cre_qubits cel) \<union> set (cre_qubits cer) \<union> {cl_carry cst}) (set qs \<union> set (cl_tmp cst))"
          by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_sub_signed[OF er_ne q_ne lt_tmp dt_sc dr_q carry_nr er_dj_qs er_dj_t]])
             (use tmp_take[OF wle] in auto)
        show ?thesis using RSub gates_rev_frame_on_append[OF f1 f2] cst'_eq by (simp add: binop_gates_def)
      next
        case RMul
        have f1: "gates_rev_frame_on (mul_signed_gates qs (cre_qubits cel) (cre_qubits cer) ?tmp (cl_carry cst))
                    (set (cre_qubits cel) \<union> set (cre_qubits cer) \<union> {cl_carry cst}) (set qs \<union> set (cl_tmp cst))"
          by (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_mul_signed[OF q_ne el_ne er_ne lt_tmp dt_sc tmp_dj_el tmp_dj_er]])
             (use tmp_take[OF wle] in auto)
        show ?thesis using RMul f1 cst'_eq by (simp add: binop_gates_def)
      qed
      show ?thesis using core rd_eq by simp
    qed
    have w_new: "reg_writer_ok rst' cst' srcs dst
      (RegEntry qs w (apply_int_binop bop w (re_val el) (re_val er)) (re_is_rv el \<or> re_is_rv er) 0
         [(lhs, re_epoch el), (rhs, re_epoch er)] False (re_origins el \<union> re_origins er))
      (CircRegEntry qs w 0 [(lhs, cre_epoch cel), (rhs, cre_epoch cer)] False
         (cre_origins cel \<union> cre_origins cer) ?gs)"
    proof -
      have rw_ne: "dst \<notin> fst ` set [(lhs, cre_epoch cel), (rhs, cre_epoch cer)]"
        using fr_c hc_l hc_r by (auto simp: cl_fresh_def domIff)
      have fwd_new: "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
        apply_gates ?gs (ket (set_bits_nat (encode_ket rst' cst' srcs u) qs 0)) =
        ket (encode_ket rst' cst' srcs u)"
      proof
        fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
        have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
        have b0_eq: "set_bits_nat (encode_ket rst' cst' srcs u) qs 0 = encode_ket rst cst srcs u"
        proof -
          have qf: "\<forall>q \<in> set qs. \<not> encode_ket rst cst srcs u q"
            using henc_all hu0 qsub_f by (auto simp: encodes_ket_def)
          show ?thesis
            using ek'_eq[OF hu0] dq qf
            by (simp add: set_bits_int_def set_bits_nat_overwrite[OF dq]
         sym[OF iffD2[OF set_bits_nat_zero_eq_set_false[OF dq] qf]])
        qed
        show "apply_gates ?gs (ket (set_bits_nat (encode_ket rst' cst' srcs u) qs 0)) =
              ket (encode_ket rst' cst' srcs u)" using b0_eq step_ket[OF hu0] by simp
      qed
      show ?thesis using rw_ne fr_gs fwd_new by (simp add: reg_writer_ok_def)
    qed
    have w_old: "reg_writer_ok rst' cst' srcs d ed cd"
      if ne: "d \<noteq> dst" and hd': "rs_regs rst d = Some ed" and hc': "cl_regs cst d = Some cd" for d ed cd
    proof -
      from hreg_all hd' hc' have wok: "reg_writer_ok rst cst srcs d ed cd" by blast
      have cd_dj_f: "set (cre_qubits cd) \<inter> cl_free cst = {}" using hcl_regs hc' by blast
      have qs_dj_cd: "set qs \<inter> set (cre_qubits cd) = {}" using qsub_f cd_dj_f by blast
      from qsub_p htmp have qs_dj_tp: "set qs \<inter> set (cl_tmp cst) = {}" by auto
      have no_dst: "(dst, ep) \<notin> set (cre_writers cd)" for ep
      proof (rule notI)
        have w_eq: "cre_writers cd = re_writers ed" using hreg_all hd' hc' by blast
        assume hmem: "(dst, ep) \<in> set (cre_writers cd)"
        then have hmem': "(dst, ep) \<in> set (re_writers ed)" using w_eq by simp
        from hepoch hd' hmem' have "dst \<in> dom (rs_regs rst) \<union> rs_released rst" by blast
        then show False using fr by (auto simp: reg_fresh_def domIff)
      qed
      have wi_eq: "cl_writers_intact (cl_regs cst') (cre_writers cd) = cl_writers_intact (cl_regs cst) (cre_writers cd)"
        using cst'_eq fr_c no_dst
        by (auto simp: cl_writers_intact_def cl_fresh_def split: if_splits)
      have rd_eq: "writer_rd_set cst' cd = writer_rd_set cst cd"
      proof -
        have h_eq: "\<And>inp ep. (inp, ep) \<in> set (cre_writers cd) \<Longrightarrow> cl_regs cst' inp = cl_regs cst inp"
          using cst'_eq no_dst by (auto split: if_splits)
        have c_eq: "cl_carry cst' = cl_carry cst" using cst'_eq by simp
        show ?thesis
          unfolding writer_rd_set_def c_eq
          by (rule arg_cong[where f="(\<union>) {cl_carry cst}"], rule SUP_cong[OF refl])
             (use h_eq in \<open>auto split: prod.splits\<close>)
      qed
      have wr_n_qs: "q \<notin> set qs" if hq: "q \<in> writer_rd_set cst cd" for q
      proof -
        from hq have "q = cl_carry cst \<or> (\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei))"
          by (auto simp: writer_rd_set_def split: option.splits)
        then show ?thesis
        proof
          assume "q = cl_carry cst"
          then show ?thesis using qsub_p hcarry by auto
        next
          assume "\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei)"
          then obtain a b ei where hei: "cl_regs cst a = Some ei" and qei: "q \<in> set (cre_qubits ei)" by blast
          have "set (cre_qubits ei) \<inter> cl_free cst = {}" using hcl_regs hei by blast
          then show ?thesis using qsub_f qei by blast
        qed
      qed
      have agree_ek: "encode_ket rst' cst' srcs u q = encode_ket rst cst srcs u q"
        if hu: "u \<in> src_dom srcs (live_srcs rst srcs)"
        and hq: "q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst))" for u q
      proof -
        have "q \<notin> set qs" using hq wr_n_qs qs_dj_cd qs_dj_tp by auto
        then show ?thesis using ek'_eq[OF hu] by (simp add: set_bits_int_outside)
      qed
      show ?thesis
      proof (cases "cre_prepared cd")
        case False
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          with wok wi_eq False have fr_cd: "gates_rev_frame_on (cre_gates cd) (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))"
            and fwd_cd: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)) =
              ket (encode_ket rst cst srcs u)"
            by (simp_all add: reg_writer_ok_def)
          have fwd': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0 q =
                        set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0 q"
              using agree_ek[OF hu0] by (auto intro!: set_bits_nat_cong_at)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u q
                            else set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0 q) =
                       encode_ket rst' cst' srcs u"
              by (intro ext) (use agree_ek[OF hu0] in \<open>auto simp: set_bits_nat_outside\<close>)
            show "apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)) =
                  ket (encode_ket rst' cst' srcs u)"
              using apply_gates_rev_frame_ket[OF fr_cd fwd_cd[rule_format, OF hu0] ag] res by simp
          qed
          show ?thesis using rw_ne False fr_cd fwd' rd_eq cst'_eq by (simp add: reg_writer_ok_def)
        qed
      next
        case True
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          with wok wi_eq True obtain s_d lo_d hi_d k_d tail_gs where
            hsd: "srcs s_d = Some (lo_d, hi_d, k_d, d)" and kd: "k_d \<le> cre_width cd" and
            gsd: "cre_gates cd = hadamard_low_gates (cre_qubits cd) k_d @ tail_gs" and
            fr_t: "gates_rev_frame_on tail_gs (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))" and
            fwd_t: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates tail_gs
                (ket (set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)
                                   (take k_d (cre_qubits cd)) (u s_d))) =
              ket (encode_ket rst cst srcs u)"
            by (auto simp: reg_writer_ok_def)
          have fwd_t': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates tail_gs
              (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)
                                 (take k_d (cre_qubits cd)) (u s_d))) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q =
                        set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q"
              using agree_ek[OF hu0] by (auto intro!: set_bits_nat_cong_at dest!: in_set_takeD)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u q
                            else set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q) =
                       encode_ket rst' cst' srcs u"
              by (intro ext) (use agree_ek[OF hu0] in \<open>auto simp: set_bits_nat_outside dest!: in_set_takeD\<close>)
            show "apply_gates tail_gs
                    (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)
                                       (take k_d (cre_qubits cd)) (u s_d))) =
                  ket (encode_ket rst' cst' srcs u)"
              using apply_gates_rev_frame_ket[OF fr_t fwd_t[rule_format, OF hu0] ag] res by simp
          qed
          show ?thesis
            using rw_ne True hsd kd gsd fr_t fwd_t' rd_eq cst'_eq
            by (simp add: reg_writer_ok_def) (blast intro: exI)
        qed
      qed
    qed
    have hepoch': "\<forall>ra era. rs_regs rst' ra = Some era \<longrightarrow>
      (\<forall>(inp, ep) \<in> set (re_writers era).
         inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
         (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei))"
    proof (intro allI impI ballI, clarify)
      fix ra era inp ep assume hra: "rs_regs rst' ra = Some era" and hmem: "(inp, ep) \<in> set (re_writers era)"
      show "inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
            (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei)"
      proof (cases "ra = dst")
        case True
        with hra hmem rst'_eq have h_pair: "(inp, ep) = (lhs, re_epoch el) \<or> (inp, ep) = (rhs, re_epoch er)"
          by auto
        have l_ne: "lhs \<noteq> dst" and r_ne: "rhs \<noteq> dst" using h_lhs h_rhs fr by (auto simp: reg_fresh_def)
        show ?thesis using h_pair h_lhs h_rhs l_ne r_ne rst'_eq by (auto simp: domIff split: if_splits)
      next
        case False
        with hra rst'_eq have old_ra: "rs_regs rst ra = Some era" by simp
        from hepoch old_ra hmem have dom_old: "inp \<in> dom (rs_regs rst) \<union> rs_released rst"
          and le_old: "\<forall>ei. rs_regs rst inp = Some ei \<longrightarrow> ep \<le> re_epoch ei" by blast+
        have ne_inp: "inp \<noteq> dst" using dom_old fr by (auto simp: reg_fresh_def domIff)
        show ?thesis using dom_old le_old ne_inp rst'_eq by (auto simp: domIff split: if_splits)
      qed
    qed
    have no_src: "srcs s = Some (lo, hi, k, dst) \<Longrightarrow> False" for s lo hi k
      using hsrcs fr by (force simp: reg_fresh_def domIff)
    have hsrcs': "\<forall>s lo hi k ra. srcs s = Some (lo, hi, k, ra) \<longrightarrow>
      lo < hi \<and> hi - lo = 2 ^ k \<and>
      rs_table rst' s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
      ra \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
      (\<forall>era. rs_regs rst' ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era) \<and>
      (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s)"
    proof (intro allI impI)
      fix s lo hi k ra assume hs: "srcs s = Some (lo, hi, k, ra)"
      have ne_ra: "ra \<noteq> dst" using hs no_src by blast
      from hsrcs hs show "lo < hi \<and> hi - lo = 2 ^ k \<and>
        rs_table rst' s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
        ra \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
        (\<forall>era. rs_regs rst' ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era) \<and>
        (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s)"
        using ne_ra rst'_eq by (auto simp: domIff)
    qed
    have hreg_all': "\<forall>ra era ca. rs_regs rst' ra = Some era \<longrightarrow> cl_regs cst' ra = Some ca \<longrightarrow>
      cre_qubits ca = re_qubits era \<and>
      cre_width ca = re_width era \<and>
      cre_epoch ca = re_epoch era \<and>
      cre_writers ca = re_writers era \<and>
      cre_prepared ca = re_prepared era \<and>
      cre_origins ca = re_origins era \<and>
      (re_prepared era \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, ra))) \<and>
      (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)) \<and>
      (\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)) \<and>
      (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
         re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)) \<and>
      reg_writer_ok rst' cst' srcs ra era ca"
    proof (intro allI impI)
      fix ra era ca assume hra: "rs_regs rst' ra = Some era" and hca: "cl_regs cst' ra = Some ca"
      show "cre_qubits ca = re_qubits era \<and> cre_width ca = re_width era \<and> cre_epoch ca = re_epoch era \<and>
            cre_writers ca = re_writers era \<and> cre_prepared ca = re_prepared era \<and> cre_origins ca = re_origins era \<and>
            (re_prepared era \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, ra))) \<and>
            (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)) \<and>
            (\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)) \<and>
            (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
               re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)) \<and>
            reg_writer_ok rst' cst' srcs ra era ca"
      proof (cases "ra = dst")
        case True
        with hra hca rst'_eq cst'_eq have era_eq: "era = RegEntry qs w (apply_int_binop bop w (re_val el) (re_val er))
          (re_is_rv el \<or> re_is_rv er) 0 [(lhs, re_epoch el), (rhs, re_epoch er)] False (re_origins el \<union> re_origins er)"
          and ca_eq: "ca = CircRegEntry qs w 0 [(lhs, cre_epoch cel), (rhs, cre_epoch cer)] False (cre_origins cel \<union> cre_origins cer) ?gs"
          by auto
        from hreg_all h_lhs hc_l have
          hvl: "\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val el \<omega> = Some z \<and> in_sbits (re_width el) z)"
          and hnrl: "\<not> re_is_rv el \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val el \<omega>1 = re_val el \<omega>2)"
          and hdl: "\<forall>u1 u2. (\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins el \<longrightarrow> u1 s = u2 s) \<longrightarrow>
                      re_val el (lift_outcome srcs u1) = re_val el (lift_outcome srcs u2)" by blast+
        from hreg_all h_rhs hc_r have
          hvr: "\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val er \<omega> = Some z \<and> in_sbits (re_width er) z)"
          and hnrr: "\<not> re_is_rv er \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val er \<omega>1 = re_val er \<omega>2)"
          and hdr: "\<forall>u1 u2. (\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins er \<longrightarrow> u1 s = u2 s) \<longrightarrow>
                      re_val er (lift_outcome srcs u1) = re_val er (lift_outcome srcs u2)" by blast+
        have val_ok: "\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)"
        proof (intro allI impI)
          fix \<omega> assume hv: "valid_outcome srcs \<omega>"
          from hvl hv obtain zl where "re_val el \<omega> = Some zl" by blast
          moreover from hvr hv obtain zr where "re_val er \<omega> = Some zr" by blast
          ultimately show "\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z"
            using era_eq smod_bits_in_sbits[OF w1] by (simp add: apply_int_binop_def)
        qed
        have nr_ok: "\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)"
        proof (intro impI allI)
          fix \<omega>1 \<omega>2 assume "\<not> re_is_rv era"
          with era_eq hnrl hnrr have "re_val el \<omega>1 = re_val el \<omega>2" and "re_val er \<omega>1 = re_val er \<omega>2" by auto
          then show "re_val era \<omega>1 = re_val era \<omega>2" using era_eq by (simp add: apply_int_binop_def)
        qed
        have dep_ok: "\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
          re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)"
        proof (intro allI impI)
          fix u1 u2 :: "nat \<Rightarrow> nat" assume ag: "\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s"
          have l_eq: "re_val el (lift_outcome srcs u1) = re_val el (lift_outcome srcs u2)"
            by (rule hdl[rule_format]) (use ag[rule_format] L_eq era_eq in simp)
          have r_eq: "re_val er (lift_outcome srcs u1) = re_val er (lift_outcome srcs u2)"
            by (rule hdr[rule_format]) (use ag[rule_format] L_eq era_eq in simp)
          show "re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)"
            using era_eq l_eq r_eq by (simp add: apply_int_binop_def)
        qed
        show ?thesis
          by (intro conjI val_ok nr_ok dep_ok)
             (use True era_eq ca_eq el_eq er_eq w_new in simp_all)
      next
        case False
        with hra hca rst'_eq cst'_eq have old_r: "rs_regs rst ra = Some era" and old_c: "cl_regs cst ra = Some ca" by auto
        from hreg_all old_r old_c show ?thesis using L_eq w_old[OF False old_r old_c] by simp
      qed
    qed
    have henc': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). encodes_ket rst' cst' srcs u (encode_ket rst' cst' srcs u)"
      using enc'_u ek'_eq L_eq by simp
    have "sim_inv rst' cst' srcs"
      unfolding sim_inv_def
      apply (intro conjI)
      apply (rule wfr')
      apply (rule wfc')
      apply (simp add: rst'_eq cst'_eq hpool)
      apply (simp add: rst'_eq cst'_eq hfree)
      apply (simp add: rst'_eq cst'_eq hrel)
      apply (simp add: rst'_eq cst'_eq hdom_r)
      apply (rule hcov')
      apply (simp add: rst'_eq hdom_s)
      apply (rule hsrcs')
      apply (rule hepoch')
      apply (rule hreg_all')
      apply (rule henc')
      apply (rule hinj')
      apply (rule state'_eq)
      done
    then show ?thesis using VRBinOp by (intro exI[where x=srcs]) simp
  next
    case (VRInplace iop target amount w)
    with hd obtain et ea where w1: "w \<ge> 1" and ne_ta: "target \<noteq> amount"
      and ht: "rs_regs rst target = Some et" and ha: "rs_regs rst amount = Some ea" and wt: "re_width et = w"
      and rst'_eq: "rst' = RegState (rs_pool rst) (rs_free rst)
                        ((rs_regs rst)(target \<mapsto> RegEntry (re_qubits et) w
                           (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea))
                           (re_is_rv et \<or> re_is_rv ea) (re_epoch et + 1)
                           ((amount, re_epoch ea) # re_writers et) (re_prepared et)
                           (re_origins et \<union> re_origins ea)))
                        (rs_released rst) (rs_table rst)"
      by (auto simp: denote_reg_op_def Let_def split: if_splits option.splits)
    from hl VRInplace hdom_r ht ha obtain cet cea where wle: "w \<le> length (cl_tmp cst)"
      and hct: "cl_regs cst target = Some cet" and hca: "cl_regs cst amount = Some cea" and wct: "cre_width cet = w"
      and cst'_eq: "cst' = CircLowerState (cl_pool cst) (cl_carry cst) (cl_tmp cst) (cl_total cst)
                        (cl_free cst)
                        ((cl_regs cst)(target \<mapsto> CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1)
                           ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet)
                           (cre_origins cet \<union> cre_origins cea)
                           (cre_gates cet @ inplace_gates iop (cre_qubits cet) (cre_qubits cea) (take w (cl_tmp cst)) (cl_carry cst))))
                        (cl_released cst)
                        (cl_gates cst @ inplace_gates iop (cre_qubits cet) (cre_qubits cea) (take w (cl_tmp cst)) (cl_carry cst))"
      by (auto simp: lower_reg_op_def Let_def split: if_splits option.splits)
    let ?tmp = "take w (cl_tmp cst)"
    let ?gs = "inplace_gates iop (cre_qubits cet) (cre_qubits cea) ?tmp (cl_carry cst)"
    have et_eq: "cre_qubits cet = re_qubits et" "cre_width cet = re_width et" "cre_epoch cet = re_epoch et"
                "cre_writers cet = re_writers et" "cre_prepared cet = re_prepared et" "cre_origins cet = re_origins et"
      and ea_eq: "cre_qubits cea = re_qubits ea" "cre_epoch cea = re_epoch ea" "cre_origins cea = re_origins ea"
      using sim_inv_reg_entry_eq[OF inv ht hct] sim_inv_reg_entry_eq[OF inv ha hca] by simp_all
    have dt_q: "distinct (cre_qubits cet)" and lt_q: "length (cre_qubits cet) = w"
      and t_ne: "cre_qubits cet \<noteq> []" and t_sub: "set (cre_qubits cet) \<subseteq> {..<cl_pool cst}"
      and da_q: "distinct (cre_qubits cea)" and a_ne: "cre_qubits cea \<noteq> []"
      using hcl_regs[rule_format, OF hct] hcl_regs[rule_format, OF hca] wct w1 by auto
    have ta_dj: "set (cre_qubits cea) \<inter> set (cre_qubits cet) = {}"
      using hcl_regs[rule_format, OF hca] hct ne_ta[symmetric] by (elim conjE) (erule allE, drule (1) mp, simp)
    have dt_sc: "distinct (cl_carry cst # cre_qubits cet @ ?tmp)" using scratch_dj[OF dt_q t_sub wle] .
    have lt_tmp: "length ?tmp = length (cre_qubits cet)" using tmp_take[OF wle] lt_q by simp
    have ea_dj_t: "set (cre_qubits cea) \<inter> set ?tmp = {}" and carry_na: "cl_carry cst \<notin> set (cre_qubits cea)"
      using reg_dj_tmp[OF hca wle] by auto
    have L_eq: "live_srcs rst' srcs = live_srcs rst srcs"
      using rst'_eq ht by (auto simp: live_srcs_def)
    have hcov': "\<forall>q < rs_pool rst'. q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
    proof (intro allI impI)
      fix q assume hq: "q < rs_pool rst'"
      have qlt: "q < rs_pool rst" using hq rst'_eq by simp
      from hcov[rule_format, OF qlt] show "q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
      proof
        assume "q \<in> rs_free rst" then show ?thesis using rst'_eq by simp
      next
        assume "\<exists>r' er'. rs_regs rst r' = Some er' \<and> q \<in> set (re_qubits er')"
        then obtain r' er' where hr': "rs_regs rst r' = Some er'" and qr': "q \<in> set (re_qubits er')" by blast
        show ?thesis using hr' qr' ht rst'_eq by (cases "r' = target") auto
      qed
    qed
    have inp_step:
      "apply_gates ?gs (ket b) =
       ket (set_bits_int b (cre_qubits cet) (eval_int_binop (reg_binop_of_inplace iop)
              (read_bits_int b (cre_qubits cet)) (read_bits_int b (cre_qubits cea))))"
      if bc: "\<not> b (cl_carry cst)" and bt: "\<forall>q \<in> set ?tmp. \<not> b q" for b
    proof (cases iop)
      case RIAdd
      show ?thesis
        using RIAdd apply_gates_add_signed_gates[OF a_ne t_ne lt_tmp dt_sc da_q carry_na ta_dj ea_dj_t bc bt]
        by (simp add: inplace_gates_def)
    next
      case RISub
      show ?thesis
        using RISub apply_gates_sub_signed_gates[OF a_ne t_ne lt_tmp dt_sc da_q carry_na ta_dj ea_dj_t bc bt]
        by (simp add: inplace_gates_def)
    qed
    let ?b_new = "\<lambda>u. set_bits_int (encode_ket rst cst srcs u) (cre_qubits cet)
                        (eval_int_binop (reg_binop_of_inplace iop)
                           (read_bits_int (encode_ket rst cst srcs u) (cre_qubits cet))
                           (read_bits_int (encode_ket rst cst srcs u) (cre_qubits cea)))"
    have enc'_u: "encodes_ket rst' cst' srcs u (?b_new u)"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" for u
    proof -
      have hb: "encodes_ket rst cst srcs u (encode_ket rst cst srcs u)" using henc_all hu by simp
      from hb ht obtain zt where hzt: "re_val et (lift_outcome srcs u) = Some zt"
        and rbt: "read_bits_int (encode_ket rst cst srcs u) (cre_qubits cet) = zt"
        unfolding encodes_ket_def et_eq(1) by blast
      from hb ha obtain za where hza: "re_val ea (lift_outcome srcs u) = Some za"
        and rba: "read_bits_int (encode_ket rst cst srcs u) (cre_qubits cea) = za"
        unfolding encodes_ket_def ea_eq(1) by blast
      have other_ok:
        "\<exists>z. re_val er' (lift_outcome srcs u) = Some z \<and> read_bits_int (?b_new u) (re_qubits er') = z"
        if ne: "r' \<noteq> target" and hr': "rs_regs rst r' = Some er'" for r' er'
      proof -
        from hdom_r hr' obtain ce' where hc': "cl_regs cst r' = Some ce'" by auto
        have "set (cre_qubits cet) \<inter> set (cre_qubits ce') = {}"
          using hcl_regs[rule_format, OF hct] hc' ne[symmetric] by (elim conjE) (erule allE, drule (1) mp, simp)
        then have disj: "set (cre_qubits cet) \<inter> set (re_qubits er') = {}"
          using sim_inv_reg_entry_eq(1)[OF inv hr' hc'] by simp
        from hb hr' obtain z where hz: "re_val er' (lift_outcome srcs u) = Some z"
          and hrb: "read_bits_int (encode_ket rst cst srcs u) (re_qubits er') = z"
          unfolding encodes_ket_def by blast
        have "read_bits_int (?b_new u) (re_qubits er') = z"
          by (rule trans[OF read_bits_int_cong hrb], rule ballI, rule set_bits_int_outside)
             (use disj in auto)
        then show ?thesis using hz by blast
      qed
      have out_ge: "\<forall>q \<ge> cl_total cst'. \<not> ?b_new u q"
      proof (intro allI impI)
        fix q assume hq: "q \<ge> cl_total cst'"
        have q_nq: "q \<notin> set (cre_qubits cet)" using hq t_sub htot cst'_eq by auto
        show "\<not> ?b_new u q" using hq hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      have out_free: "\<forall>q \<in> cl_free cst'. \<not> ?b_new u q"
      proof (intro ballI)
        fix q assume hq: "q \<in> cl_free cst'"
        have q_nq: "q \<notin> set (cre_qubits cet)" using hq hcl_regs[rule_format, OF hct] cst'_eq by auto
        show "\<not> ?b_new u q" using hq hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      have out_carry: "\<not> ?b_new u (cl_carry cst')"
      proof -
        have q_nq: "cl_carry cst \<notin> set (cre_qubits cet)" using t_sub hcarry by auto
        show ?thesis using hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      have out_tmp: "\<forall>q \<in> set (cl_tmp cst'). \<not> ?b_new u q"
      proof (intro ballI)
        fix q assume hq: "q \<in> set (cl_tmp cst')"
        have q_nq: "q \<notin> set (cre_qubits cet)" using hq t_sub htmp cst'_eq by auto
        show "\<not> ?b_new u q" using hq hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      show ?thesis
        unfolding encodes_ket_def
        using out_ge out_free out_carry out_tmp other_ok hzt hza rbt rba dt_q lt_q et_eq(1) rst'_eq cst'_eq
        by (intro conjI) (auto simp: apply_int_binop_def)
    qed
    have ek'_eq: "encode_ket rst' cst' srcs u = ?b_new u"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" for u
      by (subst encode_ket_def)
         (rule the_equality[where P="encodes_ket rst' cst' srcs u", OF enc'_u[OF hu]],
          rule encodes_ket_unique[OF wfc' _ _ _ _ hcov' _ enc'_u[OF hu]],
          use hpool hfree hdom_r hreg_all ht hct et_eq(1) rst'_eq cst'_eq in auto)
    have step_ket: "\<And>u. u \<in> src_dom srcs (live_srcs rst srcs) \<Longrightarrow>
      apply_gates ?gs (ket (encode_ket rst cst srcs u)) = ket (encode_ket rst' cst' srcs u)"
      using inp_step henc_all ek'_eq by (auto simp: encodes_ket_def dest!: in_set_takeD)
    have state'_eq: "apply_gates (cl_gates cst') (ket (\<lambda>_. False)) =
      (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
           (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). ket (encode_ket rst' cst' srcs u) b))"
      using cst'_eq state_eq L_eq
      apply (simp add: apply_gates_scale apply_gates_sum divide_inverse mult.commute)
      apply (intro ext)
      apply (simp add: step_ket)
      done
    have hinj': "inj_on (encode_ket rst' cst' srcs) (src_dom srcs (live_srcs rst' srcs))"
    proof (rule inj_onI)
      fix u1 u2 assume h1: "u1 \<in> src_dom srcs (live_srcs rst' srcs)"
        and h2: "u2 \<in> src_dom srcs (live_srcs rst' srcs)"
        and eq: "encode_ket rst' cst' srcs u1 = encode_ket rst' cst' srcs u2"
      have h10: "u1 \<in> src_dom srcs (live_srcs rst srcs)" and h20: "u2 \<in> src_dom srcs (live_srcs rst srcs)"
        using L_eq h1 h2 by simp_all
      have a_eq: "read_bits_int (encode_ket rst cst srcs u1) (cre_qubits cea) =
                  read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cea)"
      proof -
        have "read_bits_int (encode_ket rst' cst' srcs u1) (cre_qubits cea) =
              read_bits_int (encode_ket rst' cst' srcs u2) (cre_qubits cea)" using eq by simp
        moreover have "read_bits_int (encode_ket rst' cst' srcs u1) (cre_qubits cea) =
                       read_bits_int (encode_ket rst cst srcs u1) (cre_qubits cea)"
          by (rule read_bits_int_cong, rule ballI, subst ek'_eq[OF h10], rule set_bits_int_outside)
             (use ta_dj in auto)
        moreover have "read_bits_int (encode_ket rst' cst' srcs u2) (cre_qubits cea) =
                       read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cea)"
          by (rule read_bits_int_cong, rule ballI, subst ek'_eq[OF h20], rule set_bits_int_outside)
             (use ta_dj in auto)
        ultimately show ?thesis by simp
      qed
      have t_eq: "read_bits_int (encode_ket rst cst srcs u1) (cre_qubits cet) =
                  read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet)"
      proof -
        let ?v1 = "read_bits_int (encode_ket rst cst srcs u1) (cre_qubits cet)"
        let ?v2 = "read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet)"
        let ?va = "read_bits_int (encode_ket rst cst srcs u1) (cre_qubits cea)"
        have sm_eq: "smod_bits w (eval_int_binop (reg_binop_of_inplace iop) ?v1 ?va) =
                     smod_bits w (eval_int_binop (reg_binop_of_inplace iop) ?v2 ?va)"
        proof -
          have "read_bits_int (encode_ket rst' cst' srcs u1) (cre_qubits cet) =
                read_bits_int (encode_ket rst' cst' srcs u2) (cre_qubits cet)" using eq by simp
          then show ?thesis
            using ek'_eq[OF h10] ek'_eq[OF h20] a_eq dt_q lt_q by (simp add: read_bits_int_set_bits_int)
        qed
        have mod_eq: "eval_int_binop (reg_binop_of_inplace iop) ?v1 ?va mod 2 ^ w =
                      eval_int_binop (reg_binop_of_inplace iop) ?v2 ?va mod 2 ^ w"
          using smod_bits_add_left_mod[of w "eval_int_binop (reg_binop_of_inplace iop) ?v1 ?va" 0]
                smod_bits_add_left_mod[of w "eval_int_binop (reg_binop_of_inplace iop) ?v2 ?va" 0]
                sm_eq by simp
        have v_mod: "?v1 mod 2 ^ w = ?v2 mod 2 ^ w"
        proof (cases iop)
          case RIAdd
          have "?v1 mod 2 ^ w = ((?v1 + ?va) mod 2 ^ w - ?va) mod 2 ^ w" by (simp add: mod_diff_left_eq)
          also have "... = ((?v2 + ?va) mod 2 ^ w - ?va) mod 2 ^ w" using mod_eq RIAdd by simp
          also have "... = ?v2 mod 2 ^ w" by (simp add: mod_diff_left_eq)
          finally show ?thesis .
        next
          case RISub
          have "?v1 mod 2 ^ w = ((?v1 - ?va) mod 2 ^ w + ?va) mod 2 ^ w" by (simp add: mod_add_left_eq)
          also have "... = ((?v2 - ?va) mod 2 ^ w + ?va) mod 2 ^ w" using mod_eq RISub by simp
          also have "... = ?v2 mod 2 ^ w" by (simp add: mod_add_left_eq)
          finally show ?thesis .
        qed
        have v1_in: "in_sbits w ?v1" and v2_in: "in_sbits w ?v2"
          using read_bits_int_in_sbits[of "cre_qubits cet"] w1 lt_q by simp_all
        show ?thesis using v_mod v1_in v2_in by (metis in_sbits_smod_bits smod_bits_mod_eq)
      qed
      have "encode_ket rst cst srcs u1 = encode_ket rst cst srcs u2"
      proof (intro ext)
        fix q
        show "encode_ket rst cst srcs u1 q = encode_ket rst cst srcs u2 q"
        proof (cases "q \<in> set (cre_qubits cet)")
          case False
          then have "encode_ket rst' cst' srcs u1 q = encode_ket rst cst srcs u1 q"
            and "encode_ket rst' cst' srcs u2 q = encode_ket rst cst srcs u2 q"
            using ek'_eq[OF h10] ek'_eq[OF h20] by (simp_all add: set_bits_int_outside)
          then show ?thesis using eq by simp
        next
          case True
          have s1: "set_bits_int (encode_ket rst cst srcs u1) (cre_qubits cet) (read_bits_int (encode_ket rst cst srcs u1) (cre_qubits cet)) =
                    encode_ket rst cst srcs u1"
            and s2: "set_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet) (read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet)) =
                     encode_ket rst cst srcs u2"
            using w1 lt_q by (simp_all add: set_bits_int_read_bits_int)
          have "set_bits_int (encode_ket rst cst srcs u1) (cre_qubits cet) (read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet)) q =
                set_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet) (read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet)) q"
            unfolding set_bits_int_def by (rule set_bits_nat_cong_at[OF disjI1[OF True]])
          then show ?thesis using s1 s2 t_eq by metis
        qed
      qed
      then show "u1 = u2" using hinj h10 h20 by (auto simp: inj_on_def)
    qed
    have w_tgt: "reg_writer_ok rst' cst' srcs target
      (RegEntry (re_qubits et) w (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea))
         (re_is_rv et \<or> re_is_rv ea) (re_epoch et + 1) ((amount, re_epoch ea) # re_writers et) (re_prepared et)
         (re_origins et \<union> re_origins ea))
      (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet)
         (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs))"
    proof -
      from hreg_all ht hct have wok: "reg_writer_ok rst cst srcs target et cet" by blast
      have ni_t: "target \<notin> fst ` set ((amount, cre_epoch cea) # cre_writers cet)"
        using wok ne_ta by (auto simp: reg_writer_ok_def)
      have fr_gs: "gates_rev_frame_on ?gs
                     (writer_rd_set cst' (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs)))
                     (set (cre_qubits cet) \<union> set (cl_tmp cst'))"
      proof -
        have rd_sub_a: "set (cre_qubits cea) \<union> {cl_carry cst} \<subseteq>
                        writer_rd_set cst' (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs))"
          using cst'_eq hca ne_ta by (auto simp: writer_rd_set_def)
        have core: "gates_rev_frame_on ?gs (set (cre_qubits cea) \<union> {cl_carry cst}) (set (cre_qubits cet) \<union> set (cl_tmp cst))"
        proof (cases iop)
          case RIAdd
          show ?thesis using RIAdd tmp_take[OF wle]
            by (simp add: inplace_gates_def)
               (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_add_signed[OF a_ne t_ne lt_tmp dt_sc da_q carry_na ta_dj ea_dj_t]], auto)
        next
          case RISub
          show ?thesis using RISub tmp_take[OF wle]
            by (simp add: inplace_gates_def)
               (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_sub_signed[OF a_ne t_ne lt_tmp dt_sc da_q carry_na ta_dj ea_dj_t]], auto)
        qed
        show ?thesis
          by (rule gates_rev_frame_on_mono[OF core]) (use rd_sub_a cst'_eq in auto)
      qed
      have wi_imp: "cl_writers_intact (cl_regs cst') ((amount, cre_epoch cea) # cre_writers cet) \<Longrightarrow>
                    cl_writers_intact (cl_regs cst) (cre_writers cet)"
      proof -
        assume wi': "cl_writers_intact (cl_regs cst') ((amount, cre_epoch cea) # cre_writers cet)"
        show ?thesis
          unfolding cl_writers_intact_def
        proof (intro ballI)
          fix p assume hp: "p \<in> set (cre_writers cet)"
          obtain inp ep where pe: "p = (inp, ep)" by (cases p) auto
          have "inp \<noteq> target" using hp pe ni_t by (auto simp: image_iff)
          with wi' hp pe cst'_eq show "case p of (inp, ep) \<Rightarrow> \<exists>ei. cl_regs cst inp = Some ei \<and> cre_epoch ei = ep"
            by (auto simp: cl_writers_intact_def)
        qed
      qed
      have rd_sub: "writer_rd_set cst cet \<subseteq>
                    writer_rd_set cst' (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs))"
      proof
        fix q assume hq: "q \<in> writer_rd_set cst cet"
        then have "q = cl_carry cst \<or> (\<exists>a b ei. (a, b) \<in> set (cre_writers cet) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei))"
          by (auto simp: writer_rd_set_def split: option.splits)
        then show "q \<in> writer_rd_set cst' (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs))"
        proof
          assume "q = cl_carry cst"
          then show ?thesis using cst'_eq by (simp add: writer_rd_set_def)
        next
          assume "\<exists>a b ei. (a, b) \<in> set (cre_writers cet) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei)"
          then obtain a b ei where ab: "(a, b) \<in> set (cre_writers cet)" and hei: "cl_regs cst a = Some ei" and qei: "q \<in> set (cre_qubits ei)" by blast
          have "a \<noteq> target" using ab ni_t by (auto simp: image_iff)
          then have ha': "cl_regs cst' a = Some ei" using hei cst'_eq by simp
          show ?thesis
            unfolding writer_rd_set_def
            apply (simp only: circ_reg_entry.sel list.set UN_insert Un_iff insert_iff)
            apply (rule disjI2, rule disjI2, rule UN_I[OF ab])
            by (simp add: ha' qei)
        qed
      qed
      show ?thesis
      proof (cases "cre_prepared cet")
        case False
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "target \<notin> fst ` set (cre_writers (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs)))"
            using ni_t by simp
        next
          assume wi': "cl_writers_intact (cl_regs cst') (cre_writers (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs)))"
          then have wi': "cl_writers_intact (cl_regs cst') ((amount, cre_epoch cea) # cre_writers cet)" by simp
          have rw_ne: "target \<notin> fst ` set ((amount, cre_epoch cea) # cre_writers cet)" using ni_t .
          from wok wi_imp[OF wi'] False have fr_old: "gates_rev_frame_on (cre_gates cet) (writer_rd_set cst cet) (set (cre_qubits cet) \<union> set (cl_tmp cst))"
            and fwd_old: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates (cre_gates cet) (ket (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cet) 0)) =
              ket (encode_ket rst cst srcs u)"
            by (simp_all add: reg_writer_ok_def)
          have fr_old': "gates_rev_frame_on (cre_gates cet)
                           (writer_rd_set cst' (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs)))
                           (set (cre_qubits cet) \<union> set (cl_tmp cst'))"
            by (rule gates_rev_frame_on_mono[OF fr_old]) (use rd_sub cst'_eq in auto)
          have fr_all: "gates_rev_frame_on (cre_gates cet @ ?gs)
                          (writer_rd_set cst' (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs)))
                          (set (cre_qubits cet) \<union> set (cl_tmp cst'))"
            by (rule gates_rev_frame_on_append[OF fr_old' fr_gs])
          have fwd_all: "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates (cre_gates cet @ ?gs) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0)) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have b0_eq: "set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0 =
                         set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cet) 0"
              using ek'_eq[OF hu0] dt_q by (simp add: set_bits_int_def set_bits_nat_overwrite[OF dt_q])
            show "apply_gates (cre_gates cet @ ?gs) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0)) =
                  ket (encode_ket rst' cst' srcs u)" using b0_eq fwd_old[rule_format, OF hu0] step_ket[OF hu0] by simp
          qed
          show ?thesis using rw_ne False fr_all fwd_all by (simp add: reg_writer_ok_def)
        qed
      next
        case True
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "target \<notin> fst ` set (cre_writers (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs)))"
            using ni_t by simp
        next
          assume wi': "cl_writers_intact (cl_regs cst') (cre_writers (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs)))"
          then have wi': "cl_writers_intact (cl_regs cst') ((amount, cre_epoch cea) # cre_writers cet)" by simp
          have rw_ne: "target \<notin> fst ` set ((amount, cre_epoch cea) # cre_writers cet)" using ni_t .
          with wok wi_imp[OF wi'] True obtain s_t lo_t hi_t k_t tail_gs where
            hst: "srcs s_t = Some (lo_t, hi_t, k_t, target)" and kt: "k_t \<le> cre_width cet" and
            gst: "cre_gates cet = hadamard_low_gates (cre_qubits cet) k_t @ tail_gs" and
            fr_old: "gates_rev_frame_on tail_gs (writer_rd_set cst cet) (set (cre_qubits cet) \<union> set (cl_tmp cst))" and
            fwd_old: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates tail_gs
                (ket (set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cet) 0)
                                   (take k_t (cre_qubits cet)) (u s_t))) =
              ket (encode_ket rst cst srcs u)"
            by (auto simp: reg_writer_ok_def)
          have fr_old': "gates_rev_frame_on tail_gs
                           (writer_rd_set cst' (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs)))
                           (set (cre_qubits cet) \<union> set (cl_tmp cst'))"
            by (rule gates_rev_frame_on_mono[OF fr_old]) (use rd_sub cst'_eq in auto)
          have fr_all: "gates_rev_frame_on (tail_gs @ ?gs)
                          (writer_rd_set cst' (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs)))
                          (set (cre_qubits cet) \<union> set (cl_tmp cst'))"
            by (rule gates_rev_frame_on_append[OF fr_old' fr_gs])
          have fwd_all: "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates (tail_gs @ ?gs)
              (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0)
                                 (take k_t (cre_qubits cet)) (u s_t))) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have b0_eq: "set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0 =
                         set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cet) 0"
              using ek'_eq[OF hu0] dt_q by (simp add: set_bits_int_def set_bits_nat_overwrite[OF dt_q])
            show "apply_gates (tail_gs @ ?gs)
                    (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0)
                                       (take k_t (cre_qubits cet)) (u s_t))) =
                  ket (encode_ket rst' cst' srcs u)" using b0_eq fwd_old[rule_format, OF hu0] step_ket[OF hu0] by simp
          qed
          have ex_ok: "\<exists>s_r lo hi k tail_gs'.
            srcs s_r = Some (lo, hi, k, target) \<and> k \<le> w \<and>
            cre_gates cet @ ?gs = hadamard_low_gates (cre_qubits cet) k @ tail_gs' \<and>
            gates_rev_frame_on tail_gs'
              (writer_rd_set cst' (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet) (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs)))
              (set (cre_qubits cet) \<union> set (cl_tmp cst')) \<and>
            (\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
               apply_gates tail_gs'
                 (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0)
                                    (take k (cre_qubits cet)) (u s_r))) =
               ket (encode_ket rst' cst' srcs u))"
            by (rule exI[where x=s_t], rule exI[where x=lo_t], rule exI[where x=hi_t], rule exI[where x=k_t], rule exI[where x="tail_gs @ ?gs"])
               (use hst kt wct gst fr_all fwd_all in simp)
          show ?thesis using rw_ne True ex_ok by (simp add: reg_writer_ok_def)
        qed
      qed
    qed
    have w_old: "reg_writer_ok rst' cst' srcs d ed cd"
      if ne: "d \<noteq> target" and hd': "rs_regs rst d = Some ed" and hc': "cl_regs cst d = Some cd" for d ed cd
    proof -
      from hreg_all hd' hc' have wok: "reg_writer_ok rst cst srcs d ed cd" by blast
      have wi_imp: "cl_writers_intact (cl_regs cst') (cre_writers cd) \<Longrightarrow>
                    target \<notin> fst ` set (cre_writers cd) \<and> cl_writers_intact (cl_regs cst) (cre_writers cd)"
      proof -
        assume wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
        have nt: "target \<notin> fst ` set (cre_writers cd)"
        proof
          assume "target \<in> fst ` set (cre_writers cd)"
          then obtain ep where hp: "(target, ep) \<in> set (cre_writers cd)" by auto
          have ep_eq: "cre_epoch cet + 1 = ep"
            using bspec[OF wi'[unfolded cl_writers_intact_def] hp] cst'_eq by simp
          have hp': "(target, ep) \<in> set (re_writers ed)"
            using hp sim_inv_reg_entry_eq(4)[OF inv hd' hc'] by simp
          have ep_le: "ep \<le> re_epoch et"
            using hepoch[rule_format, OF hd' hp'] ht by simp
          show False using ep_eq ep_le sim_inv_reg_entry_eq(3)[OF inv ht hct] by simp
        qed
        moreover have wi0: "cl_writers_intact (cl_regs cst) (cre_writers cd)"
        proof (unfold cl_writers_intact_def, rule ballI)
          fix p assume hp: "p \<in> set (cre_writers cd)"
          obtain inp ep where pe: "p = (inp, ep)" by (cases p) auto
          have "inp \<noteq> target" using hp pe nt by (auto simp: image_iff)
          moreover from wi' hp have "case p of (inp, ep) \<Rightarrow> \<exists>ei. cl_regs cst' inp = Some ei \<and> cre_epoch ei = ep"
            unfolding cl_writers_intact_def by (rule bspec)
          ultimately show "case p of (inp, ep) \<Rightarrow> \<exists>ei. cl_regs cst inp = Some ei \<and> cre_epoch ei = ep"
            using pe cst'_eq by simp
        qed
        ultimately show ?thesis by simp
      qed
      show ?thesis
      proof (cases "cre_prepared cd")
        case False
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          with wi_imp have nt: "target \<notin> fst ` set (cre_writers cd)"
            and wi0: "cl_writers_intact (cl_regs cst) (cre_writers cd)" by blast+
          have rd_eq: "writer_rd_set cst' cd = writer_rd_set cst cd"
          proof -
            have h_eq: "\<And>inp ep. (inp, ep) \<in> set (cre_writers cd) \<Longrightarrow> cl_regs cst' inp = cl_regs cst inp"
              using cst'_eq nt by (auto simp: image_iff split: if_splits)
            have c_eq: "cl_carry cst' = cl_carry cst" using cst'_eq by simp
            show ?thesis
              unfolding writer_rd_set_def c_eq
              by (rule arg_cong[where f="(\<union>) {cl_carry cst}"], rule SUP_cong[OF refl])
                 (use h_eq in \<open>auto split: prod.splits\<close>)
          qed
          have t_dj_cd: "set (cre_qubits cet) \<inter> set (cre_qubits cd) = {}"
            using hcl_regs hct hc' ne by blast
          have t_dj_tp: "set (cre_qubits cet) \<inter> set (cl_tmp cst) = {}"
            using t_sub htmp by auto
          have t_dj_rd: "\<And>q. q \<in> writer_rd_set cst cd \<Longrightarrow> q \<notin> set (cre_qubits cet)"
          proof -
            fix q assume hq: "q \<in> writer_rd_set cst cd"
            then have "q = cl_carry cst \<or> (\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei))"
              by (auto simp: writer_rd_set_def split: option.splits)
            then show "q \<notin> set (cre_qubits cet)"
            proof
              assume "q = cl_carry cst"
              then show ?thesis using t_sub hcarry by auto
            next
              assume "\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei)"
              then obtain a b ei where ab: "(a, b) \<in> set (cre_writers cd)" and hei: "cl_regs cst a = Some ei" and qei: "q \<in> set (cre_qubits ei)" by blast
              have "target \<noteq> a" using ab nt by (auto simp: image_iff)
              then have "set (cre_qubits cet) \<inter> set (cre_qubits ei) = {}"
                using hcl_regs[rule_format, OF hct] hei by (elim conjE) (erule allE, drule (1) mp, simp)
              then show ?thesis using qei by blast
            qed
          qed
          have agree_ek: "encode_ket rst' cst' srcs u q = encode_ket rst cst srcs u q"
            if hu: "u \<in> src_dom srcs (live_srcs rst srcs)"
            and hq: "q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst))" for u q
          proof -
            have q_nt: "q \<notin> set (cre_qubits cet)" using hq t_dj_rd t_dj_cd t_dj_tp by auto
            show ?thesis using ek'_eq[OF hu] set_bits_int_outside[OF q_nt] by simp
          qed
          from wok wi0 False have fr_cd: "gates_rev_frame_on (cre_gates cd) (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))"
            and fwd_cd: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)) =
              ket (encode_ket rst cst srcs u)"
            by (simp_all add: reg_writer_ok_def)
          have fwd': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0 q =
                        set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0 q"
              using agree_ek[OF hu0] by (auto intro!: set_bits_nat_cong_at)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u q
                            else set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0 q) =
                       encode_ket rst' cst' srcs u"
              by (intro ext) (use agree_ek[OF hu0] in \<open>auto simp: set_bits_nat_outside\<close>)
            show "apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)) =
                  ket (encode_ket rst' cst' srcs u)"
              using apply_gates_rev_frame_ket[OF fr_cd fwd_cd[rule_format, OF hu0] ag] res by simp
          qed
          show ?thesis using rw_ne False fr_cd fwd' rd_eq cst'_eq by (simp add: reg_writer_ok_def)
        qed
      next
        case True
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          with wi_imp have nt: "target \<notin> fst ` set (cre_writers cd)"
            and wi0: "cl_writers_intact (cl_regs cst) (cre_writers cd)" by blast+
          have rd_eq: "writer_rd_set cst' cd = writer_rd_set cst cd"
          proof -
            have h_eq: "\<And>inp ep. (inp, ep) \<in> set (cre_writers cd) \<Longrightarrow> cl_regs cst' inp = cl_regs cst inp"
              using cst'_eq nt by (auto simp: image_iff split: if_splits)
            have c_eq: "cl_carry cst' = cl_carry cst" using cst'_eq by simp
            show ?thesis
              unfolding writer_rd_set_def c_eq
              by (rule arg_cong[where f="(\<union>) {cl_carry cst}"], rule SUP_cong[OF refl])
                 (use h_eq in \<open>auto split: prod.splits\<close>)
          qed
          have t_dj_cd: "set (cre_qubits cet) \<inter> set (cre_qubits cd) = {}"
            using hcl_regs hct hc' ne by blast
          have t_dj_tp: "set (cre_qubits cet) \<inter> set (cl_tmp cst) = {}"
            using t_sub htmp by auto
          have t_dj_rd: "\<And>q. q \<in> writer_rd_set cst cd \<Longrightarrow> q \<notin> set (cre_qubits cet)"
          proof -
            fix q assume hq: "q \<in> writer_rd_set cst cd"
            then have "q = cl_carry cst \<or> (\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei))"
              by (auto simp: writer_rd_set_def split: option.splits)
            then show "q \<notin> set (cre_qubits cet)"
            proof
              assume "q = cl_carry cst"
              then show ?thesis using t_sub hcarry by auto
            next
              assume "\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei)"
              then obtain a b ei where ab: "(a, b) \<in> set (cre_writers cd)" and hei: "cl_regs cst a = Some ei" and qei: "q \<in> set (cre_qubits ei)" by blast
              have "target \<noteq> a" using ab nt by (auto simp: image_iff)
              then have "set (cre_qubits cet) \<inter> set (cre_qubits ei) = {}"
                using hcl_regs[rule_format, OF hct] hei by (elim conjE) (erule allE, drule (1) mp, simp)
              then show ?thesis using qei by blast
            qed
          qed
          have agree_ek: "encode_ket rst' cst' srcs u q = encode_ket rst cst srcs u q"
            if hu: "u \<in> src_dom srcs (live_srcs rst srcs)"
            and hq: "q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst))" for u q
          proof -
            have q_nt: "q \<notin> set (cre_qubits cet)" using hq t_dj_rd t_dj_cd t_dj_tp by auto
            show ?thesis using ek'_eq[OF hu] set_bits_int_outside[OF q_nt] by simp
          qed
          with wok wi0 True obtain s_d lo_d hi_d k_d tail_gs where
            hsd: "srcs s_d = Some (lo_d, hi_d, k_d, d)" and kd: "k_d \<le> cre_width cd" and
            gsd: "cre_gates cd = hadamard_low_gates (cre_qubits cd) k_d @ tail_gs" and
            fr_t: "gates_rev_frame_on tail_gs (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))" and
            fwd_t: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates tail_gs
                (ket (set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)
                                   (take k_d (cre_qubits cd)) (u s_d))) =
              ket (encode_ket rst cst srcs u)"
            by (auto simp: reg_writer_ok_def)
          have fwd_t': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates tail_gs
              (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)
                                 (take k_d (cre_qubits cd)) (u s_d))) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q =
                        set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q"
              using agree_ek[OF hu0] by (auto intro!: set_bits_nat_cong_at dest!: in_set_takeD)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u q
                            else set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q) =
                       encode_ket rst' cst' srcs u"
              by (intro ext) (use agree_ek[OF hu0] in \<open>auto simp: set_bits_nat_outside dest!: in_set_takeD\<close>)
            show "apply_gates tail_gs
                    (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)
                                       (take k_d (cre_qubits cd)) (u s_d))) =
                  ket (encode_ket rst' cst' srcs u)"
              using apply_gates_rev_frame_ket[OF fr_t fwd_t[rule_format, OF hu0] ag] res by simp
          qed
          show ?thesis
            using rw_ne True hsd kd gsd fr_t fwd_t' rd_eq cst'_eq
            by (simp add: reg_writer_ok_def) (blast intro: exI)
        qed
      qed
    qed
    have hepoch': "\<forall>ra era. rs_regs rst' ra = Some era \<longrightarrow>
      (\<forall>(inp, ep) \<in> set (re_writers era).
         inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
         (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei))"
    proof (intro allI impI ballI, clarify)
      fix ra era inp ep assume hra: "rs_regs rst' ra = Some era" and hmem: "(inp, ep) \<in> set (re_writers era)"
      have dom_eq: "dom (rs_regs rst') = dom (rs_regs rst)" using rst'_eq ht by (auto simp: domIff)
      have rel_eq: "rs_released rst' = rs_released rst" using rst'_eq by simp
      have le_step: "ep \<le> re_epoch ei"
        if h_old: "\<forall>ei0. rs_regs rst inp = Some ei0 \<longrightarrow> ep \<le> re_epoch ei0"
        and h_ei: "rs_regs rst' inp = Some ei" for ei
        using h_old h_ei rst'_eq ht by (cases "inp = target") auto
      show "inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
            (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei)"
      proof (cases "ra = target")
        case True
        with hra hmem rst'_eq have h_mem': "(inp, ep) = (amount, re_epoch ea) \<or> (inp, ep) \<in> set (re_writers et)"
          by auto
        then show ?thesis
        proof
          assume "(inp, ep) = (amount, re_epoch ea)"
          with ha ne_ta rst'_eq show ?thesis by (auto simp: domIff)
        next
          assume "(inp, ep) \<in> set (re_writers et)"
          from hepoch ht this have dom_old: "inp \<in> dom (rs_regs rst) \<union> rs_released rst"
            and le_old: "\<forall>ei0. rs_regs rst inp = Some ei0 \<longrightarrow> ep \<le> re_epoch ei0" by blast+
          show ?thesis using dom_old dom_eq rel_eq le_step[OF le_old] by auto
        qed
      next
        case False
        with hra rst'_eq have old_ra: "rs_regs rst ra = Some era" by simp
        from hepoch old_ra hmem have dom_old: "inp \<in> dom (rs_regs rst) \<union> rs_released rst"
          and le_old: "\<forall>ei0. rs_regs rst inp = Some ei0 \<longrightarrow> ep \<le> re_epoch ei0" by blast+
        show ?thesis using dom_old dom_eq rel_eq le_step[OF le_old] by auto
      qed
    qed
    have hsrcs': "\<forall>s lo hi k ra. srcs s = Some (lo, hi, k, ra) \<longrightarrow>
      lo < hi \<and> hi - lo = 2 ^ k \<and>
      rs_table rst' s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
      ra \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
      (\<forall>era. rs_regs rst' ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era) \<and>
      (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s)"
    proof (intro allI impI)
      fix s lo hi k ra assume hs: "srcs s = Some (lo, hi, k, ra)"
      from hsrcs hs show "lo < hi \<and> hi - lo = 2 ^ k \<and>
        rs_table rst' s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
        ra \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
        (\<forall>era. rs_regs rst' ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era) \<and>
        (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s)"
        using ht rst'_eq by (cases "ra = target") (auto simp: domIff)
    qed
    have hreg_all': "\<forall>ra era ca. rs_regs rst' ra = Some era \<longrightarrow> cl_regs cst' ra = Some ca \<longrightarrow>
      cre_qubits ca = re_qubits era \<and>
      cre_width ca = re_width era \<and>
      cre_epoch ca = re_epoch era \<and>
      cre_writers ca = re_writers era \<and>
      cre_prepared ca = re_prepared era \<and>
      cre_origins ca = re_origins era \<and>
      (re_prepared era \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, ra))) \<and>
      (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)) \<and>
      (\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)) \<and>
      (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
         re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)) \<and>
      reg_writer_ok rst' cst' srcs ra era ca"
    proof (intro allI impI)
      fix ra era ca assume hra: "rs_regs rst' ra = Some era" and hca': "cl_regs cst' ra = Some ca"
      show "cre_qubits ca = re_qubits era \<and> cre_width ca = re_width era \<and> cre_epoch ca = re_epoch era \<and>
            cre_writers ca = re_writers era \<and> cre_prepared ca = re_prepared era \<and> cre_origins ca = re_origins era \<and>
            (re_prepared era \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, ra))) \<and>
            (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)) \<and>
            (\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)) \<and>
            (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
               re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)) \<and>
            reg_writer_ok rst' cst' srcs ra era ca"
      proof (cases "ra = target")
        case True
        with hra hca' rst'_eq cst'_eq have era_eq: "era = RegEntry (re_qubits et) w
          (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea))
          (re_is_rv et \<or> re_is_rv ea) (re_epoch et + 1) ((amount, re_epoch ea) # re_writers et)
          (re_prepared et) (re_origins et \<union> re_origins ea)"
          and ca_eq: "ca = CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1)
          ((amount, cre_epoch cea) # cre_writers cet) (cre_prepared cet)
          (cre_origins cet \<union> cre_origins cea) (cre_gates cet @ ?gs)" by auto
        from hreg_all ht hct have
          hpt: "re_prepared et \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, target))"
          and hvt: "\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val et \<omega> = Some z \<and> in_sbits (re_width et) z)"
          and hnrt: "\<not> re_is_rv et \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val et \<omega>1 = re_val et \<omega>2)"
          and hdt: "\<forall>u1 u2. (\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins et \<longrightarrow> u1 s = u2 s) \<longrightarrow>
                      re_val et (lift_outcome srcs u1) = re_val et (lift_outcome srcs u2)" by blast+
        from hreg_all ha hca have
          hva: "\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val ea \<omega> = Some z \<and> in_sbits (re_width ea) z)"
          and hnra: "\<not> re_is_rv ea \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val ea \<omega>1 = re_val ea \<omega>2)"
          and hda: "\<forall>u1 u2. (\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins ea \<longrightarrow> u1 s = u2 s) \<longrightarrow>
                      re_val ea (lift_outcome srcs u1) = re_val ea (lift_outcome srcs u2)" by blast+
        have val_ok: "\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)"
        proof (intro allI impI)
          fix \<omega> assume hv: "valid_outcome srcs \<omega>"
          from hvt hv obtain zt where "re_val et \<omega> = Some zt" by blast
          moreover from hva hv obtain za where "re_val ea \<omega> = Some za" by blast
          ultimately show "\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z"
            using era_eq smod_bits_in_sbits[OF w1] by (simp add: apply_int_binop_def)
        qed
        have nr_ok: "\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)"
        proof (intro impI allI)
          fix \<omega>1 \<omega>2 assume "\<not> re_is_rv era"
          with era_eq hnrt hnra have "re_val et \<omega>1 = re_val et \<omega>2" and "re_val ea \<omega>1 = re_val ea \<omega>2" by auto
          then show "re_val era \<omega>1 = re_val era \<omega>2" using era_eq by (simp add: apply_int_binop_def)
        qed
        have dep_ok: "\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
          re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)"
        proof (intro allI impI)
          fix u1 u2 :: "nat \<Rightarrow> nat" assume ag: "\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s"
          have t_eq: "re_val et (lift_outcome srcs u1) = re_val et (lift_outcome srcs u2)"
            by (rule hdt[rule_format]) (use ag[rule_format] L_eq era_eq in simp)
          have a_eq: "re_val ea (lift_outcome srcs u1) = re_val ea (lift_outcome srcs u2)"
            by (rule hda[rule_format]) (use ag[rule_format] L_eq era_eq in simp)
          show "re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)"
            using era_eq t_eq a_eq by (simp add: apply_int_binop_def)
        qed
        show ?thesis
          by (intro conjI val_ok nr_ok dep_ok)
             (use True era_eq ca_eq et_eq ea_eq hpt w_tgt in simp_all)
      next
        case False
        with hra hca' rst'_eq cst'_eq have old_r: "rs_regs rst ra = Some era" and old_c: "cl_regs cst ra = Some ca" by auto
        from hreg_all old_r old_c show ?thesis using L_eq w_old[OF False old_r old_c] by simp
      qed
    qed
    have henc': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). encodes_ket rst' cst' srcs u (encode_ket rst' cst' srcs u)"
      using enc'_u ek'_eq L_eq by simp
    have "sim_inv rst' cst' srcs"
      unfolding sim_inv_def
      apply (intro conjI)
      apply (rule wfr')
      apply (rule wfc')
      apply (simp add: rst'_eq cst'_eq hpool)
      apply (simp add: rst'_eq cst'_eq hfree)
      apply (simp add: rst'_eq cst'_eq hrel)
      apply (simp add: rst'_eq cst'_eq ht hct hdom_r)
      apply (rule hcov')
      apply (simp add: rst'_eq hdom_s)
      apply (rule hsrcs')
      apply (rule hepoch')
      apply (rule hreg_all')
      apply (rule henc')
      apply (rule hinj')
      apply (rule state'_eq)
      done
    then show ?thesis using VRInplace by (intro exI[where x=srcs]) simp
  next
    case (VRConstInplace iop target c w)
    with hd obtain et where w1: "w \<ge> 1" and ht: "rs_regs rst target = Some et" and wt: "re_width et = w"
      and rst'_eq: "rst' = RegState (rs_pool rst) (rs_free rst)
                        ((rs_regs rst)(target \<mapsto> RegEntry (re_qubits et) w
                           (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c))
                           (re_is_rv et) (re_epoch et + 1) (re_writers et) (re_prepared et) (re_origins et)))
                        (rs_released rst) (rs_table rst)"
      by (auto simp: denote_reg_op_def Let_def split: if_splits option.splits)
    from hl VRConstInplace hdom_r ht obtain cet where wle: "w \<le> length (cl_tmp cst)"
      and hct: "cl_regs cst target = Some cet" and wct: "cre_width cet = w"
      and cst'_eq: "cst' = CircLowerState (cl_pool cst) (cl_carry cst) (cl_tmp cst) (cl_total cst)
                        (cl_free cst)
                        ((cl_regs cst)(target \<mapsto> CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1)
                           (cre_writers cet) (cre_prepared cet) (cre_origins cet)
                           (cre_gates cet @ const_inplace_gates iop (cre_qubits cet) c (take w (cl_tmp cst)) (cl_carry cst))))
                        (cl_released cst)
                        (cl_gates cst @ const_inplace_gates iop (cre_qubits cet) c (take w (cl_tmp cst)) (cl_carry cst))"
      by (auto simp: lower_reg_op_def Let_def split: if_splits option.splits)
    let ?tmp = "take w (cl_tmp cst)"
    let ?gs = "const_inplace_gates iop (cre_qubits cet) c ?tmp (cl_carry cst)"
    have et_eq: "cre_qubits cet = re_qubits et" "cre_width cet = re_width et" "cre_epoch cet = re_epoch et"
                "cre_writers cet = re_writers et" "cre_prepared cet = re_prepared et" "cre_origins cet = re_origins et"
      using sim_inv_reg_entry_eq[OF inv ht hct] by simp_all
    have dt_q: "distinct (cre_qubits cet)" and lt_q: "length (cre_qubits cet) = w"
      and t_ne: "cre_qubits cet \<noteq> []" and t_sub: "set (cre_qubits cet) \<subseteq> {..<cl_pool cst}"
      using hcl_regs[rule_format, OF hct] wct w1 by auto
    have dt_sc: "distinct (cl_carry cst # cre_qubits cet @ ?tmp)" using scratch_dj[OF dt_q t_sub wle] .
    have lt_tmp: "length ?tmp = length (cre_qubits cet)" using tmp_take[OF wle] lt_q by simp
    have L_eq: "live_srcs rst' srcs = live_srcs rst srcs"
      using rst'_eq ht by (auto simp: live_srcs_def)
    have hcov': "\<forall>q < rs_pool rst'. q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
    proof (intro allI impI)
      fix q assume hq: "q < rs_pool rst'"
      have qlt: "q < rs_pool rst" using hq rst'_eq by simp
      from hcov[rule_format, OF qlt] show "q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
      proof
        assume "q \<in> rs_free rst" then show ?thesis using rst'_eq by simp
      next
        assume "\<exists>r' er'. rs_regs rst r' = Some er' \<and> q \<in> set (re_qubits er')"
        then obtain r' er' where hr': "rs_regs rst r' = Some er'" and qr': "q \<in> set (re_qubits er')" by blast
        show ?thesis using hr' qr' ht rst'_eq by (cases "r' = target") auto
      qed
    qed
    have cinp_step: "\<And>b. \<not> b (cl_carry cst) \<Longrightarrow> (\<forall>q \<in> set ?tmp. \<not> b q) \<Longrightarrow>
      apply_gates ?gs (ket b) =
      ket (set_bits_int b (cre_qubits cet) (eval_int_binop (reg_binop_of_inplace iop) (read_bits_int b (cre_qubits cet)) c))"
      using apply_gates_add_const_gates[OF t_ne lt_tmp dt_sc]
            apply_gates_add_const_gates_rev[OF t_ne lt_tmp dt_sc]
      by (cases iop) (simp_all add: const_inplace_gates_def)
    let ?b_new = "\<lambda>u. set_bits_int (encode_ket rst cst srcs u) (cre_qubits cet)
                        (eval_int_binop (reg_binop_of_inplace iop)
                           (read_bits_int (encode_ket rst cst srcs u) (cre_qubits cet)) c)"
    have enc'_u: "encodes_ket rst' cst' srcs u (?b_new u)"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" for u
    proof -
      have hb: "encodes_ket rst cst srcs u (encode_ket rst cst srcs u)" using henc_all hu by simp
      from hb ht obtain zt where hzt: "re_val et (lift_outcome srcs u) = Some zt"
        and rbt: "read_bits_int (encode_ket rst cst srcs u) (cre_qubits cet) = zt"
        unfolding encodes_ket_def et_eq(1) by blast
      have other_ok:
        "\<exists>z. re_val er' (lift_outcome srcs u) = Some z \<and> read_bits_int (?b_new u) (re_qubits er') = z"
        if ne: "r' \<noteq> target" and hr': "rs_regs rst r' = Some er'" for r' er'
      proof -
        from hdom_r hr' obtain ce' where hc': "cl_regs cst r' = Some ce'" by auto
        have "set (cre_qubits cet) \<inter> set (cre_qubits ce') = {}"
          using hcl_regs[rule_format, OF hct] hc' ne[symmetric] by (elim conjE) (erule allE, drule (1) mp, simp)
        then have disj: "set (cre_qubits cet) \<inter> set (re_qubits er') = {}"
          using sim_inv_reg_entry_eq(1)[OF inv hr' hc'] by simp
        from hb hr' obtain z where hz: "re_val er' (lift_outcome srcs u) = Some z"
          and hrb: "read_bits_int (encode_ket rst cst srcs u) (re_qubits er') = z"
          unfolding encodes_ket_def by blast
        have "read_bits_int (?b_new u) (re_qubits er') = z"
          by (rule trans[OF read_bits_int_cong hrb], rule ballI, rule set_bits_int_outside)
             (use disj in auto)
        then show ?thesis using hz by blast
      qed
      have out_ge: "\<forall>q \<ge> cl_total cst'. \<not> ?b_new u q"
      proof (intro allI impI)
        fix q assume hq: "q \<ge> cl_total cst'"
        have q_nq: "q \<notin> set (cre_qubits cet)" using hq t_sub htot cst'_eq by auto
        show "\<not> ?b_new u q" using hq hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      have out_free: "\<forall>q \<in> cl_free cst'. \<not> ?b_new u q"
      proof (intro ballI)
        fix q assume hq: "q \<in> cl_free cst'"
        have q_nq: "q \<notin> set (cre_qubits cet)" using hq hcl_regs[rule_format, OF hct] cst'_eq by auto
        show "\<not> ?b_new u q" using hq hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      have out_carry: "\<not> ?b_new u (cl_carry cst')"
      proof -
        have q_nq: "cl_carry cst \<notin> set (cre_qubits cet)" using t_sub hcarry by auto
        show ?thesis using hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      have out_tmp: "\<forall>q \<in> set (cl_tmp cst'). \<not> ?b_new u q"
      proof (intro ballI)
        fix q assume hq: "q \<in> set (cl_tmp cst')"
        have q_nq: "q \<notin> set (cre_qubits cet)" using hq t_sub htmp cst'_eq by auto
        show "\<not> ?b_new u q" using hq hb cst'_eq set_bits_int_outside[OF q_nq] by (auto simp: encodes_ket_def)
      qed
      show ?thesis
        unfolding encodes_ket_def
        using out_ge out_free out_carry out_tmp other_ok hzt rbt dt_q lt_q et_eq(1) rst'_eq cst'_eq
        by (intro conjI) (auto simp: apply_int_binop_def)
    qed
    have ek'_eq: "encode_ket rst' cst' srcs u = ?b_new u"
      if hu: "u \<in> src_dom srcs (live_srcs rst srcs)" for u
      by (subst encode_ket_def)
         (rule the_equality[where P="encodes_ket rst' cst' srcs u", OF enc'_u[OF hu]],
          rule encodes_ket_unique[OF wfc' _ _ _ _ hcov' _ enc'_u[OF hu]],
          use hpool hfree hdom_r hreg_all ht hct et_eq(1) rst'_eq cst'_eq in auto)
    have step_ket: "\<And>u. u \<in> src_dom srcs (live_srcs rst srcs) \<Longrightarrow>
      apply_gates ?gs (ket (encode_ket rst cst srcs u)) = ket (encode_ket rst' cst' srcs u)"
      using cinp_step henc_all ek'_eq by (auto simp: encodes_ket_def dest!: in_set_takeD)
    have state'_eq: "apply_gates (cl_gates cst') (ket (\<lambda>_. False)) =
      (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
           (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). ket (encode_ket rst' cst' srcs u) b))"
      using cst'_eq state_eq L_eq
      apply (simp add: apply_gates_scale apply_gates_sum divide_inverse mult.commute)
      apply (intro ext)
      apply (simp add: step_ket)
      done
    have hinj': "inj_on (encode_ket rst' cst' srcs) (src_dom srcs (live_srcs rst' srcs))"
    proof (rule inj_onI)
      fix u1 u2 assume h1: "u1 \<in> src_dom srcs (live_srcs rst' srcs)"
        and h2: "u2 \<in> src_dom srcs (live_srcs rst' srcs)"
        and eq: "encode_ket rst' cst' srcs u1 = encode_ket rst' cst' srcs u2"
      have h10: "u1 \<in> src_dom srcs (live_srcs rst srcs)" and h20: "u2 \<in> src_dom srcs (live_srcs rst srcs)"
        using L_eq h1 h2 by simp_all
      have t_eq: "read_bits_int (encode_ket rst cst srcs u1) (cre_qubits cet) =
                  read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet)"
      proof -
        let ?v1 = "read_bits_int (encode_ket rst cst srcs u1) (cre_qubits cet)"
        let ?v2 = "read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet)"
        have sm_eq: "smod_bits w (eval_int_binop (reg_binop_of_inplace iop) ?v1 c) =
                     smod_bits w (eval_int_binop (reg_binop_of_inplace iop) ?v2 c)"
        proof -
          have "read_bits_int (encode_ket rst' cst' srcs u1) (cre_qubits cet) =
                read_bits_int (encode_ket rst' cst' srcs u2) (cre_qubits cet)" using eq by simp
          then show ?thesis
            using ek'_eq[OF h10] ek'_eq[OF h20] dt_q lt_q by (simp add: read_bits_int_set_bits_int)
        qed
        have mod_eq: "eval_int_binop (reg_binop_of_inplace iop) ?v1 c mod 2 ^ w =
                      eval_int_binop (reg_binop_of_inplace iop) ?v2 c mod 2 ^ w"
          using smod_bits_add_left_mod[of w "eval_int_binop (reg_binop_of_inplace iop) ?v1 c" 0]
                smod_bits_add_left_mod[of w "eval_int_binop (reg_binop_of_inplace iop) ?v2 c" 0]
                sm_eq by simp
        have v_mod: "?v1 mod 2 ^ w = ?v2 mod 2 ^ w"
        proof (cases iop)
          case RIAdd
          have "?v1 mod 2 ^ w = ((?v1 + c) mod 2 ^ w - c) mod 2 ^ w" by (simp add: mod_diff_left_eq)
          also have "... = ((?v2 + c) mod 2 ^ w - c) mod 2 ^ w" using mod_eq RIAdd by simp
          also have "... = ?v2 mod 2 ^ w" by (simp add: mod_diff_left_eq)
          finally show ?thesis .
        next
          case RISub
          have "?v1 mod 2 ^ w = ((?v1 - c) mod 2 ^ w + c) mod 2 ^ w" by (simp add: mod_add_left_eq)
          also have "... = ((?v2 - c) mod 2 ^ w + c) mod 2 ^ w" using mod_eq RISub by simp
          also have "... = ?v2 mod 2 ^ w" by (simp add: mod_add_left_eq)
          finally show ?thesis .
        qed
        have v1_in: "in_sbits w ?v1" and v2_in: "in_sbits w ?v2"
          using read_bits_int_in_sbits[of "cre_qubits cet"] w1 lt_q by simp_all
        show ?thesis using v_mod v1_in v2_in by (metis in_sbits_smod_bits smod_bits_mod_eq)
      qed
      have "encode_ket rst cst srcs u1 = encode_ket rst cst srcs u2"
      proof (intro ext)
        fix q
        show "encode_ket rst cst srcs u1 q = encode_ket rst cst srcs u2 q"
        proof (cases "q \<in> set (cre_qubits cet)")
          case False
          then have "encode_ket rst' cst' srcs u1 q = encode_ket rst cst srcs u1 q"
            and "encode_ket rst' cst' srcs u2 q = encode_ket rst cst srcs u2 q"
            using ek'_eq[OF h10] ek'_eq[OF h20] by (simp_all add: set_bits_int_outside)
          then show ?thesis using eq by simp
        next
          case True
          have s1: "set_bits_int (encode_ket rst cst srcs u1) (cre_qubits cet) (read_bits_int (encode_ket rst cst srcs u1) (cre_qubits cet)) =
                    encode_ket rst cst srcs u1"
            and s2: "set_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet) (read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet)) =
                     encode_ket rst cst srcs u2"
            using w1 lt_q by (simp_all add: set_bits_int_read_bits_int)
          have "set_bits_int (encode_ket rst cst srcs u1) (cre_qubits cet) (read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet)) q =
                set_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet) (read_bits_int (encode_ket rst cst srcs u2) (cre_qubits cet)) q"
            unfolding set_bits_int_def by (rule set_bits_nat_cong_at[OF disjI1[OF True]])
          then show ?thesis using s1 s2 t_eq by metis
        qed
      qed
      then show "u1 = u2" using hinj h10 h20 by (auto simp: inj_on_def)
    qed
    have w_tgt: "reg_writer_ok rst' cst' srcs target
      (RegEntry (re_qubits et) w (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c))
         (re_is_rv et) (re_epoch et + 1) (re_writers et) (re_prepared et) (re_origins et))
      (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) (cre_writers cet) (cre_prepared cet) (cre_origins cet)
         (cre_gates cet @ ?gs))"
    proof -
      from hreg_all ht hct have wok: "reg_writer_ok rst cst srcs target et cet" by blast
      have ni_t: "target \<notin> fst ` set (cre_writers cet)" using wok by (simp add: reg_writer_ok_def)
      have rd_eq: "writer_rd_set cst' (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) (cre_writers cet) (cre_prepared cet) (cre_origins cet) (cre_gates cet @ ?gs)) =
                   writer_rd_set cst cet"
      proof -
        have h_eq: "\<And>inp ep. (inp, ep) \<in> set (cre_writers cet) \<Longrightarrow> cl_regs cst' inp = cl_regs cst inp"
          using cst'_eq ni_t by (auto simp: image_iff split: if_splits)
        have c_eq: "cl_carry cst' = cl_carry cst" using cst'_eq by simp
        show ?thesis
          unfolding writer_rd_set_def c_eq circ_reg_entry.sel
          by (rule arg_cong[where f="(\<union>) {cl_carry cst}"], rule SUP_cong[OF refl])
             (use h_eq in \<open>auto split: prod.splits\<close>)
      qed
      have wi_eq: "cl_writers_intact (cl_regs cst') (cre_writers cet) = cl_writers_intact (cl_regs cst) (cre_writers cet)"
      proof -
        have h_eq: "\<And>inp ep. (inp, ep) \<in> set (cre_writers cet) \<Longrightarrow> cl_regs cst' inp = cl_regs cst inp"
          using cst'_eq ni_t by (auto simp: image_iff split: if_splits)
        show ?thesis
          unfolding cl_writers_intact_def
          by (rule ball_cong[OF refl]) (use h_eq in \<open>auto split: prod.splits\<close>)
      qed
      have fr_gs: "gates_rev_frame_on ?gs (writer_rd_set cst cet) (set (cre_qubits cet) \<union> set (cl_tmp cst))"
      proof (cases iop)
        case RIAdd
        show ?thesis using RIAdd tmp_take[OF wle]
          by (simp add: const_inplace_gates_def)
             (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_add_const[OF t_ne lt_tmp dt_sc, of c]], auto simp: writer_rd_set_def)
      next
        case RISub
        show ?thesis using RISub tmp_take[OF wle]
          by (simp add: const_inplace_gates_def)
             (rule gates_rev_frame_on_mono[OF gates_rev_frame_on_add_const[OF t_ne lt_tmp dt_sc, of c]], auto simp: writer_rd_set_def)
      qed
      show ?thesis
      proof (cases "cre_prepared cet")
        case False
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "target \<notin> fst ` set (cre_writers (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) (cre_writers cet) (cre_prepared cet) (cre_origins cet) (cre_gates cet @ ?gs)))"
            using ni_t by simp
        next
          assume wi': "cl_writers_intact (cl_regs cst') (cre_writers (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) (cre_writers cet) (cre_prepared cet) (cre_origins cet) (cre_gates cet @ ?gs)))"
          then have wi': "cl_writers_intact (cl_regs cst') (cre_writers cet)" by simp
          have rw_ne: "target \<notin> fst ` set (cre_writers cet)" using ni_t .
          from wok wi' wi_eq False have fr_old: "gates_rev_frame_on (cre_gates cet) (writer_rd_set cst cet) (set (cre_qubits cet) \<union> set (cl_tmp cst))"
            and fwd_old: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates (cre_gates cet) (ket (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cet) 0)) =
              ket (encode_ket rst cst srcs u)"
            by (simp_all add: reg_writer_ok_def)
          have fwd_all: "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates (cre_gates cet @ ?gs) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0)) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have b0_eq: "set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0 =
                         set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cet) 0"
              using ek'_eq[OF hu0] dt_q by (simp add: set_bits_int_def set_bits_nat_overwrite[OF dt_q])
            show "apply_gates (cre_gates cet @ ?gs) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0)) =
                  ket (encode_ket rst' cst' srcs u)" using b0_eq fwd_old[rule_format, OF hu0] step_ket[OF hu0] by simp
          qed
          show ?thesis using rw_ne False gates_rev_frame_on_append[OF fr_old fr_gs] fwd_all rd_eq cst'_eq by (simp add: reg_writer_ok_def)
        qed
      next
        case True
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "target \<notin> fst ` set (cre_writers (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) (cre_writers cet) (cre_prepared cet) (cre_origins cet) (cre_gates cet @ ?gs)))"
            using ni_t by simp
        next
          assume wi': "cl_writers_intact (cl_regs cst') (cre_writers (CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1) (cre_writers cet) (cre_prepared cet) (cre_origins cet) (cre_gates cet @ ?gs)))"
          then have wi': "cl_writers_intact (cl_regs cst') (cre_writers cet)" by simp
          have rw_ne: "target \<notin> fst ` set (cre_writers cet)" using ni_t .
          with wok wi' wi_eq True obtain s_t lo_t hi_t k_t tail_gs where
            hst: "srcs s_t = Some (lo_t, hi_t, k_t, target)" and kt: "k_t \<le> cre_width cet" and
            gst: "cre_gates cet = hadamard_low_gates (cre_qubits cet) k_t @ tail_gs" and
            fr_old: "gates_rev_frame_on tail_gs (writer_rd_set cst cet) (set (cre_qubits cet) \<union> set (cl_tmp cst))" and
            fwd_old: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates tail_gs
                (ket (set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cet) 0)
                                   (take k_t (cre_qubits cet)) (u s_t))) =
              ket (encode_ket rst cst srcs u)"
            by (auto simp: reg_writer_ok_def)
          have fwd_all: "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates (tail_gs @ ?gs)
              (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0)
                                 (take k_t (cre_qubits cet)) (u s_t))) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have b0_eq: "set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0 =
                         set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cet) 0"
              using ek'_eq[OF hu0] dt_q by (simp add: set_bits_int_def set_bits_nat_overwrite[OF dt_q])
            show "apply_gates (tail_gs @ ?gs)
                    (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0)
                                       (take k_t (cre_qubits cet)) (u s_t))) =
                  ket (encode_ket rst' cst' srcs u)" using b0_eq fwd_old[rule_format, OF hu0] step_ket[OF hu0] by simp
          qed
          have ex_ok: "\<exists>s_r lo hi k tail_gs'.
            srcs s_r = Some (lo, hi, k, target) \<and> k \<le> w \<and>
            cre_gates cet @ ?gs = hadamard_low_gates (cre_qubits cet) k @ tail_gs' \<and>
            gates_rev_frame_on tail_gs' (writer_rd_set cst cet) (set (cre_qubits cet) \<union> set (cl_tmp cst)) \<and>
            (\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
               apply_gates tail_gs'
                 (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cet) 0)
                                    (take k (cre_qubits cet)) (u s_r))) =
               ket (encode_ket rst' cst' srcs u))"
            by (rule exI[where x=s_t], rule exI[where x=lo_t], rule exI[where x=hi_t], rule exI[where x=k_t], rule exI[where x="tail_gs @ ?gs"])
               (use hst kt wct gst gates_rev_frame_on_append[OF fr_old fr_gs] fwd_all in simp)
          show ?thesis using rw_ne True ex_ok rd_eq cst'_eq by (simp add: reg_writer_ok_def)
        qed
      qed
    qed
    have w_old: "reg_writer_ok rst' cst' srcs d ed cd"
      if ne: "d \<noteq> target" and hd': "rs_regs rst d = Some ed" and hc': "cl_regs cst d = Some cd" for d ed cd
    proof -
      from hreg_all hd' hc' have wok: "reg_writer_ok rst cst srcs d ed cd" by blast
      have wi_imp: "cl_writers_intact (cl_regs cst') (cre_writers cd) \<Longrightarrow>
                    target \<notin> fst ` set (cre_writers cd) \<and> cl_writers_intact (cl_regs cst) (cre_writers cd)"
      proof -
        assume wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
        have nt: "target \<notin> fst ` set (cre_writers cd)"
        proof
          assume "target \<in> fst ` set (cre_writers cd)"
          then obtain ep where hp: "(target, ep) \<in> set (cre_writers cd)" by auto
          have ep_eq: "cre_epoch cet + 1 = ep"
            using bspec[OF wi'[unfolded cl_writers_intact_def] hp] cst'_eq by simp
          have hp': "(target, ep) \<in> set (re_writers ed)"
            using hp sim_inv_reg_entry_eq(4)[OF inv hd' hc'] by simp
          have ep_le: "ep \<le> re_epoch et"
            using hepoch[rule_format, OF hd' hp'] ht by simp
          show False using ep_eq ep_le sim_inv_reg_entry_eq(3)[OF inv ht hct] by simp
        qed
        moreover have wi0: "cl_writers_intact (cl_regs cst) (cre_writers cd)"
        proof (unfold cl_writers_intact_def, rule ballI)
          fix p assume hp: "p \<in> set (cre_writers cd)"
          obtain inp ep where pe: "p = (inp, ep)" by (cases p) auto
          have "inp \<noteq> target" using hp pe nt by (auto simp: image_iff)
          moreover from wi' hp have "case p of (inp, ep) \<Rightarrow> \<exists>ei. cl_regs cst' inp = Some ei \<and> cre_epoch ei = ep"
            unfolding cl_writers_intact_def by (rule bspec)
          ultimately show "case p of (inp, ep) \<Rightarrow> \<exists>ei. cl_regs cst inp = Some ei \<and> cre_epoch ei = ep"
            using pe cst'_eq by simp
        qed
        ultimately show ?thesis by simp
      qed
      show ?thesis
      proof (cases "cre_prepared cd")
        case False
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          with wi_imp have nt: "target \<notin> fst ` set (cre_writers cd)"
            and wi0: "cl_writers_intact (cl_regs cst) (cre_writers cd)" by blast+
          have rd_eq: "writer_rd_set cst' cd = writer_rd_set cst cd"
          proof -
            have h_eq: "\<And>inp ep. (inp, ep) \<in> set (cre_writers cd) \<Longrightarrow> cl_regs cst' inp = cl_regs cst inp"
              using cst'_eq nt by (auto simp: image_iff split: if_splits)
            have c_eq: "cl_carry cst' = cl_carry cst" using cst'_eq by simp
            show ?thesis
              unfolding writer_rd_set_def c_eq
              by (rule arg_cong[where f="(\<union>) {cl_carry cst}"], rule SUP_cong[OF refl])
                 (use h_eq in \<open>auto split: prod.splits\<close>)
          qed
          have t_dj_cd: "set (cre_qubits cet) \<inter> set (cre_qubits cd) = {}"
            using hcl_regs hct hc' ne by blast
          have t_dj_tp: "set (cre_qubits cet) \<inter> set (cl_tmp cst) = {}"
            using t_sub htmp by auto
          have t_dj_rd: "\<And>q. q \<in> writer_rd_set cst cd \<Longrightarrow> q \<notin> set (cre_qubits cet)"
          proof -
            fix q assume hq: "q \<in> writer_rd_set cst cd"
            then have "q = cl_carry cst \<or> (\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei))"
              by (auto simp: writer_rd_set_def split: option.splits)
            then show "q \<notin> set (cre_qubits cet)"
            proof
              assume "q = cl_carry cst"
              then show ?thesis using t_sub hcarry by auto
            next
              assume "\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei)"
              then obtain a b ei where ab: "(a, b) \<in> set (cre_writers cd)" and hei: "cl_regs cst a = Some ei" and qei: "q \<in> set (cre_qubits ei)" by blast
              have "target \<noteq> a" using ab nt by (auto simp: image_iff)
              then have "set (cre_qubits cet) \<inter> set (cre_qubits ei) = {}"
                using hcl_regs[rule_format, OF hct] hei by (elim conjE) (erule allE, drule (1) mp, simp)
              then show ?thesis using qei by blast
            qed
          qed
          have agree_ek: "encode_ket rst' cst' srcs u q = encode_ket rst cst srcs u q"
            if hu: "u \<in> src_dom srcs (live_srcs rst srcs)"
            and hq: "q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst))" for u q
          proof -
            have q_nt: "q \<notin> set (cre_qubits cet)" using hq t_dj_rd t_dj_cd t_dj_tp by auto
            show ?thesis using ek'_eq[OF hu] set_bits_int_outside[OF q_nt] by simp
          qed
          from wok wi0 False have fr_cd: "gates_rev_frame_on (cre_gates cd) (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))"
            and fwd_cd: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)) =
              ket (encode_ket rst cst srcs u)"
            by (simp_all add: reg_writer_ok_def)
          have fwd': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0 q =
                        set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0 q"
              using agree_ek[OF hu0] by (auto intro!: set_bits_nat_cong_at)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u q
                            else set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0 q) =
                       encode_ket rst' cst' srcs u"
              by (intro ext) (use agree_ek[OF hu0] in \<open>auto simp: set_bits_nat_outside\<close>)
            show "apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)) =
                  ket (encode_ket rst' cst' srcs u)"
              using apply_gates_rev_frame_ket[OF fr_cd fwd_cd[rule_format, OF hu0] ag] res by simp
          qed
          show ?thesis using rw_ne False fr_cd fwd' rd_eq cst'_eq by (simp add: reg_writer_ok_def)
        qed
      next
        case True
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          with wi_imp have nt: "target \<notin> fst ` set (cre_writers cd)"
            and wi0: "cl_writers_intact (cl_regs cst) (cre_writers cd)" by blast+
          have rd_eq: "writer_rd_set cst' cd = writer_rd_set cst cd"
          proof -
            have h_eq: "\<And>inp ep. (inp, ep) \<in> set (cre_writers cd) \<Longrightarrow> cl_regs cst' inp = cl_regs cst inp"
              using cst'_eq nt by (auto simp: image_iff split: if_splits)
            have c_eq: "cl_carry cst' = cl_carry cst" using cst'_eq by simp
            show ?thesis
              unfolding writer_rd_set_def c_eq
              by (rule arg_cong[where f="(\<union>) {cl_carry cst}"], rule SUP_cong[OF refl])
                 (use h_eq in \<open>auto split: prod.splits\<close>)
          qed
          have t_dj_cd: "set (cre_qubits cet) \<inter> set (cre_qubits cd) = {}"
            using hcl_regs hct hc' ne by blast
          have t_dj_tp: "set (cre_qubits cet) \<inter> set (cl_tmp cst) = {}"
            using t_sub htmp by auto
          have t_dj_rd: "\<And>q. q \<in> writer_rd_set cst cd \<Longrightarrow> q \<notin> set (cre_qubits cet)"
          proof -
            fix q assume hq: "q \<in> writer_rd_set cst cd"
            then have "q = cl_carry cst \<or> (\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei))"
              by (auto simp: writer_rd_set_def split: option.splits)
            then show "q \<notin> set (cre_qubits cet)"
            proof
              assume "q = cl_carry cst"
              then show ?thesis using t_sub hcarry by auto
            next
              assume "\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei)"
              then obtain a b ei where ab: "(a, b) \<in> set (cre_writers cd)" and hei: "cl_regs cst a = Some ei" and qei: "q \<in> set (cre_qubits ei)" by blast
              have "target \<noteq> a" using ab nt by (auto simp: image_iff)
              then have "set (cre_qubits cet) \<inter> set (cre_qubits ei) = {}"
                using hcl_regs[rule_format, OF hct] hei by (elim conjE) (erule allE, drule (1) mp, simp)
              then show ?thesis using qei by blast
            qed
          qed
          have agree_ek: "encode_ket rst' cst' srcs u q = encode_ket rst cst srcs u q"
            if hu: "u \<in> src_dom srcs (live_srcs rst srcs)"
            and hq: "q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst))" for u q
          proof -
            have q_nt: "q \<notin> set (cre_qubits cet)" using hq t_dj_rd t_dj_cd t_dj_tp by auto
            show ?thesis using ek'_eq[OF hu] set_bits_int_outside[OF q_nt] by simp
          qed
          with wok wi0 True obtain s_d lo_d hi_d k_d tail_gs where
            hsd: "srcs s_d = Some (lo_d, hi_d, k_d, d)" and kd: "k_d \<le> cre_width cd" and
            gsd: "cre_gates cd = hadamard_low_gates (cre_qubits cd) k_d @ tail_gs" and
            fr_t: "gates_rev_frame_on tail_gs (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))" and
            fwd_t: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates tail_gs
                (ket (set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)
                                   (take k_d (cre_qubits cd)) (u s_d))) =
              ket (encode_ket rst cst srcs u)"
            by (auto simp: reg_writer_ok_def)
          have fwd_t': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates tail_gs
              (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)
                                 (take k_d (cre_qubits cd)) (u s_d))) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have hu0: "u \<in> src_dom srcs (live_srcs rst srcs)" using L_eq hu by simp
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q =
                        set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q"
              using agree_ek[OF hu0] by (auto intro!: set_bits_nat_cong_at dest!: in_set_takeD)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u q
                            else set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q) =
                       encode_ket rst' cst' srcs u"
              by (intro ext) (use agree_ek[OF hu0] in \<open>auto simp: set_bits_nat_outside dest!: in_set_takeD\<close>)
            show "apply_gates tail_gs
                    (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)
                                       (take k_d (cre_qubits cd)) (u s_d))) =
                  ket (encode_ket rst' cst' srcs u)"
              using apply_gates_rev_frame_ket[OF fr_t fwd_t[rule_format, OF hu0] ag] res by simp
          qed
          show ?thesis
            using rw_ne True hsd kd gsd fr_t fwd_t' rd_eq cst'_eq
            by (simp add: reg_writer_ok_def) (blast intro: exI)
        qed
      qed
    qed
    have hepoch': "\<forall>ra era. rs_regs rst' ra = Some era \<longrightarrow>
      (\<forall>(inp, ep) \<in> set (re_writers era).
         inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
         (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei))"
    proof (intro allI impI ballI, clarify)
      fix ra era inp ep assume hra: "rs_regs rst' ra = Some era" and hmem: "(inp, ep) \<in> set (re_writers era)"
      have old_ok: "inp \<in> dom (rs_regs rst) \<union> rs_released rst \<and> (\<forall>ei0. rs_regs rst inp = Some ei0 \<longrightarrow> ep \<le> re_epoch ei0)"
      proof (cases "ra = target")
        case True
        with hra hmem rst'_eq have hmem': "(inp, ep) \<in> set (re_writers et)" by auto
        from hepoch[rule_format, OF ht hmem'] show ?thesis by simp
      next
        case False
        with hra rst'_eq have old_ra: "rs_regs rst ra = Some era" by simp
        from hepoch[rule_format, OF old_ra hmem] show ?thesis by simp
      qed
      have dom_eq: "dom (rs_regs rst') = dom (rs_regs rst)" using rst'_eq ht by (auto simp: domIff)
      show "inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
            (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei)"
        using old_ok dom_eq rst'_eq ht by (cases "inp = target") auto
    qed
    have hsrcs': "\<forall>s lo hi k ra. srcs s = Some (lo, hi, k, ra) \<longrightarrow>
      lo < hi \<and> hi - lo = 2 ^ k \<and>
      rs_table rst' s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
      ra \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
      (\<forall>era. rs_regs rst' ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era) \<and>
      (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s)"
    proof (intro allI impI)
      fix s lo hi k ra assume hs: "srcs s = Some (lo, hi, k, ra)"
      from hsrcs hs show "lo < hi \<and> hi - lo = 2 ^ k \<and>
        rs_table rst' s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
        ra \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
        (\<forall>era. rs_regs rst' ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era) \<and>
        (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s)"
        using ht rst'_eq by (cases "ra = target") (auto simp: domIff)
    qed
    have hreg_all': "\<forall>ra era ca. rs_regs rst' ra = Some era \<longrightarrow> cl_regs cst' ra = Some ca \<longrightarrow>
      cre_qubits ca = re_qubits era \<and>
      cre_width ca = re_width era \<and>
      cre_epoch ca = re_epoch era \<and>
      cre_writers ca = re_writers era \<and>
      cre_prepared ca = re_prepared era \<and>
      cre_origins ca = re_origins era \<and>
      (re_prepared era \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, ra))) \<and>
      (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)) \<and>
      (\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)) \<and>
      (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
         re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)) \<and>
      reg_writer_ok rst' cst' srcs ra era ca"
    proof (intro allI impI)
      fix ra era ca assume hra: "rs_regs rst' ra = Some era" and hca: "cl_regs cst' ra = Some ca"
      show "cre_qubits ca = re_qubits era \<and> cre_width ca = re_width era \<and> cre_epoch ca = re_epoch era \<and>
            cre_writers ca = re_writers era \<and> cre_prepared ca = re_prepared era \<and> cre_origins ca = re_origins era \<and>
            (re_prepared era \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, ra))) \<and>
            (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)) \<and>
            (\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)) \<and>
            (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
               re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)) \<and>
            reg_writer_ok rst' cst' srcs ra era ca"
      proof (cases "ra = target")
        case True
        with hra hca rst'_eq cst'_eq have era_eq: "era = RegEntry (re_qubits et) w
          (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c))
          (re_is_rv et) (re_epoch et + 1) (re_writers et) (re_prepared et) (re_origins et)"
          and ca_eq: "ca = CircRegEntry (cre_qubits cet) w (cre_epoch cet + 1)
          (cre_writers cet) (cre_prepared cet) (cre_origins cet) (cre_gates cet @ ?gs)" by auto
        from hreg_all ht hct have
          hpt: "re_prepared et \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, target))"
          and hvt: "\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val et \<omega> = Some z \<and> in_sbits (re_width et) z)"
          and hnrt: "\<not> re_is_rv et \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val et \<omega>1 = re_val et \<omega>2)"
          and hdt: "\<forall>u1 u2. (\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins et \<longrightarrow> u1 s = u2 s) \<longrightarrow>
                      re_val et (lift_outcome srcs u1) = re_val et (lift_outcome srcs u2)" by blast+
        have val_ok: "\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)"
        proof (intro allI impI)
          fix \<omega> assume hv: "valid_outcome srcs \<omega>"
          from hvt hv obtain zt where "re_val et \<omega> = Some zt" by blast
          then show "\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z"
            using era_eq smod_bits_in_sbits[OF w1] by (simp add: apply_int_binop_def)
        qed
        have nr_ok: "\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)"
        proof (intro impI allI)
          fix \<omega>1 \<omega>2 assume "\<not> re_is_rv era"
          with era_eq hnrt have "re_val et \<omega>1 = re_val et \<omega>2" by auto
          then show "re_val era \<omega>1 = re_val era \<omega>2" using era_eq by (simp add: apply_int_binop_def)
        qed
        have dep_ok: "\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
          re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)"
        proof (intro allI impI)
          fix u1 u2 :: "nat \<Rightarrow> nat" assume ag: "\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s"
          have t_eq: "re_val et (lift_outcome srcs u1) = re_val et (lift_outcome srcs u2)"
            by (rule hdt[rule_format]) (use ag[rule_format] L_eq era_eq in simp)
          show "re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)"
            using era_eq t_eq by (simp add: apply_int_binop_def)
        qed
        show ?thesis
          by (intro conjI val_ok nr_ok dep_ok)
             (use True era_eq ca_eq et_eq hpt w_tgt in simp_all)
      next
        case False
        with hra hca rst'_eq cst'_eq have old_r: "rs_regs rst ra = Some era" and old_c: "cl_regs cst ra = Some ca" by auto
        from hreg_all old_r old_c show ?thesis using L_eq w_old[OF False old_r old_c] by simp
      qed
    qed
    have henc': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). encodes_ket rst' cst' srcs u (encode_ket rst' cst' srcs u)"
      using enc'_u ek'_eq L_eq by simp
    have "sim_inv rst' cst' srcs"
      unfolding sim_inv_def
      apply (intro conjI)
      apply (rule wfr')
      apply (rule wfc')
      apply (simp add: rst'_eq cst'_eq hpool)
      apply (simp add: rst'_eq cst'_eq hfree)
      apply (simp add: rst'_eq cst'_eq hrel)
      apply (simp add: rst'_eq cst'_eq ht hct hdom_r)
      apply (rule hcov')
      apply (simp add: rst'_eq hdom_s)
      apply (rule hsrcs')
      apply (rule hepoch')
      apply (rule hreg_all')
      apply (rule henc')
      apply (rule hinj')
      apply (rule state'_eq)
      done
    then show ?thesis using VRConstInplace by (intro exI[where x=srcs]) simp
  next
    case (VRRelease r)
    with hd obtain er where hr: "rs_regs rst r = Some er" and rok_r: "reg_release_ok rst ret_reg r er"
      and rst'_eq: "rst' = RegState (rs_pool rst) (rs_free rst \<union> set (re_qubits er))
                        ((rs_regs rst)(r := None)) (insert r (rs_released rst)) (rs_table rst)"
      by (auto simp: denote_reg_op_def split: if_splits option.splits)
    from hl VRRelease hdom_r hr obtain ce where hce: "cl_regs cst r = Some ce"
      and rok: "cl_release_ok cst ret_reg r ce"
      and cst'_eq: "cst' = CircLowerState (cl_pool cst) (cl_carry cst) (cl_tmp cst) (cl_total cst)
                        (cl_free cst \<union> set (cre_qubits ce))
                        ((cl_regs cst)(r := None)) (insert r (cl_released cst))
                        (cl_gates cst @ rev_gate_list (cre_gates ce))"
      by (auto simp: lower_reg_op_def Let_def split: if_splits option.splits)
    from sim_inv_release_step[OF inv hr hce rok rst'_eq cst'_eq] have
      state'_eq': "apply_gates (rev_gate_list (cre_gates ce)) (apply_gates (cl_gates cst) (ket (\<lambda>_. False))) =
                   (\<lambda>b. (1 / complex_of_real (sqrt (real (card (src_dom srcs (live_srcs rst' srcs)))))) *
                        (\<Sum>u \<in> src_dom srcs (live_srcs rst' srcs). ket (encode_ket rst' cst' srcs u) b))"
      and henc': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). encodes_ket rst' cst' srcs u (encode_ket rst' cst' srcs u)"
      and hinj': "inj_on (encode_ket rst' cst' srcs) (src_dom srcs (live_srcs rst' srcs))"
      and hzero: "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs). \<forall>q \<in> set (cre_qubits ce). \<not> encode_ket rst' cst' srcs u q" .
    have hreg_eq: "cre_qubits ce = re_qubits er" "cre_prepared ce = re_prepared er"
      using sim_inv_reg_entry_eq[OF inv hr hce] by simp_all
    have hcov': "\<forall>q < rs_pool rst'. q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
    proof (intro allI impI)
      fix q assume hq: "q < rs_pool rst'"
      have qlt: "q < rs_pool rst" using hq rst'_eq by simp
      from hcov[rule_format, OF qlt] show "q \<in> rs_free rst' \<or> (\<exists>r' er'. rs_regs rst' r' = Some er' \<and> q \<in> set (re_qubits er'))"
      proof
        assume "q \<in> rs_free rst" then show ?thesis using rst'_eq by simp
      next
        assume "\<exists>r' er'. rs_regs rst r' = Some er' \<and> q \<in> set (re_qubits er')"
        then obtain r' er' where hr': "rs_regs rst r' = Some er'" and qr': "q \<in> set (re_qubits er')" by blast
        show ?thesis using hr' qr' hr rst'_eq by (cases "r' = r") auto
      qed
    qed
    have hdep': "\<And>d ed u1 u2. d \<noteq> r \<Longrightarrow> rs_regs rst d = Some ed \<Longrightarrow>
      (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins ed \<longrightarrow> u1 s = u2 s) \<Longrightarrow>
      re_val ed (lift_outcome srcs u1) = re_val ed (lift_outcome srcs u2)"
    proof -
      fix d ed and u1 u2 :: "nat \<Rightarrow> nat" assume ne: "d \<noteq> r" and hd': "rs_regs rst d = Some ed"
        and ag: "\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins ed \<longrightarrow> u1 s = u2 s"
      from hdom_r hd' obtain cd where hcd: "cl_regs cst d = Some cd" by auto
      have ag0: "\<forall>s \<in> live_srcs rst srcs. src_owner (the (srcs s)) \<in> re_origins ed \<longrightarrow> u1 s = u2 s"
      proof (intro ballI impI)
        fix s assume hs: "s \<in> live_srcs rst srcs" and ho: "src_owner (the (srcs s)) \<in> re_origins ed"
        from hs obtain lo hi k r' where sm: "srcs s = Some (lo, hi, k, r')" and lr': "r' \<in> dom (rs_regs rst)"
          by (auto simp: live_srcs_def domIff)
        have "r' \<noteq> r"
        proof
          assume "r' = r"
          with hsrcs[rule_format, OF sm] hr have prep: "re_prepared er" by simp
          with rok_r have "reg_no_live_dependents (rs_regs rst) r" by (simp add: reg_release_ok_def)
          with ne hd' have "r \<notin> re_origins ed" by (simp add: reg_no_live_dependents_def)
          with ho sm \<open>r' = r\<close> show False by (simp add: src_owner_def)
        qed
        then have "s \<in> live_srcs rst' srcs" using sm lr' rst'_eq by (auto simp: live_srcs_def domIff)
        with ag ho show "u1 s = u2 s" by simp
      qed
      from hreg_all[rule_format, OF hd' hcd] ag0
      show "re_val ed (lift_outcome srcs u1) = re_val ed (lift_outcome srcs u2)" by blast
    qed
    have w_old: "reg_writer_ok rst' cst' srcs d ed cd"
      if ne: "d \<noteq> r" and hd': "rs_regs rst d = Some ed" and hc': "cl_regs cst d = Some cd" for d ed cd
    proof -
      from hreg_all hd' hc' have wok: "reg_writer_ok rst cst srcs d ed cd" by blast
      have wi_imp: "cl_writers_intact (cl_regs cst') (cre_writers cd) \<Longrightarrow>
                    r \<notin> fst ` set (cre_writers cd) \<and> cl_writers_intact (cl_regs cst) (cre_writers cd)"
      proof -
        assume wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
        have nr: "r \<notin> fst ` set (cre_writers cd)"
        proof
          assume "r \<in> fst ` set (cre_writers cd)"
          then obtain ep where hp: "(r, ep) \<in> set (cre_writers cd)" by auto
          show False using bspec[OF wi'[unfolded cl_writers_intact_def] hp] cst'_eq by simp
        qed
        moreover have wi0: "cl_writers_intact (cl_regs cst) (cre_writers cd)"
        proof (unfold cl_writers_intact_def, rule ballI)
          fix p assume hp: "p \<in> set (cre_writers cd)"
          obtain inp ep where pe: "p = (inp, ep)" by (cases p) auto
          have "inp \<noteq> r" using hp pe nr by (auto simp: image_iff)
          moreover from wi' hp have "case p of (inp, ep) \<Rightarrow> \<exists>ei. cl_regs cst' inp = Some ei \<and> cre_epoch ei = ep"
            unfolding cl_writers_intact_def by (rule bspec)
          ultimately show "case p of (inp, ep) \<Rightarrow> \<exists>ei. cl_regs cst inp = Some ei \<and> cre_epoch ei = ep"
            using pe cst'_eq by simp
        qed
        ultimately show ?thesis by simp
      qed
      show ?thesis
      proof (cases "cre_prepared cd")
        case False
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          with wi_imp have nr: "r \<notin> fst ` set (cre_writers cd)"
            and wi0: "cl_writers_intact (cl_regs cst) (cre_writers cd)" by blast+
          have rd_eq: "writer_rd_set cst' cd = writer_rd_set cst cd"
          proof -
            have h_eq: "\<And>inp ep. (inp, ep) \<in> set (cre_writers cd) \<Longrightarrow> cl_regs cst' inp = cl_regs cst inp"
              using cst'_eq nr by (auto simp: image_iff split: if_splits)
            have c_eq: "cl_carry cst' = cl_carry cst" using cst'_eq by simp
            show ?thesis
              unfolding writer_rd_set_def c_eq
              by (rule arg_cong[where f="(\<union>) {cl_carry cst}"], rule SUP_cong[OF refl])
                 (use h_eq in \<open>auto split: prod.splits\<close>)
          qed
          from wok wi0 False have fr_cd: "gates_rev_frame_on (cre_gates cd) (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))"
            and fwd_cd: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)) =
              ket (encode_ket rst cst srcs u)"
            by (simp_all add: reg_writer_ok_def)
          have L_sub: "live_srcs rst' srcs \<subseteq> live_srcs rst srcs" using rst'_eq by (auto simp: live_srcs_def domIff)
          have fwd': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            have finL: "finite (live_srcs rst srcs)"
              using wfr hdom_s by (auto simp: wf_reg_state_def wf_table_def live_srcs_def intro: finite_subset)
            obtain u0 where hu0: "u0 \<in> src_dom srcs (live_srcs rst srcs)"
              and ext_u0: "\<forall>s \<in> live_srcs rst' srcs. u0 s = u s"
            proof (cases "re_prepared er")
              case False
              have Leq: "live_srcs rst' srcs = live_srcs rst srcs"
              proof (intro set_eqI iffI)
                fix s assume hs: "s \<in> live_srcs rst' srcs"
                then show "s \<in> live_srcs rst srcs" using rst'_eq by (auto simp: live_srcs_def domIff split: if_splits)
              next
                fix s assume hs: "s \<in> live_srcs rst srcs"
                then obtain lo hi k ra where sm: "srcs s = Some (lo, hi, k, ra)" and lra: "ra \<in> dom (rs_regs rst)"
                  by (auto simp: live_srcs_def domIff)
                have "ra \<noteq> r" using hsrcs[rule_format, OF sm] hr False by auto
                then show "s \<in> live_srcs rst' srcs" using sm lra rst'_eq by (auto simp: live_srcs_def domIff)
              qed
              show ?thesis using that[of u] hu Leq by simp
            next
              case True
              from hreg_all[rule_format, OF hr hce] True obtain s_r lo_r hi_r k_r where hsr: "srcs s_r = Some (lo_r, hi_r, k_r, r)"
                by blast
              have Leq: "live_srcs rst' srcs = live_srcs rst srcs - {s_r}"
              proof (intro set_eqI iffI)
                fix s assume hs: "s \<in> live_srcs rst' srcs"
                then obtain lo hi k ra where sm: "srcs s = Some (lo, hi, k, ra)" and lra: "ra \<in> dom (rs_regs rst')"
                  by (auto simp: live_srcs_def domIff)
                have "ra \<noteq> r" using lra rst'_eq by (auto simp: domIff)
                then have "s \<noteq> s_r" using sm hsr by auto
                moreover have "ra \<in> dom (rs_regs rst)" using lra rst'_eq by (auto simp: domIff split: if_splits)
                ultimately show "s \<in> live_srcs rst srcs - {s_r}" using sm by (auto simp: live_srcs_def domIff)
              next
                fix s assume hs: "s \<in> live_srcs rst srcs - {s_r}"
                then obtain lo hi k ra where sm: "srcs s = Some (lo, hi, k, ra)" and lra: "ra \<in> dom (rs_regs rst)" and nsr: "s \<noteq> s_r"
                  by (auto simp: live_srcs_def domIff)
                have "ra \<noteq> r" using hsrcs[rule_format, OF hsr] sm nsr by auto
                then show "s \<in> live_srcs rst' srcs" using sm lra rst'_eq by (auto simp: live_srcs_def domIff)
              qed
              have sr_live: "s_r \<in> live_srcs rst srcs" using hsr hr by (auto simp: live_srcs_def)
              have Leq_ins: "live_srcs rst srcs = insert s_r (live_srcs rst' srcs)" using Leq sr_live by blast
              have "u(s_r := 0) \<in> src_dom srcs (live_srcs rst srcs)"
                using hu hsr by (subst Leq_ins) (auto simp: src_dom_def PiE_def extensional_def)
              then show ?thesis using that[of "u(s_r := 0)"] Leq by auto
            qed
            have r_dj_cd: "set (cre_qubits ce) \<inter> set (cre_qubits cd) = {}"
              using hcl_regs[rule_format, OF hce] hc' ne[symmetric] by (elim conjE) (erule allE, drule (1) mp, simp)
            have r_dj_tp: "set (cre_qubits ce) \<inter> set (cl_tmp cst) = {}"
              using hcl_regs[rule_format, OF hce] htmp by auto
            have r_dj_rd: "\<And>q. q \<in> writer_rd_set cst cd \<Longrightarrow> q \<notin> set (cre_qubits ce)"
            proof -
              fix q assume hq: "q \<in> writer_rd_set cst cd"
              then have "q = cl_carry cst \<or> (\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei))"
                by (auto simp: writer_rd_set_def split: option.splits)
              then show "q \<notin> set (cre_qubits ce)"
              proof
                assume "q = cl_carry cst"
                then show ?thesis using hcl_regs[rule_format, OF hce] hcarry by auto
              next
                assume "\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei)"
                then obtain a b ei where ab: "(a, b) \<in> set (cre_writers cd)" and hei: "cl_regs cst a = Some ei" and qei: "q \<in> set (cre_qubits ei)" by blast
                have "r \<noteq> a" using ab nr by (auto simp: image_iff)
                then have "set (cre_qubits ce) \<inter> set (cre_qubits ei) = {}"
                  using hcl_regs[rule_format, OF hce] hei by (elim conjE) (erule allE, drule (1) mp, simp)
                then show ?thesis using qei by blast
              qed
            qed
            have b_eq_out: "set_bits_nat (encode_ket rst cst srcs u0) (cre_qubits ce) 0 = encode_ket rst' cst' srcs u"
            proof -
              let ?b0 = "set_bits_nat (encode_ket rst cst srcs u0) (cre_qubits ce) 0"
              have hb0: "encodes_ket rst cst srcs u0 (encode_ket rst cst srcs u0)" using henc_all hu0 by simp
              have out_ge: "\<forall>q \<ge> cl_total cst'. \<not> ?b0 q"
              proof (intro allI impI)
                fix q assume hq: "q \<ge> cl_total cst'"
                have q_nr: "q \<notin> set (cre_qubits ce)" using hq hcl_regs[rule_format, OF hce] htot cst'_eq by auto
                show "\<not> ?b0 q" using hq hb0 cst'_eq set_bits_nat_outside[OF q_nr] by (auto simp: encodes_ket_def)
              qed
              have out_free: "\<forall>q \<in> cl_free cst'. \<not> ?b0 q"
              proof (intro ballI)
                fix q assume hq: "q \<in> cl_free cst'"
                show "\<not> ?b0 q"
                proof (cases "q \<in> set (cre_qubits ce)")
                  case True
                  have qf: "\<forall>q \<in> set (cre_qubits ce). \<not> ?b0 q"
                  proof (intro ballI)
                    fix q' assume hq': "q' \<in> set (cre_qubits ce)"
                    then obtain i where hi: "i < length (cre_qubits ce)" and qi: "q' = cre_qubits ce ! i"
                      by (auto simp: in_set_conv_nth)
                    have dce: "distinct (cre_qubits ce)" using hcl_regs[rule_format, OF hce] by simp
                    show "\<not> ?b0 q'" using set_bits_nat_nth[OF dce hi, of "encode_ket rst cst srcs u0" 0] qi by (simp add: nat_bit_def)
                  qed
                  with True show ?thesis by simp
                next
                  case False
                  with hq cst'_eq hb0 set_bits_nat_outside[OF False] show ?thesis by (auto simp: encodes_ket_def)
                qed
              qed
              have out_carry: "\<not> ?b0 (cl_carry cst')"
              proof -
                have q_nr: "cl_carry cst \<notin> set (cre_qubits ce)" using hcl_regs[rule_format, OF hce] hcarry by auto
                show ?thesis using hb0 cst'_eq set_bits_nat_outside[OF q_nr] by (auto simp: encodes_ket_def)
              qed
              have out_tmp: "\<forall>q \<in> set (cl_tmp cst'). \<not> ?b0 q"
              proof (intro ballI)
                fix q assume hq: "q \<in> set (cl_tmp cst')"
                have q_nr: "q \<notin> set (cre_qubits ce)" using hq hcl_regs[rule_format, OF hce] htmp cst'_eq by auto
                show "\<not> ?b0 q" using hq hb0 cst'_eq set_bits_nat_outside[OF q_nr] by (auto simp: encodes_ket_def)
              qed
              have regs_ok: "\<forall>ra era. rs_regs rst' ra = Some era \<longrightarrow>
                (\<exists>z. re_val era (lift_outcome srcs u) = Some z \<and> read_bits_int ?b0 (re_qubits era) = z)"
              proof (intro allI impI)
                fix ra era assume hra: "rs_regs rst' ra = Some era"
                have nra: "ra \<noteq> r" and old_ra: "rs_regs rst ra = Some era" using hra rst'_eq by (auto split: if_splits)
                from hdom_r old_ra obtain ca where hca: "cl_regs cst ra = Some ca" by auto
                have dj_ra: "set (cre_qubits ce) \<inter> set (re_qubits era) = {}"
                  using hcl_regs[rule_format, OF hce] hca nra[symmetric] sim_inv_reg_entry_eq(1)[OF inv old_ra hca]
                  by (elim conjE) (erule allE, drule (1) mp, simp)
                from hb0 old_ra obtain z where hz: "re_val era (lift_outcome srcs u0) = Some z"
                  and hrb: "read_bits_int (encode_ket rst cst srcs u0) (re_qubits era) = z"
                  unfolding encodes_ket_def by blast
                have veq: "re_val era (lift_outcome srcs u) = Some z"
                  using hdep'[OF nra old_ra, of u u0] ext_u0 hz by simp
                have rbeq: "read_bits_int ?b0 (re_qubits era) = z"
                  by (rule trans[OF read_bits_int_cong hrb], rule ballI, rule set_bits_nat_outside)
                     (use dj_ra in auto)
                show "\<exists>z. re_val era (lift_outcome srcs u) = Some z \<and> read_bits_int ?b0 (re_qubits era) = z"
                  using veq rbeq by blast
              qed
              have enc0: "encodes_ket rst' cst' srcs u ?b0"
                unfolding encodes_ket_def by (intro conjI out_ge out_free out_carry out_tmp regs_ok)
              show ?thesis
                by (rule encodes_ket_unique[OF wfc' _ _ _ _ hcov' enc0])
                   (use henc' hu hpool hfree hdom_r hreg_all hreg_eq(1) rst'_eq cst'_eq in auto)
            qed
            have agree_ek: "encode_ket rst' cst' srcs u q = encode_ket rst cst srcs u0 q"
              if hq: "q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst))" for q
            proof -
              have q_nr: "q \<notin> set (cre_qubits ce)" using hq r_dj_rd r_dj_cd r_dj_tp by auto
              show ?thesis using b_eq_out[symmetric] set_bits_nat_outside[OF q_nr] by simp
            qed
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (encode_ket rst cst srcs u0) (cre_qubits cd) 0 q =
                        set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0 q"
              using agree_ek by (auto intro!: set_bits_nat_cong_at)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u0 q
                            else set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0 q) =
                       encode_ket rst' cst' srcs u"
              by (intro ext) (use agree_ek in \<open>auto simp: set_bits_nat_outside\<close>)
            show "apply_gates (cre_gates cd) (ket (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)) =
                  ket (encode_ket rst' cst' srcs u)"
              using apply_gates_rev_frame_ket[OF fr_cd fwd_cd[rule_format, OF hu0] ag] res by simp
          qed
          show ?thesis using rw_ne False fr_cd fwd' rd_eq cst'_eq by (simp add: reg_writer_ok_def)
        qed
      next
        case True
        show ?thesis
        proof (rule reg_writer_ok_intro)
          show "d \<notin> fst ` set (cre_writers cd)" using wok by (simp add: reg_writer_ok_def)
        next
          assume rw_ne: "d \<notin> fst ` set (cre_writers cd)" and wi': "cl_writers_intact (cl_regs cst') (cre_writers cd)"
          with wi_imp have nr: "r \<notin> fst ` set (cre_writers cd)"
            and wi0: "cl_writers_intact (cl_regs cst) (cre_writers cd)" by blast+
          have rd_eq: "writer_rd_set cst' cd = writer_rd_set cst cd"
          proof -
            have h_eq: "\<And>inp ep. (inp, ep) \<in> set (cre_writers cd) \<Longrightarrow> cl_regs cst' inp = cl_regs cst inp"
              using cst'_eq nr by (auto simp: image_iff split: if_splits)
            have c_eq: "cl_carry cst' = cl_carry cst" using cst'_eq by simp
            show ?thesis
              unfolding writer_rd_set_def c_eq
              by (rule arg_cong[where f="(\<union>) {cl_carry cst}"], rule SUP_cong[OF refl])
                 (use h_eq in \<open>auto split: prod.splits\<close>)
          qed
          with wok wi0 True obtain s_d lo_d hi_d k_d tail_gs where
            hsd: "srcs s_d = Some (lo_d, hi_d, k_d, d)" and kd: "k_d \<le> cre_width cd" and
            gsd: "cre_gates cd = hadamard_low_gates (cre_qubits cd) k_d @ tail_gs" and
            fr_t: "gates_rev_frame_on tail_gs (writer_rd_set cst cd) (set (cre_qubits cd) \<union> set (cl_tmp cst))" and
            fwd_t: "\<forall>u \<in> src_dom srcs (live_srcs rst srcs).
              apply_gates tail_gs
                (ket (set_bits_nat (set_bits_nat (encode_ket rst cst srcs u) (cre_qubits cd) 0)
                                   (take k_d (cre_qubits cd)) (u s_d))) =
              ket (encode_ket rst cst srcs u)"
            by (auto simp: reg_writer_ok_def)
          have sd_in': "s_d \<in> live_srcs rst' srcs" using hsd hd' ne rst'_eq by (auto simp: live_srcs_def domIff)
          have fwd_t': "\<forall>u \<in> src_dom srcs (live_srcs rst' srcs).
            apply_gates tail_gs
              (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)
                                 (take k_d (cre_qubits cd)) (u s_d))) =
            ket (encode_ket rst' cst' srcs u)"
          proof
            fix u assume hu: "u \<in> src_dom srcs (live_srcs rst' srcs)"
            obtain u0 where hu0: "u0 \<in> src_dom srcs (live_srcs rst srcs)"
              and ext_u0: "\<forall>s \<in> live_srcs rst' srcs. u0 s = u s"
            proof (cases "re_prepared er")
              case False
              have Leq: "live_srcs rst' srcs = live_srcs rst srcs"
              proof (intro set_eqI iffI)
                fix s assume hs: "s \<in> live_srcs rst' srcs"
                then show "s \<in> live_srcs rst srcs" using rst'_eq by (auto simp: live_srcs_def domIff split: if_splits)
              next
                fix s assume hs: "s \<in> live_srcs rst srcs"
                then obtain lo hi k ra where sm: "srcs s = Some (lo, hi, k, ra)" and lra: "ra \<in> dom (rs_regs rst)"
                  by (auto simp: live_srcs_def domIff)
                have "ra \<noteq> r" using hsrcs[rule_format, OF sm] hr False by auto
                then show "s \<in> live_srcs rst' srcs" using sm lra rst'_eq by (auto simp: live_srcs_def domIff)
              qed
              show ?thesis using that[of u] hu Leq by simp
            next
              case True
              from hreg_all[rule_format, OF hr hce] True obtain s_r lo_r hi_r k_r where hsr: "srcs s_r = Some (lo_r, hi_r, k_r, r)"
                by blast
              have Leq: "live_srcs rst' srcs = live_srcs rst srcs - {s_r}"
              proof (intro set_eqI iffI)
                fix s assume hs: "s \<in> live_srcs rst' srcs"
                then obtain lo hi k ra where sm: "srcs s = Some (lo, hi, k, ra)" and lra: "ra \<in> dom (rs_regs rst')"
                  by (auto simp: live_srcs_def domIff)
                have "ra \<noteq> r" using lra rst'_eq by (auto simp: domIff)
                then have "s \<noteq> s_r" using sm hsr by auto
                moreover have "ra \<in> dom (rs_regs rst)" using lra rst'_eq by (auto simp: domIff split: if_splits)
                ultimately show "s \<in> live_srcs rst srcs - {s_r}" using sm by (auto simp: live_srcs_def domIff)
              next
                fix s assume hs: "s \<in> live_srcs rst srcs - {s_r}"
                then obtain lo hi k ra where sm: "srcs s = Some (lo, hi, k, ra)" and lra: "ra \<in> dom (rs_regs rst)" and nsr: "s \<noteq> s_r"
                  by (auto simp: live_srcs_def domIff)
                have "ra \<noteq> r" using hsrcs[rule_format, OF hsr] sm nsr by auto
                then show "s \<in> live_srcs rst' srcs" using sm lra rst'_eq by (auto simp: live_srcs_def domIff)
              qed
              have sr_live: "s_r \<in> live_srcs rst srcs" using hsr hr by (auto simp: live_srcs_def)
              have Leq_ins: "live_srcs rst srcs = insert s_r (live_srcs rst' srcs)" using Leq sr_live by blast
              have "u(s_r := 0) \<in> src_dom srcs (live_srcs rst srcs)"
                using hu hsr by (subst Leq_ins) (auto simp: src_dom_def PiE_def extensional_def)
              then show ?thesis using that[of "u(s_r := 0)"] Leq by auto
            qed
            have u_sd_eq: "u0 s_d = u s_d" using ext_u0 sd_in' by simp
            have r_dj_cd: "set (cre_qubits ce) \<inter> set (cre_qubits cd) = {}"
              using hcl_regs[rule_format, OF hce] hc' ne[symmetric] by (elim conjE) (erule allE, drule (1) mp, simp)
            have r_dj_tp: "set (cre_qubits ce) \<inter> set (cl_tmp cst) = {}"
              using hcl_regs[rule_format, OF hce] htmp by auto
            have r_dj_rd: "\<And>q. q \<in> writer_rd_set cst cd \<Longrightarrow> q \<notin> set (cre_qubits ce)"
            proof -
              fix q assume hq: "q \<in> writer_rd_set cst cd"
              then have "q = cl_carry cst \<or> (\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei))"
                by (auto simp: writer_rd_set_def split: option.splits)
              then show "q \<notin> set (cre_qubits ce)"
              proof
                assume "q = cl_carry cst"
                then show ?thesis using hcl_regs[rule_format, OF hce] hcarry by auto
              next
                assume "\<exists>a b ei. (a, b) \<in> set (cre_writers cd) \<and> cl_regs cst a = Some ei \<and> q \<in> set (cre_qubits ei)"
                then obtain a b ei where ab: "(a, b) \<in> set (cre_writers cd)" and hei: "cl_regs cst a = Some ei" and qei: "q \<in> set (cre_qubits ei)" by blast
                have "r \<noteq> a" using ab nr by (auto simp: image_iff)
                then have "set (cre_qubits ce) \<inter> set (cre_qubits ei) = {}"
                  using hcl_regs[rule_format, OF hce] hei by (elim conjE) (erule allE, drule (1) mp, simp)
                then show ?thesis using qei by blast
              qed
            qed
            have b_eq_out: "set_bits_nat (encode_ket rst cst srcs u0) (cre_qubits ce) 0 = encode_ket rst' cst' srcs u"
            proof -
              let ?b0 = "set_bits_nat (encode_ket rst cst srcs u0) (cre_qubits ce) 0"
              have hb0: "encodes_ket rst cst srcs u0 (encode_ket rst cst srcs u0)" using henc_all hu0 by simp
              have out_ge: "\<forall>q \<ge> cl_total cst'. \<not> ?b0 q"
              proof (intro allI impI)
                fix q assume hq: "q \<ge> cl_total cst'"
                have q_nr: "q \<notin> set (cre_qubits ce)" using hq hcl_regs[rule_format, OF hce] htot cst'_eq by auto
                show "\<not> ?b0 q" using hq hb0 cst'_eq set_bits_nat_outside[OF q_nr] by (auto simp: encodes_ket_def)
              qed
              have out_free: "\<forall>q \<in> cl_free cst'. \<not> ?b0 q"
              proof (intro ballI)
                fix q assume hq: "q \<in> cl_free cst'"
                show "\<not> ?b0 q"
                proof (cases "q \<in> set (cre_qubits ce)")
                  case True
                  have qf: "\<forall>q \<in> set (cre_qubits ce). \<not> ?b0 q"
                  proof (intro ballI)
                    fix q' assume hq': "q' \<in> set (cre_qubits ce)"
                    then obtain i where hi: "i < length (cre_qubits ce)" and qi: "q' = cre_qubits ce ! i"
                      by (auto simp: in_set_conv_nth)
                    have dce: "distinct (cre_qubits ce)" using hcl_regs[rule_format, OF hce] by simp
                    show "\<not> ?b0 q'" using set_bits_nat_nth[OF dce hi, of "encode_ket rst cst srcs u0" 0] qi by (simp add: nat_bit_def)
                  qed
                  with True show ?thesis by simp
                next
                  case False
                  with hq cst'_eq hb0 set_bits_nat_outside[OF False] show ?thesis by (auto simp: encodes_ket_def)
                qed
              qed
              have out_carry: "\<not> ?b0 (cl_carry cst')"
              proof -
                have q_nr: "cl_carry cst \<notin> set (cre_qubits ce)" using hcl_regs[rule_format, OF hce] hcarry by auto
                show ?thesis using hb0 cst'_eq set_bits_nat_outside[OF q_nr] by (auto simp: encodes_ket_def)
              qed
              have out_tmp: "\<forall>q \<in> set (cl_tmp cst'). \<not> ?b0 q"
              proof (intro ballI)
                fix q assume hq: "q \<in> set (cl_tmp cst')"
                have q_nr: "q \<notin> set (cre_qubits ce)" using hq hcl_regs[rule_format, OF hce] htmp cst'_eq by auto
                show "\<not> ?b0 q" using hq hb0 cst'_eq set_bits_nat_outside[OF q_nr] by (auto simp: encodes_ket_def)
              qed
              have regs_ok: "\<forall>ra era. rs_regs rst' ra = Some era \<longrightarrow>
                (\<exists>z. re_val era (lift_outcome srcs u) = Some z \<and> read_bits_int ?b0 (re_qubits era) = z)"
              proof (intro allI impI)
                fix ra era assume hra: "rs_regs rst' ra = Some era"
                have nra: "ra \<noteq> r" and old_ra: "rs_regs rst ra = Some era" using hra rst'_eq by (auto split: if_splits)
                from hdom_r old_ra obtain ca where hca: "cl_regs cst ra = Some ca" by auto
                have dj_ra: "set (cre_qubits ce) \<inter> set (re_qubits era) = {}"
                  using hcl_regs[rule_format, OF hce] hca nra[symmetric] sim_inv_reg_entry_eq(1)[OF inv old_ra hca]
                  by (elim conjE) (erule allE, drule (1) mp, simp)
                from hb0 old_ra obtain z where hz: "re_val era (lift_outcome srcs u0) = Some z"
                  and hrb: "read_bits_int (encode_ket rst cst srcs u0) (re_qubits era) = z"
                  unfolding encodes_ket_def by blast
                have veq: "re_val era (lift_outcome srcs u) = Some z"
                  using hdep'[OF nra old_ra, of u u0] ext_u0 hz by simp
                have rbeq: "read_bits_int ?b0 (re_qubits era) = z"
                  by (rule trans[OF read_bits_int_cong hrb], rule ballI, rule set_bits_nat_outside)
                     (use dj_ra in auto)
                show "\<exists>z. re_val era (lift_outcome srcs u) = Some z \<and> read_bits_int ?b0 (re_qubits era) = z"
                  using veq rbeq by blast
              qed
              have enc0: "encodes_ket rst' cst' srcs u ?b0"
                unfolding encodes_ket_def by (intro conjI out_ge out_free out_carry out_tmp regs_ok)
              show ?thesis
                by (rule encodes_ket_unique[OF wfc' _ _ _ _ hcov' enc0])
                   (use henc' hu hpool hfree hdom_r hreg_all hreg_eq(1) rst'_eq cst'_eq in auto)
            qed
            have agree_ek: "encode_ket rst' cst' srcs u q = encode_ket rst cst srcs u0 q"
              if hq: "q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst))" for q
            proof -
              have q_nr: "q \<notin> set (cre_qubits ce)" using hq r_dj_rd r_dj_cd r_dj_tp by auto
              show ?thesis using b_eq_out[symmetric] set_bits_nat_outside[OF q_nr] by simp
            qed
            have ag: "\<forall>q \<in> writer_rd_set cst cd \<union> (set (cre_qubits cd) \<union> set (cl_tmp cst)).
                        set_bits_nat (set_bits_nat (encode_ket rst cst srcs u0) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u0 s_d) q =
                        set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q"
              using agree_ek u_sd_eq by (auto intro!: set_bits_nat_cong_at dest!: in_set_takeD)
            have res: "(\<lambda>q. if q \<in> set (cre_qubits cd) \<union> set (cl_tmp cst) then encode_ket rst cst srcs u0 q
                            else set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0) (take k_d (cre_qubits cd)) (u s_d) q) =
                       encode_ket rst' cst' srcs u"
              by (intro ext) (use agree_ek in \<open>auto simp: set_bits_nat_outside dest!: in_set_takeD\<close>)
            show "apply_gates tail_gs
                    (ket (set_bits_nat (set_bits_nat (encode_ket rst' cst' srcs u) (cre_qubits cd) 0)
                                       (take k_d (cre_qubits cd)) (u s_d))) =
                  ket (encode_ket rst' cst' srcs u)"
              using apply_gates_rev_frame_ket[OF fr_t fwd_t[rule_format, OF hu0] ag] res u_sd_eq by simp
          qed
          show ?thesis
            using rw_ne True hsd kd gsd fr_t fwd_t' rd_eq cst'_eq
            by (simp add: reg_writer_ok_def) (blast intro: exI)
        qed
      qed
    qed
    have hepoch': "\<forall>ra era. rs_regs rst' ra = Some era \<longrightarrow>
      (\<forall>(inp, ep) \<in> set (re_writers era).
         inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
         (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei))"
    proof (intro allI impI ballI, clarify)
      fix ra era inp ep assume hra: "rs_regs rst' ra = Some era" and hmem: "(inp, ep) \<in> set (re_writers era)"
      have old_ra: "rs_regs rst ra = Some era" using hra rst'_eq by (auto split: if_splits)
      have un_eq: "dom (rs_regs rst') \<union> rs_released rst' = dom (rs_regs rst) \<union> rs_released rst"
        using rst'_eq hr by (auto simp: domIff)
      from hepoch[rule_format, OF old_ra hmem] have old_ok:
        "inp \<in> dom (rs_regs rst) \<union> rs_released rst \<and> (\<forall>ei. rs_regs rst inp = Some ei \<longrightarrow> ep \<le> re_epoch ei)" by simp
      show "inp \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
            (\<forall>ei. rs_regs rst' inp = Some ei \<longrightarrow> ep \<le> re_epoch ei)"
        using old_ok un_eq rst'_eq by (auto split: if_splits)
    qed
    have hsrcs': "\<forall>s lo hi k ra. srcs s = Some (lo, hi, k, ra) \<longrightarrow>
      lo < hi \<and> hi - lo = 2 ^ k \<and>
      rs_table rst' s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
      ra \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
      (\<forall>era. rs_regs rst' ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era) \<and>
      (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s)"
    proof (intro allI impI)
      fix s lo hi k ra assume hs: "srcs s = Some (lo, hi, k, ra)"
      from hsrcs hs show "lo < hi \<and> hi - lo = 2 ^ k \<and>
        rs_table rst' s = Some (embed_real_law (uniform_int_range_law lo hi)) \<and>
        ra \<in> dom (rs_regs rst') \<union> rs_released rst' \<and>
        (\<forall>era. rs_regs rst' ra = Some era \<longrightarrow> re_prepared era \<and> ra \<in> re_origins era) \<and>
        (\<forall>s' lo' hi' k'. srcs s' = Some (lo', hi', k', ra) \<longrightarrow> s' = s)"
        using hr rst'_eq by (cases "ra = r") (auto simp: domIff)
    qed
    have hreg_all': "\<forall>ra era ca. rs_regs rst' ra = Some era \<longrightarrow> cl_regs cst' ra = Some ca \<longrightarrow>
      cre_qubits ca = re_qubits era \<and>
      cre_width ca = re_width era \<and>
      cre_epoch ca = re_epoch era \<and>
      cre_writers ca = re_writers era \<and>
      cre_prepared ca = re_prepared era \<and>
      cre_origins ca = re_origins era \<and>
      (re_prepared era \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, ra))) \<and>
      (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)) \<and>
      (\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)) \<and>
      (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
         re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)) \<and>
      reg_writer_ok rst' cst' srcs ra era ca"
    proof (intro allI impI)
      fix ra era ca assume hra: "rs_regs rst' ra = Some era" and hca: "cl_regs cst' ra = Some ca"
      have ne_r: "ra \<noteq> r" and old_r: "rs_regs rst ra = Some era" and old_c: "cl_regs cst ra = Some ca"
        using hra hca rst'_eq cst'_eq by (auto split: if_splits)
      from hreg_all old_r old_c show "cre_qubits ca = re_qubits era \<and> cre_width ca = re_width era \<and>
        cre_epoch ca = re_epoch era \<and> cre_writers ca = re_writers era \<and> cre_prepared ca = re_prepared era \<and>
        cre_origins ca = re_origins era \<and>
        (re_prepared era \<longrightarrow> (\<exists>s lo hi k. srcs s = Some (lo, hi, k, ra))) \<and>
        (\<forall>\<omega>. valid_outcome srcs \<omega> \<longrightarrow> (\<exists>z. re_val era \<omega> = Some z \<and> in_sbits (re_width era) z)) \<and>
        (\<not> re_is_rv era \<longrightarrow> (\<forall>\<omega>1 \<omega>2. re_val era \<omega>1 = re_val era \<omega>2)) \<and>
        (\<forall>u1 u2. (\<forall>s \<in> live_srcs rst' srcs. src_owner (the (srcs s)) \<in> re_origins era \<longrightarrow> u1 s = u2 s) \<longrightarrow>
           re_val era (lift_outcome srcs u1) = re_val era (lift_outcome srcs u2)) \<and>
        reg_writer_ok rst' cst' srcs ra era ca"
        using hdep'[OF ne_r old_r] w_old[OF ne_r old_r old_c] by simp
    qed
    have "sim_inv rst' cst' srcs"
      unfolding sim_inv_def
      apply (intro conjI)
      apply (rule wfr')
      apply (rule wfc')
      apply (simp add: rst'_eq cst'_eq hpool)
      apply (simp add: rst'_eq cst'_eq hreg_eq(1) hfree)
      apply (simp add: rst'_eq cst'_eq hrel)
      apply (simp add: rst'_eq cst'_eq hdom_r)
      apply (rule hcov')
      apply (simp add: rst'_eq hdom_s)
      apply (rule hsrcs')
      apply (rule hepoch')
      apply (rule hreg_all')
      apply (rule henc')
      apply (rule hinj')
      apply (simp add: cst'_eq state'_eq')
      done
    then show ?thesis using VRRelease hr hce hzero by (intro exI[where x=srcs]) simp
  qed
qed

lemma lower_reg_ops_preserves_sim_inv:
  assumes "sim_inv rst cst srcs"
    and "denote_reg_ops L ret_reg rst ops = Some rst'"
    and "lower_reg_ops ret_reg cst ops = Inr cst'"
    and "wf_uniform_pow2_law_env L"
  shows "\<exists>srcs'. sim_inv rst' cst' srcs'"
  using assms
proof (induction ops arbitrary: rst cst srcs)
  case Nil
  then show ?case by auto
next
  case (Cons op ops)
  from Cons.prems(2) obtain rst1 where hd: "denote_reg_op L ret_reg rst op = Some rst1"
    and hrest_d: "denote_reg_ops L ret_reg rst1 ops = Some rst'"
    by (auto split: option.splits)
  from Cons.prems(3) obtain cst1 where hl: "lower_reg_op ret_reg cst op = Inr cst1"
    and hrest_l: "lower_reg_ops ret_reg cst1 ops = Inr cst'"
    by (auto split: sum.splits)
  from lower_reg_op_preserves_sim_inv[OF Cons.prems(1) hd hl Cons.prems(4)] obtain srcs1 where
    inv1: "sim_inv rst1 cst1 srcs1" by blast
  show ?case by (rule Cons.IH[OF inv1 hrest_d hrest_l Cons.prems(4)])
qed

theorem lower_reg_release_restores_zero:
  assumes "sim_inv rst cst srcs"
    and "denote_reg_op L ret_reg rst (VRRelease r) = Some rst'"
    and "lower_reg_op ret_reg cst (VRRelease r) = Inr cst'"
    and "wf_uniform_pow2_law_env L"
  shows "\<exists>er ce srcs'. rs_regs rst r = Some er \<and> cl_regs cst r = Some ce \<and>
                       sim_inv rst' cst' srcs' \<and>
                       (\<forall>u \<in> src_dom srcs' (live_srcs rst' srcs').
                          \<forall>q \<in> set (cre_qubits ce). \<not> encode_ket rst' cst' srcs' u q)"
  using lower_reg_op_preserves_sim_inv[OF assms] by auto

theorem lower_reg_to_circ_sound:
  assumes hL: "wf_uniform_pow2_law_env L"
    and hd: "denote_reg L rp = Some mu"
    and hl: "lower_reg_to_circ rp = Inr cp"
  shows "circ_out_law cp = mu"
proof (cases rp)
  case (RegProg pool ops ret_reg)
  with hd obtain rst er where
    hd_ops: "denote_reg_ops L ret_reg (init_reg_state pool) ops = Some rst" and
    hret_r: "rs_regs rst ret_reg = Some er" and
    hmu: "mu = out_law (rs_table rst) (reg_entry_scalar er)"
    by (auto simp: denote_reg_def split: option.splits)
  from hl RegProg obtain cst ce where
    hl_ops: "lower_reg_ops ret_reg (init_circ_lower_state pool (max_op_width ops)) ops = Inr cst" and
    hret_c: "cl_regs cst ret_reg = Some ce" and
    hcp: "cp = CircProg (cl_total cst) (cl_gates cst) (cre_qubits ce)"
    by (auto simp: lower_reg_to_circ_def Let_def split: sum.splits option.splits)
  from lower_reg_ops_preserves_sim_inv[OF sim_inv_init hd_ops hl_ops hL] obtain srcs where
    inv: "sim_inv rst cst srcs" by blast
  from sim_inv_circ_out_law[OF inv hret_r hret_c] hmu hcp show ?thesis by simp
qed

end

