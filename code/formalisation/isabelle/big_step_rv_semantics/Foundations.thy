theory Foundations
  imports BigStep
begin

section \<open>Helper Lemmas for Product Measures and Random Variables\<close>

lemma sets_hat_table[simp]:
  assumes "wf_table \<Sigma>"
  shows "sets (hat_table \<Sigma> i) = sets real_err_M"
  using is_err_law_hat_table[OF assms] by (simp add: is_err_law_def)

lemma space_hat_table[simp]:
  assumes "wf_table \<Sigma>"
  shows "space (hat_table \<Sigma> i) = UNIV"
  using sets_eq_imp_space_eq[OF sets_hat_table[OF assms]] by simp

lemma prob_space_hat_table:
  assumes "wf_table \<Sigma>"
  shows "prob_space (hat_table \<Sigma> i)"
  using is_err_law_hat_table[OF assms] by (simp add: is_err_law_def)

lemma sets_P_table:
  assumes "wf_table \<Sigma>"
  shows "sets (P_table \<Sigma>) = sets (PiM UNIV (\<lambda>_. real_err_M))"
  unfolding P_table_def
  by (rule sets_PiM_cong) (simp_all add: sets_hat_table[OF assms])

lemma sets_PiM_hat_table:
  assumes "wf_table \<Sigma>"
  shows "sets (PiM T (hat_table \<Sigma>)) = sets (PiM T (\<lambda>_. real_err_M))"
  by (rule sets_PiM_cong) (simp_all add: sets_hat_table[OF assms])

lemma measurable_restrict_P_table:
  assumes "wf_table \<Sigma>"
  shows "(\<lambda>\<omega>. restrict \<omega> T) \<in> measurable (P_table \<Sigma>) (PiM T (\<lambda>_. real_err_M))"
  unfolding P_table_def
  by (rule measurable_restrict_subset') (simp_all add: sets_hat_table[OF assms])

lemma is_rv_measurable_P_table:
  assumes "wf_table \<Sigma>" "is_rv X"
  shows "X \<in> measurable (P_table \<Sigma>) real_err_M"
proof -
  from \<open>is_rv X\<close> obtain T g where
    g: "g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M"
    and Xeq: "\<forall>\<omega>. X \<omega> = g (restrict \<omega> T)"
    unfolding is_rv_def by blast
  have "(\<lambda>\<omega>. g (restrict \<omega> T)) \<in> measurable (P_table \<Sigma>) real_err_M"
    using measurable_comp[OF measurable_restrict_P_table[OF \<open>wf_table \<Sigma>\<close>, of T] g]
    by (simp add: comp_def)
  moreover have "X = (\<lambda>\<omega>. g (restrict \<omega> T))"
    using Xeq by (intro ext) simp
  ultimately show ?thesis by simp
qed

section \<open>F1: Random Variables as Functions of What They Read\<close>

lemma F1_factor:
  assumes "is_rv X" "finite T" "reads_only_rv T X"
  shows "\<exists>g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M. \<forall>\<omega>. X \<omega> = g (restrict \<omega> T)"
proof -
  from \<open>is_rv X\<close> obtain T0 g0 where
    "finite T0"
    and g0: "g0 \<in> measurable (PiM T0 (\<lambda>_. real_err_M)) real_err_M"
    and Xeq: "\<forall>\<omega>. X \<omega> = g0 (restrict \<omega> T0)"
    unfolding is_rv_def by blast
  define pad :: "(nat \<Rightarrow> real_err) \<Rightarrow> outcome" where
    "pad y i = (if i \<in> T then y i else Some 0)" for y i
  define proj :: "(nat \<Rightarrow> real_err) \<Rightarrow> (nat \<Rightarrow> real_err)" where
    "proj y = restrict (pad y) T0" for y
  define g :: "(nat \<Rightarrow> real_err) \<Rightarrow> real_err" where
    "g y = g0 (proj y)" for y

  have proj_meas: "proj \<in> measurable (PiM T (\<lambda>_. real_err_M)) (PiM T0 (\<lambda>_. real_err_M))"
  proof (unfold proj_def, rule measurable_restrict)
    fix i assume "i \<in> T0"
    show "(\<lambda>y. pad y i) \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M"
    proof (cases "i \<in> T")
      case True
      then have "(\<lambda>y. pad y i) = (\<lambda>y. y i)" by (auto simp: pad_def)
      with True show ?thesis by (simp add: measurable_component_singleton)
    next
      case False
      then have "(\<lambda>y. pad y i) = (\<lambda>_. Some 0)" by (auto simp: pad_def)
      then show ?thesis by simp
    qed
  qed

  have g_meas: "g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M"
    using measurable_comp[OF proj_meas g0] by (simp add: g_def[abs_def] comp_def)

  have "\<forall>\<omega>. X \<omega> = g (restrict \<omega> T)"
  proof
    fix \<omega> :: outcome
    have "restrict \<omega> T = restrict (pad (restrict \<omega> T)) T"
      by (auto simp: pad_def restrict_def)
    with \<open>reads_only_rv T X\<close> have "X \<omega> = X (pad (restrict \<omega> T))"
      unfolding reads_only_rv_def by blast
    also have "\<dots> = g0 (restrict (pad (restrict \<omega> T)) T0)"
      using Xeq by blast
    also have "\<dots> = g (restrict \<omega> T)"
      by (simp add: g_def proj_def)
    finally show "X \<omega> = g (restrict \<omega> T)" .
  qed

  with g_meas show ?thesis by blast
qed

lemma F1_factor_list:
  assumes "finite T"
    "\<forall>Y \<in> set Ys. is_rv Y \<and> reads_only_rv T Y"
  shows "\<exists>G \<in> measurable (PiM T (\<lambda>_. real_err_M)) (PiM {..<length Ys} (\<lambda>_. real_err_M)).
           \<forall>\<omega>. joint_map Ys \<omega> = G (restrict \<omega> T)"
proof -
  have "\<forall>i. \<exists>g. i < length Ys \<longrightarrow>
          g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and>
          (\<forall>\<omega>. (Ys ! i) \<omega> = g (restrict \<omega> T))"
  proof
    fix i
    show "\<exists>g. i < length Ys \<longrightarrow>
            g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and>
            (\<forall>\<omega>. (Ys ! i) \<omega> = g (restrict \<omega> T))"
    proof (cases "i < length Ys")
      case True
      then have "Ys ! i \<in> set Ys" by simp
      with assms F1_factor[OF _ \<open>finite T\<close>, of "Ys ! i"] show ?thesis by blast
    next
      case False
      then show ?thesis by simp
    qed
  qed
  then obtain g where
    g_prop: "\<And>i. i < length Ys \<Longrightarrow>
      g i \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and>
      (\<forall>\<omega>. (Ys ! i) \<omega> = g i (restrict \<omega> T))"
    by (metis choice)
  have g_meas: "\<And>i. i < length Ys \<Longrightarrow> g i \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M"
    and g_eq: "\<And>i \<omega>. i < length Ys \<Longrightarrow> (Ys ! i) \<omega> = g i (restrict \<omega> T)"
    using g_prop by blast+
  define G where "G y = restrict (\<lambda>i. g i y) {..<length Ys}" for y
  have G_meas: "G \<in> measurable (PiM T (\<lambda>_. real_err_M)) (PiM {..<length Ys} (\<lambda>_. real_err_M))"
    unfolding G_def by (rule measurable_restrict) (simp add: g_meas)
  have "\<forall>\<omega>. joint_map Ys \<omega> = G (restrict \<omega> T)"
    unfolding joint_map_def G_def using g_eq by (auto simp: restrict_def fun_eq_iff)
  with G_meas show ?thesis by blast
qed

lemma F1_enlarge_rv:
  assumes "reads_only_rv T X" "T \<subseteq> T'"
  shows "reads_only_rv T' X"
proof (unfold reads_only_rv_def, intro allI impI)
  fix \<omega> \<omega>' :: outcome
  assume eq': "restrict \<omega> T' = restrict \<omega>' T'"
  have "restrict \<omega> T = restrict \<omega>' T"
  proof (rule ext)
    fix t
    show "restrict \<omega> T t = restrict \<omega>' T t"
    proof (cases "t \<in> T")
      case True
      with \<open>T \<subseteq> T'\<close> have "t \<in> T'" by blast
      from fun_cong[OF eq', of t] this have "\<omega> t = \<omega>' t" by simp
      with True show ?thesis by simp
    next
      case False
      then show ?thesis by simp
    qed
  qed
  with \<open>reads_only_rv T X\<close> show "X \<omega> = X \<omega>'"
    unfolding reads_only_rv_def by blast
qed

lemma F1_enlarge_scalar:
  assumes "reads_only_scalar T a" "T \<subseteq> T'"
  shows "reads_only_scalar T' a"
  using assms by (cases a) (auto intro: F1_enlarge_rv)

lemma F1_enlarge:
  assumes "reads_only_val T v" "T \<subseteq> T'"
  shows "reads_only_val T' v"
  using assms by (cases v) (auto intro: F1_enlarge_scalar)

section \<open>F2: Product Laws\<close>

lemma F2_marginal:
  assumes "wf_table \<Sigma>" "finite T"
  shows "distr (P_table \<Sigma>) (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T) = PiM T (hat_table \<Sigma>)"
proof -
  interpret H: prob_space "hat_table \<Sigma> i" for i
    by (rule prob_space_hat_table[OF \<open>wf_table \<Sigma>\<close>])
  interpret P: product_prob_space "hat_table \<Sigma>" UNIV
    by unfold_locales
  have "distr (P_table \<Sigma>) (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T) =
        distr (PiM UNIV (hat_table \<Sigma>)) (PiM T (hat_table \<Sigma>)) (\<lambda>\<omega>. restrict \<omega> T)"
    unfolding P_table_def
    by (rule distr_cong[OF refl sets_PiM_hat_table[OF \<open>wf_table \<Sigma>\<close>, symmetric] refl])
  also have "\<dots> = PiM T (hat_table \<Sigma>)"
    by (rule P.distr_PiM_restrict_finite[OF \<open>finite T\<close> subset_UNIV])
  finally show ?thesis .
qed

lemma F2_disjoint_blocks:
  assumes "wf_table \<Sigma>" "finite T1" "finite T2" "T1 \<inter> T2 = {}"
  shows "distr (P_table \<Sigma>) (PiM T1 (\<lambda>_. real_err_M) \<Otimes>\<^sub>M PiM T2 (\<lambda>_. real_err_M))
           (\<lambda>\<omega>. (restrict \<omega> T1, restrict \<omega> T2)) =
         distr (P_table \<Sigma>) (PiM T1 (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T1) \<Otimes>\<^sub>M
         distr (P_table \<Sigma>) (PiM T2 (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T2)"
proof -
  interpret H: prob_space "hat_table \<Sigma> i" for i
    by (rule prob_space_hat_table[OF \<open>wf_table \<Sigma>\<close>])
  interpret P: product_prob_space "hat_table \<Sigma>" UNIV
    by unfold_locales
  have finU: "finite (T1 \<union> T2)" using \<open>finite T1\<close> \<open>finite T2\<close> by simp
  let ?R1 = "PiM T1 (\<lambda>_. real_err_M)"
  let ?R2 = "PiM T2 (\<lambda>_. real_err_M)"
  let ?RU = "PiM (T1 \<union> T2) (\<lambda>_. real_err_M)"
  let ?H1 = "PiM T1 (hat_table \<Sigma>)"
  let ?H2 = "PiM T2 (hat_table \<Sigma>)"
  let ?HU = "PiM (T1 \<union> T2) (hat_table \<Sigma>)"
  let ?split = "\<lambda>y :: nat \<Rightarrow> real_err. (restrict y T1, restrict y T2)"

  have sets1: "sets ?H1 = sets ?R1" by (rule sets_PiM_hat_table[OF \<open>wf_table \<Sigma>\<close>])
  have sets2: "sets ?H2 = sets ?R2" by (rule sets_PiM_hat_table[OF \<open>wf_table \<Sigma>\<close>])
  have setsU: "sets ?HU = sets ?RU" by (rule sets_PiM_hat_table[OF \<open>wf_table \<Sigma>\<close>])
  have sets_pair: "sets (?H1 \<Otimes>\<^sub>M ?H2) = sets (?R1 \<Otimes>\<^sub>M ?R2)"
    by (rule sets_pair_measure_cong[OF sets1 sets2])

  have split_meas_R: "?split \<in> measurable ?RU (?R1 \<Otimes>\<^sub>M ?R2)"
    by (intro measurable_Pair measurable_restrict_subset) auto
  have split_meas_H: "?split \<in> measurable ?HU (?H1 \<Otimes>\<^sub>M ?H2)"
    by (intro measurable_Pair measurable_restrict_subset) auto

  have comp_eq: "?split \<circ> (\<lambda>\<omega>. restrict \<omega> (T1 \<union> T2)) = (\<lambda>\<omega>. (restrict \<omega> T1, restrict \<omega> T2))"
    by (auto simp: comp_def restrict_def fun_eq_iff)

  have "distr (P_table \<Sigma>) (?R1 \<Otimes>\<^sub>M ?R2) (\<lambda>\<omega>. (restrict \<omega> T1, restrict \<omega> T2)) =
        distr (P_table \<Sigma>) (?R1 \<Otimes>\<^sub>M ?R2) (?split \<circ> (\<lambda>\<omega>. restrict \<omega> (T1 \<union> T2)))"
    by (simp add: comp_eq)
  also have "\<dots> = distr (distr (P_table \<Sigma>) ?RU (\<lambda>\<omega>. restrict \<omega> (T1 \<union> T2))) (?R1 \<Otimes>\<^sub>M ?R2) ?split"
    by (rule distr_distr[symmetric, OF split_meas_R measurable_restrict_P_table[OF \<open>wf_table \<Sigma>\<close>]])
  also have "\<dots> = distr ?HU (?R1 \<Otimes>\<^sub>M ?R2) ?split"
    by (simp add: F2_marginal[OF \<open>wf_table \<Sigma>\<close> finU])
  also have "\<dots> = distr ?HU (?H1 \<Otimes>\<^sub>M ?H2) ?split"
    by (rule distr_cong[OF refl sets_pair[symmetric] refl])
  also have "\<dots> = distr (distr (?H1 \<Otimes>\<^sub>M ?H2) ?HU (merge T1 T2)) (?H1 \<Otimes>\<^sub>M ?H2) ?split"
    by (simp add: P.distr_merge[OF \<open>T1 \<inter> T2 = {}\<close> \<open>finite T1\<close> \<open>finite T2\<close>])
  also have "\<dots> = distr (?H1 \<Otimes>\<^sub>M ?H2) (?H1 \<Otimes>\<^sub>M ?H2) (?split \<circ> merge T1 T2)"
    by (rule distr_distr[OF split_meas_H measurable_merge])
  also have "\<dots> = distr (?H1 \<Otimes>\<^sub>M ?H2) (?H1 \<Otimes>\<^sub>M ?H2) (\<lambda>p. p)"
  proof (rule distr_cong[OF refl refl])
    fix p assume "p \<in> space (?H1 \<Otimes>\<^sub>M ?H2)"
    then obtain x y where p: "p = (x, y)" "x \<in> PiE T1 (\<lambda>_. UNIV)" "y \<in> PiE T2 (\<lambda>_. UNIV)"
      by (auto simp: space_pair_measure space_PiM space_hat_table[OF \<open>wf_table \<Sigma>\<close>])
    have "restrict (merge T1 T2 (x, y)) T1 = x"
      using p(2) by (auto simp: merge_def restrict_def PiE_iff extensional_def fun_eq_iff)
    moreover have "restrict (merge T1 T2 (x, y)) T2 = y"
      using p(3) \<open>T1 \<inter> T2 = {}\<close>
      by (auto simp: merge_def restrict_def PiE_iff extensional_def fun_eq_iff)
    ultimately show "(?split \<circ> merge T1 T2) p = p"
      by (simp add: p(1))
  qed
  also have "\<dots> = ?H1 \<Otimes>\<^sub>M ?H2"
    by (rule distr_id)
  also have "\<dots> = distr (P_table \<Sigma>) ?R1 (\<lambda>\<omega>. restrict \<omega> T1) \<Otimes>\<^sub>M
                  distr (P_table \<Sigma>) ?R2 (\<lambda>\<omega>. restrict \<omega> T2)"
    by (simp add: F2_marginal[OF \<open>wf_table \<Sigma>\<close> \<open>finite T1\<close>]
                  F2_marginal[OF \<open>wf_table \<Sigma>\<close> \<open>finite T2\<close>])
  finally show ?thesis .
qed

lemma F2_indep_rv:
  assumes "wf_table \<Sigma>" "finite T1" "finite T2" "T1 \<inter> T2 = {}"
    "\<forall>Y \<in> set Ys. is_rv Y \<and> reads_only_rv T1 Y"
    "\<forall>Z \<in> set Zs. is_rv Z \<and> reads_only_rv T2 Z"
  shows "distr (P_table \<Sigma>) (PiM {..<length Ys} (\<lambda>_. real_err_M) \<Otimes>\<^sub>M PiM {..<length Zs} (\<lambda>_. real_err_M))
           (\<lambda>\<omega>. (joint_map Ys \<omega>, joint_map Zs \<omega>)) =
         joint_law \<Sigma> Ys \<Otimes>\<^sub>M joint_law \<Sigma> Zs"
proof -
  let ?R1 = "PiM T1 (\<lambda>_. real_err_M)"
  let ?R2 = "PiM T2 (\<lambda>_. real_err_M)"
  let ?NY = "PiM {..<length Ys} (\<lambda>_. real_err_M)"
  let ?NZ = "PiM {..<length Zs} (\<lambda>_. real_err_M)"
  let ?M1 = "distr (P_table \<Sigma>) ?R1 (\<lambda>\<omega>. restrict \<omega> T1)"
  let ?M2 = "distr (P_table \<Sigma>) ?R2 (\<lambda>\<omega>. restrict \<omega> T2)"

  from F1_factor_list[OF \<open>finite T1\<close> assms(5)] obtain G where
    G_meas: "G \<in> measurable ?R1 ?NY"
    and G_eq: "\<forall>\<omega>. joint_map Ys \<omega> = G (restrict \<omega> T1)" by blast
  from F1_factor_list[OF \<open>finite T2\<close> assms(6)] obtain H where
    H_meas: "H \<in> measurable ?R2 ?NZ"
    and H_eq: "\<forall>\<omega>. joint_map Zs \<omega> = H (restrict \<omega> T2)" by blast

  have r1_meas: "(\<lambda>\<omega>. restrict \<omega> T1) \<in> measurable (P_table \<Sigma>) ?R1"
    by (rule measurable_restrict_P_table[OF \<open>wf_table \<Sigma>\<close>])
  have r2_meas: "(\<lambda>\<omega>. restrict \<omega> T2) \<in> measurable (P_table \<Sigma>) ?R2"
    by (rule measurable_restrict_P_table[OF \<open>wf_table \<Sigma>\<close>])
  have r12_meas: "(\<lambda>\<omega>. (restrict \<omega> T1, restrict \<omega> T2)) \<in> measurable (P_table \<Sigma>) (?R1 \<Otimes>\<^sub>M ?R2)"
    by (intro measurable_Pair r1_meas r2_meas)

  have GH_meas: "(\<lambda>(x, y). (G x, H y)) \<in> measurable (?R1 \<Otimes>\<^sub>M ?R2) (?NY \<Otimes>\<^sub>M ?NZ)"
  proof -
    have "(\<lambda>p. G (fst p)) \<in> measurable (?R1 \<Otimes>\<^sub>M ?R2) ?NY"
      using measurable_comp[OF measurable_fst G_meas] by (simp add: comp_def)
    moreover have "(\<lambda>p. H (snd p)) \<in> measurable (?R1 \<Otimes>\<^sub>M ?R2) ?NZ"
      using measurable_comp[OF measurable_snd H_meas] by (simp add: comp_def)
    ultimately have "(\<lambda>p. (G (fst p), H (snd p))) \<in> measurable (?R1 \<Otimes>\<^sub>M ?R2) (?NY \<Otimes>\<^sub>M ?NZ)"
      by (rule measurable_Pair)
    then show ?thesis by (simp add: case_prod_beta)
  qed

  have G_meas_M1: "G \<in> measurable ?M1 ?NY"
    using G_meas by simp
  have H_meas_M2: "H \<in> measurable ?M2 ?NZ"
    using H_meas by simp

  have prob_P: "prob_space (P_table \<Sigma>)"
    by (rule prob_space_P_table[OF \<open>wf_table \<Sigma>\<close>])
  have prob_M2: "prob_space ?M2"
    by (rule prob_space.prob_space_distr[OF prob_P r2_meas])
  have prob_dM2: "prob_space (distr ?M2 ?NZ H)"
    by (rule prob_space.prob_space_distr[OF prob_M2 H_meas_M2])
  have sf_dM2: "sigma_finite_measure (distr ?M2 ?NZ H)"
    by (rule prob_space_imp_sigma_finite[OF prob_dM2])

  have comp_eq: "(\<lambda>(x, y). (G x, H y)) \<circ> (\<lambda>\<omega>. (restrict \<omega> T1, restrict \<omega> T2)) =
                 (\<lambda>\<omega>. (joint_map Ys \<omega>, joint_map Zs \<omega>))"
    using G_eq H_eq by (auto simp: comp_def fun_eq_iff)
  have comp_Y: "G \<circ> (\<lambda>\<omega>. restrict \<omega> T1) = joint_map Ys"
    using G_eq by (auto simp: comp_def fun_eq_iff)
  have comp_Z: "H \<circ> (\<lambda>\<omega>. restrict \<omega> T2) = joint_map Zs"
    using H_eq by (auto simp: comp_def fun_eq_iff)

  have "distr (P_table \<Sigma>) (?NY \<Otimes>\<^sub>M ?NZ) (\<lambda>\<omega>. (joint_map Ys \<omega>, joint_map Zs \<omega>)) =
        distr (P_table \<Sigma>) (?NY \<Otimes>\<^sub>M ?NZ) ((\<lambda>(x, y). (G x, H y)) \<circ> (\<lambda>\<omega>. (restrict \<omega> T1, restrict \<omega> T2)))"
    by (simp add: comp_eq)
  also have "\<dots> = distr (distr (P_table \<Sigma>) (?R1 \<Otimes>\<^sub>M ?R2) (\<lambda>\<omega>. (restrict \<omega> T1, restrict \<omega> T2)))
                        (?NY \<Otimes>\<^sub>M ?NZ) (\<lambda>(x, y). (G x, H y))"
    by (rule distr_distr[symmetric, OF GH_meas r12_meas])
  also have "\<dots> = distr (?M1 \<Otimes>\<^sub>M ?M2) (?NY \<Otimes>\<^sub>M ?NZ) (\<lambda>(x, y). (G x, H y))"
    by (simp add: F2_disjoint_blocks[OF \<open>wf_table \<Sigma>\<close> \<open>finite T1\<close> \<open>finite T2\<close> \<open>T1 \<inter> T2 = {}\<close>])
  also have "\<dots> = distr ?M1 ?NY G \<Otimes>\<^sub>M distr ?M2 ?NZ H"
    by (rule pair_measure_distr[symmetric, OF G_meas_M1 H_meas_M2 sf_dM2])
  also have "\<dots> = distr (P_table \<Sigma>) ?NY (G \<circ> (\<lambda>\<omega>. restrict \<omega> T1)) \<Otimes>\<^sub>M
                  distr (P_table \<Sigma>) ?NZ (H \<circ> (\<lambda>\<omega>. restrict \<omega> T2))"
    by (simp add: distr_distr[OF G_meas r1_meas] distr_distr[OF H_meas r2_meas])
  also have "\<dots> = joint_law \<Sigma> Ys \<Otimes>\<^sub>M joint_law \<Sigma> Zs"
    by (simp add: joint_law_def comp_Y comp_Z)
  finally show ?thesis .
qed

lemma F2_ext_marginal:
  assumes "wf_table \<Sigma>" "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'" "T \<subseteq> dom \<Sigma>"
  shows "distr (P_table \<Sigma>') (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T) =
         distr (P_table \<Sigma>) (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T)"
proof -
  have finT: "finite T"
    using \<open>wf_table \<Sigma>\<close> \<open>T \<subseteq> dom \<Sigma>\<close> by (simp add: wf_table_def finite_subset)
  have hat_eq: "\<And>t. t \<in> T \<Longrightarrow> hat_table \<Sigma>' t = hat_table \<Sigma> t"
  proof -
    fix t assume "t \<in> T"
    with \<open>T \<subseteq> dom \<Sigma>\<close> have "t \<in> dom \<Sigma>" by blast
    then obtain \<mu> where "\<Sigma> t = Some \<mu>" by blast
    with \<open>\<Sigma> \<sqsubseteq> \<Sigma>'\<close> \<open>t \<in> dom \<Sigma>\<close> have "\<Sigma>' t = Some \<mu>"
      unfolding table_ext_def map_le_def by auto
    with \<open>\<Sigma> t = Some \<mu>\<close> show "hat_table \<Sigma>' t = hat_table \<Sigma> t"
      by (simp add: hat_table_def)
  qed
  have "distr (P_table \<Sigma>') (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T) = PiM T (hat_table \<Sigma>')"
    by (rule F2_marginal[OF \<open>wf_table \<Sigma>'\<close> finT])
  also have "\<dots> = PiM T (hat_table \<Sigma>)"
    by (rule PiM_cong[OF refl]) (simp add: hat_eq)
  also have "\<dots> = distr (P_table \<Sigma>) (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T)"
    by (rule F2_marginal[OF \<open>wf_table \<Sigma>\<close> finT, symmetric])
  finally show ?thesis .
qed

lemma F2_ext_joint_law:
  assumes "wf_table \<Sigma>" "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'"
    "\<forall>Y \<in> set Ys. is_rv Y \<and> reads_only_rv (dom \<Sigma>) Y"
  shows "joint_law \<Sigma>' Ys = joint_law \<Sigma> Ys"
proof -
  have finD: "finite (dom \<Sigma>)" using \<open>wf_table \<Sigma>\<close> by (simp add: wf_table_def)
  from F1_factor_list[OF finD assms(4)] obtain G where
    G_meas: "G \<in> measurable (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) (PiM {..<length Ys} (\<lambda>_. real_err_M))"
    and G_eq: "\<forall>\<omega>. joint_map Ys \<omega> = G (restrict \<omega> (dom \<Sigma>))" by blast
  have comp_eq: "G \<circ> (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)) = joint_map Ys"
    using G_eq by (auto simp: comp_def fun_eq_iff)
  have "joint_law \<Sigma>' Ys =
        distr (P_table \<Sigma>') (PiM {..<length Ys} (\<lambda>_. real_err_M)) (G \<circ> (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)))"
    by (simp add: joint_law_def comp_eq)
  also have "\<dots> = distr (distr (P_table \<Sigma>') (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)))
                        (PiM {..<length Ys} (\<lambda>_. real_err_M)) G"
    by (rule distr_distr[symmetric, OF G_meas measurable_restrict_P_table[OF \<open>wf_table \<Sigma>'\<close>]])
  also have "\<dots> = distr (distr (P_table \<Sigma>) (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)))
                        (PiM {..<length Ys} (\<lambda>_. real_err_M)) G"
    by (simp add: F2_ext_marginal[OF \<open>wf_table \<Sigma>\<close> \<open>wf_table \<Sigma>'\<close> \<open>\<Sigma> \<sqsubseteq> \<Sigma>'\<close> subset_refl])
  also have "\<dots> = distr (P_table \<Sigma>) (PiM {..<length Ys} (\<lambda>_. real_err_M)) (G \<circ> (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)))"
    by (rule distr_distr[OF G_meas measurable_restrict_P_table[OF \<open>wf_table \<Sigma>\<close>]])
  also have "\<dots> = joint_law \<Sigma> Ys"
    by (simp add: joint_law_def comp_eq)
  finally show ?thesis .
qed

lemma F2_ext_out_law:
  assumes "wf_table \<Sigma>" "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'"
    "is_rv X" "reads_only_rv (dom \<Sigma>) X"
  shows "distr (P_table \<Sigma>') real_err_M X = distr (P_table \<Sigma>) real_err_M X"
proof -
  have finD: "finite (dom \<Sigma>)" using \<open>wf_table \<Sigma>\<close> by (simp add: wf_table_def)
  from F1_factor[OF \<open>is_rv X\<close> finD \<open>reads_only_rv (dom \<Sigma>) X\<close>] obtain g where
    g_meas: "g \<in> measurable (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) real_err_M"
    and g_eq: "\<forall>\<omega>. X \<omega> = g (restrict \<omega> (dom \<Sigma>))" by blast
  have comp_eq: "g \<circ> (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)) = X"
    using g_eq by (auto simp: comp_def fun_eq_iff)
  have "distr (P_table \<Sigma>') real_err_M X =
        distr (P_table \<Sigma>') real_err_M (g \<circ> (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)))"
    by (simp add: comp_eq)
  also have "\<dots> = distr (distr (P_table \<Sigma>') (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)))
                        real_err_M g"
    by (rule distr_distr[symmetric, OF g_meas measurable_restrict_P_table[OF \<open>wf_table \<Sigma>'\<close>]])
  also have "\<dots> = distr (distr (P_table \<Sigma>) (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)))
                        real_err_M g"
    by (simp add: F2_ext_marginal[OF \<open>wf_table \<Sigma>\<close> \<open>wf_table \<Sigma>'\<close> \<open>\<Sigma> \<sqsubseteq> \<Sigma>'\<close> subset_refl])
  also have "\<dots> = distr (P_table \<Sigma>) real_err_M (g \<circ> (\<lambda>\<omega>. restrict \<omega> (dom \<Sigma>)))"
    by (rule distr_distr[OF g_meas measurable_restrict_P_table[OF \<open>wf_table \<Sigma>\<close>]])
  also have "\<dots> = distr (P_table \<Sigma>) real_err_M X"
    by (simp add: comp_eq)
  finally show ?thesis .
qed

section \<open>F3: Pointwise Functions Stay Random Variables\<close>

lemma F3_pointwise:
  assumes "finite T"
    "\<forall>a \<in> set Ys. wf_scalar a \<and> reads_only_scalar T a"
    "h \<in> measurable (PiM {..<length Ys} (\<lambda>_. real_err_M)) real_err_M"
  shows "is_rv (\<lambda>\<omega>. h (restrict (\<lambda>i. at_val (Ys ! i) \<omega>) {..<length Ys})) \<and>
         reads_only_rv T (\<lambda>\<omega>. h (restrict (\<lambda>i. at_val (Ys ! i) \<omega>) {..<length Ys}))"
proof -
  have "\<forall>i. \<exists>g. i < length Ys \<longrightarrow>
          g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and>
          (\<forall>\<omega>. at_val (Ys ! i) \<omega> = g (restrict \<omega> T))"
  proof
    fix i
    show "\<exists>g. i < length Ys \<longrightarrow>
            g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and>
            (\<forall>\<omega>. at_val (Ys ! i) \<omega> = g (restrict \<omega> T))"
    proof (cases "i < length Ys")
      case False
      then show ?thesis by simp
    next
      case True
      then have mem: "Ys ! i \<in> set Ys" by simp
      with assms(2) have wf: "wf_scalar (Ys ! i)" and ro: "reads_only_scalar T (Ys ! i)" by blast+
      show ?thesis
      proof (cases "Ys ! i")
        case (SReal r)
        then show ?thesis
          by (intro exI[of _ "\<lambda>_. r"]) simp_all
      next
        case (SRV X)
        with wf ro have "is_rv X" "reads_only_rv T X" by simp_all
        from F1_factor[OF this(1) \<open>finite T\<close> this(2)] SRV show ?thesis by auto
      qed
    qed
  qed
  then obtain g where
    g_prop: "\<And>i. i < length Ys \<Longrightarrow>
      g i \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and>
      (\<forall>\<omega>. at_val (Ys ! i) \<omega> = g i (restrict \<omega> T))"
    by (metis choice)
  have g_meas: "\<And>i. i < length Ys \<Longrightarrow> g i \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M"
    and g_eq: "\<And>i \<omega>. i < length Ys \<Longrightarrow> at_val (Ys ! i) \<omega> = g i (restrict \<omega> T)"
    using g_prop by blast+

  define S where "S y = restrict (\<lambda>i. g i y) {..<length Ys}" for y
  have S_meas: "S \<in> measurable (PiM T (\<lambda>_. real_err_M)) (PiM {..<length Ys} (\<lambda>_. real_err_M))"
    unfolding S_def by (rule measurable_restrict) (simp add: g_meas)
  define \<phi> where "\<phi> y = h (S y)" for y
  have \<phi>_meas: "\<phi> \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M"
    using measurable_comp[OF S_meas assms(3)] by (simp add: \<phi>_def[abs_def] comp_def)

  have Z_eq: "\<forall>\<omega>. h (restrict (\<lambda>i. at_val (Ys ! i) \<omega>) {..<length Ys}) = \<phi> (restrict \<omega> T)"
  proof
    fix \<omega>
    have "restrict (\<lambda>i. at_val (Ys ! i) \<omega>) {..<length Ys} = S (restrict \<omega> T)"
      unfolding S_def using g_eq by (auto simp: restrict_def fun_eq_iff)
    then show "h (restrict (\<lambda>i. at_val (Ys ! i) \<omega>) {..<length Ys}) = \<phi> (restrict \<omega> T)"
      by (simp add: \<phi>_def)
  qed

  have "is_rv (\<lambda>\<omega>. h (restrict (\<lambda>i. at_val (Ys ! i) \<omega>) {..<length Ys}))"
    unfolding is_rv_def using \<open>finite T\<close> \<phi>_meas Z_eq by blast
  moreover have "reads_only_rv T (\<lambda>\<omega>. h (restrict (\<lambda>i. at_val (Ys ! i) \<omega>) {..<length Ys}))"
    unfolding reads_only_rv_def using Z_eq by metis
  ultimately show ?thesis ..
qed

definition the_or_zero :: "real_err \<Rightarrow> real" where
  "the_or_zero x = (case x of Some r \<Rightarrow> r | None \<Rightarrow> 0)"

lemma measurable_the_or_zero[measurable]:
  "the_or_zero \<in> measurable real_err_M borel"
proof (rule measurableI)
  fix A :: "real set" assume "A \<in> sets borel"
  have "Some -` (the_or_zero -` A \<inter> space real_err_M) = A"
    by (auto simp: the_or_zero_def)
  with \<open>A \<in> sets borel\<close> show "the_or_zero -` A \<inter> space real_err_M \<in> sets real_err_M"
    by simp
qed simp

lemma F3_strict_op:
  shows "(\<lambda>(x, y). strict_op bop x y) \<in> measurable (real_err_M \<Otimes>\<^sub>M real_err_M) real_err_M"
proof -
  let ?M = "real_err_M \<Otimes>\<^sub>M real_err_M"
  have fst_meas[measurable]: "(\<lambda>p. the_or_zero (fst p)) \<in> borel_measurable ?M"
    using measurable_comp[OF measurable_fst measurable_the_or_zero] by (simp add: comp_def)
  have snd_meas[measurable]: "(\<lambda>p. the_or_zero (snd p)) \<in> borel_measurable ?M"
    using measurable_comp[OF measurable_snd measurable_the_or_zero] by (simp add: comp_def)

  have UNIV_sets: "(UNIV :: real_err set) \<in> sets real_err_M"
    using sets.top[of real_err_M] by simp
  let ?D = "({None} \<times> (UNIV :: real_err set)) \<union> ((UNIV :: real_err set) \<times> {None})"
  have D_sets: "?D \<in> sets ?M"
    by (intro sets.Un pair_measureI UNIV_sets sets_real_err_M_None)

  have zero_sets: "{Some (0 :: real)} \<in> sets real_err_M"
  proof -
    have "Some -` {Some (0 :: real)} = {0}" by auto
    then show ?thesis by simp
  qed
  let ?D_div = "?D \<union> ((UNIV :: real_err set) \<times> {Some 0})"
  have D_div_sets: "?D_div \<in> sets ?M"
    by (intro sets.Un D_sets pair_measureI zero_sets UNIV_sets)

  have D_inter: "?D \<inter> space ?M \<in> sets ?M"
    using D_sets by (simp add: space_pair_measure)
  have D_div_inter: "?D_div \<inter> space ?M \<in> sets ?M"
    using D_div_sets by (simp add: space_pair_measure)

  show ?thesis
  proof (cases bop)
    case Add
    have eq: "(\<lambda>(x, y). strict_op Add x y) =
              (\<lambda>p. if p \<in> ?D then None else Some (the_or_zero (fst p) + the_or_zero (snd p)))"
      by (auto simp: fun_eq_iff the_or_zero_def split: option.split)
    have f_meas: "(\<lambda>p. Some (the_or_zero (fst p) + the_or_zero (snd p))) \<in> measurable ?M real_err_M"
      using measurable_comp[OF borel_measurable_add[OF fst_meas snd_meas] measurable_Some]
      by (simp add: comp_def)
    show ?thesis
      unfolding Add eq
      by (rule measurable_If_set[OF _ f_meas D_inter]) simp
  next
    case Sub
    have eq: "(\<lambda>(x, y). strict_op Sub x y) =
              (\<lambda>p. if p \<in> ?D then None else Some (the_or_zero (fst p) - the_or_zero (snd p)))"
      by (auto simp: fun_eq_iff the_or_zero_def split: option.split)
    have f_meas: "(\<lambda>p. Some (the_or_zero (fst p) - the_or_zero (snd p))) \<in> measurable ?M real_err_M"
      using measurable_comp[OF borel_measurable_diff[OF fst_meas snd_meas] measurable_Some]
      by (simp add: comp_def)
    show ?thesis
      unfolding Sub eq
      by (rule measurable_If_set[OF _ f_meas D_inter]) simp
  next
    case Mul
    have eq: "(\<lambda>(x, y). strict_op Mul x y) =
              (\<lambda>p. if p \<in> ?D then None else Some (the_or_zero (fst p) * the_or_zero (snd p)))"
      by (auto simp: fun_eq_iff the_or_zero_def split: option.split)
    have f_meas: "(\<lambda>p. Some (the_or_zero (fst p) * the_or_zero (snd p))) \<in> measurable ?M real_err_M"
      using measurable_comp[OF borel_measurable_times[OF fst_meas snd_meas] measurable_Some]
      by (simp add: comp_def)
    show ?thesis
      unfolding Mul eq
      by (rule measurable_If_set[OF _ f_meas D_inter]) simp
  next
    case Div
    have eq: "(\<lambda>(x, y). strict_op Div x y) =
              (\<lambda>p. if p \<in> ?D_div then None else Some (the_or_zero (fst p) / the_or_zero (snd p)))"
      by (auto simp: fun_eq_iff the_or_zero_def split: option.split)
    have f_meas: "(\<lambda>p. Some (the_or_zero (fst p) / the_or_zero (snd p))) \<in> measurable ?M real_err_M"
      using measurable_comp[OF borel_measurable_divide[OF fst_meas snd_meas] measurable_Some]
      by (simp add: comp_def)
    show ?thesis
      unfolding Div eq
      by (rule measurable_If_set[OF _ f_meas D_div_inter]) simp
  qed
qed

lemma measurable_strict_op_comp:
  assumes "f \<in> measurable M real_err_M" "g \<in> measurable M real_err_M"
  shows "(\<lambda>x. strict_op bop (f x) (g x)) \<in> measurable M real_err_M"
  using measurable_comp[OF measurable_Pair[OF assms] F3_strict_op[of bop]]
  by (simp add: comp_def)

lemma measurable_foldl_strict_op:
  assumes "f0 \<in> measurable M real_err_M"
    "\<And>f. f \<in> set fs \<Longrightarrow> f \<in> measurable M real_err_M"
  shows "(\<lambda>x. foldl (strict_op bop) (f0 x) (map (\<lambda>f. f x) fs)) \<in> measurable M real_err_M"
  using assms
proof (induction fs arbitrary: f0)
  case Nil
  then show ?case by simp
next
  case (Cons f fs)
  have "(\<lambda>x. strict_op bop (f0 x) (f x)) \<in> measurable M real_err_M"
    by (rule measurable_strict_op_comp[OF Cons.prems(1) Cons.prems(2)]) simp
  from Cons.IH[OF this] Cons.prems(2) show ?case by simp
qed

lemma F3_op_RV:
  assumes "finite T1" "finite T2"
    "wf_scalar a" "wf_scalar b"
    "reads_only_scalar T1 a" "reads_only_scalar T2 b"
  shows "wf_scalar (op_scalar a bop b) \<and> reads_only_scalar (T1 \<union> T2) (op_scalar a bop b)"
proof -
  let ?T = "T1 \<union> T2"
  have finT: "finite ?T" using \<open>finite T1\<close> \<open>finite T2\<close> by simp
  have ro_a: "reads_only_scalar ?T a"
    by (rule F1_enlarge_scalar[OF \<open>reads_only_scalar T1 a\<close> Un_upper1])
  have ro_b: "reads_only_scalar ?T b"
    by (rule F1_enlarge_scalar[OF \<open>reads_only_scalar T2 b\<close> Un_upper2])
  let ?Ys = "[a, b]"
  have Ys_ok: "\<forall>c \<in> set ?Ys. wf_scalar c \<and> reads_only_scalar ?T c"
    using \<open>wf_scalar a\<close> \<open>wf_scalar b\<close> ro_a ro_b by simp
  define h :: "(nat \<Rightarrow> real_err) \<Rightarrow> real_err" where
    "h y = strict_op bop (y 0) (y 1)" for y
  have h_meas: "h \<in> measurable (PiM {..<length ?Ys} (\<lambda>_. real_err_M)) real_err_M"
    unfolding h_def
    by (rule measurable_strict_op_comp measurable_component_singleton)+ simp_all
  from F3_pointwise[OF finT Ys_ok h_meas]
  have pw: "is_rv (\<lambda>\<omega>. strict_op bop (at_val a \<omega>) (at_val b \<omega>)) \<and>
            reads_only_rv ?T (\<lambda>\<omega>. strict_op bop (at_val a \<omega>) (at_val b \<omega>))"
    by (simp add: h_def)
  show ?thesis
  proof (cases a; cases b)
    fix x y assume "a = SReal x" "b = SReal y"
    then show ?thesis by simp
  qed (use pw in simp_all)
qed

lemma F3_op_Dot:
  assumes "finite T1" "finite T2"
    "vs \<noteq> []" "length vs = length ws"
    "\<forall>a \<in> set vs. wf_scalar a \<and> reads_only_scalar T1 a"
    "\<forall>b \<in> set ws. wf_scalar b \<and> reads_only_scalar T2 b"
    "op_val (VVec vs) Mul (VVec ws) = Some (VScalar r)"
  shows "wf_scalar r \<and> reads_only_scalar (T1 \<union> T2) r"
proof (cases "(\<forall>v \<in> set vs. is_sreal v) \<and> (\<forall>w \<in> set ws. is_sreal w)")
  case True
  with assms(3,4,7) obtain x where "r = SReal x" by auto
  then show ?thesis by simp
next
  case False
  with assms(3,4,7) have r_eq:
    "r = SRV (\<lambda>\<omega>. strict_sum (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs ws))"
    by auto
  let ?T = "T1 \<union> T2"
  let ?k = "length vs"
  let ?Ys = "vs @ ws"
  have len_Ys: "length ?Ys = 2 * ?k" using \<open>length vs = length ws\<close> by simp
  have finT: "finite ?T" using \<open>finite T1\<close> \<open>finite T2\<close> by simp
  have Ys_ok: "\<forall>a \<in> set ?Ys. wf_scalar a \<and> reads_only_scalar ?T a"
    using assms(5,6) F1_enlarge_scalar[OF _ Un_upper1] F1_enlarge_scalar[OF _ Un_upper2]
    by auto
  define fs :: "((nat \<Rightarrow> real_err) \<Rightarrow> real_err) list" where
    "fs = map (\<lambda>i y. strict_op Mul (y i) (y (?k + i))) [0..<?k]"
  define h :: "(nat \<Rightarrow> real_err) \<Rightarrow> real_err" where
    "h y = strict_sum (map (\<lambda>f. f y) fs)" for y
  have h_meas: "h \<in> measurable (PiM {..<length ?Ys} (\<lambda>_. real_err_M)) real_err_M"
    unfolding h_def strict_sum_def
  proof (rule measurable_foldl_strict_op)
    show "(\<lambda>_. Some 0) \<in> measurable (PiM {..<length ?Ys} (\<lambda>_. real_err_M)) real_err_M"
      by simp
    fix f assume "f \<in> set fs"
    then obtain i where i: "i < ?k" and f: "f = (\<lambda>y. strict_op Mul (y i) (y (?k + i)))"
      unfolding fs_def by auto
    have i1: "i \<in> {..<length ?Ys}" and i2: "?k + i \<in> {..<length ?Ys}"
      using i len_Ys by simp_all
    show "f \<in> measurable (PiM {..<length ?Ys} (\<lambda>_. real_err_M)) real_err_M"
      unfolding f
      by (rule measurable_strict_op_comp measurable_component_singleton i1 i2)+
  qed
  have h_eval: "\<And>\<omega>. h (restrict (\<lambda>i. at_val (?Ys ! i) \<omega>) {..<length ?Ys}) =
                     strict_sum (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs ws)"
  proof -
    fix \<omega>
    have "map (\<lambda>f. f (restrict (\<lambda>i. at_val (?Ys ! i) \<omega>) {..<length ?Ys})) fs =
          map (\<lambda>i. strict_op Mul (at_val (vs ! i) \<omega>) (at_val (ws ! i) \<omega>)) [0..<?k]"
      unfolding fs_def using len_Ys \<open>length vs = length ws\<close>
      by (auto intro!: map_cong simp: nth_append)
    also have "\<dots> = map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs ws"
      using \<open>length vs = length ws\<close> by (intro nth_equalityI) auto
    finally show "h (restrict (\<lambda>i. at_val (?Ys ! i) \<omega>) {..<length ?Ys}) =
                  strict_sum (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs ws)"
      by (simp add: h_def)
  qed
  from F3_pointwise[OF finT Ys_ok h_meas] h_eval r_eq show ?thesis
    by simp
qed

section \<open>F4: New Instances\<close>

lemma extend_table_list_Nil[simp]:
  "extend_table_list \<Sigma> [] = \<Sigma>"
  by (simp add: extend_table_list_def)

lemma extend_table_list_Cons[simp]:
  "extend_table_list \<Sigma> ((s, \<nu>) # entries) = extend_table_list (\<Sigma>(s \<mapsto> \<nu>)) entries"
  by (simp add: extend_table_list_def)

lemma dom_extend_table_list:
  "dom (extend_table_list \<Sigma> entries) = dom \<Sigma> \<union> set (map fst entries)"
proof (induction entries arbitrary: \<Sigma>)
  case Nil
  then show ?case by simp
next
  case (Cons e entries)
  show ?case
    by (cases e) (auto simp: Cons.IH)
qed

lemma extend_table_list_notin:
  "s \<notin> set (map fst entries) \<Longrightarrow> extend_table_list \<Sigma> entries s = \<Sigma> s"
  by (induction entries arbitrary: \<Sigma>) auto

lemma extend_table_list_lookup:
  assumes "distinct (map fst entries)" "(s, \<nu>) \<in> set entries"
  shows "extend_table_list \<Sigma> entries s = Some \<nu>"
  using assms
proof (induction entries arbitrary: \<Sigma>)
  case Nil
  then show ?case by simp
next
  case (Cons e entries)
  obtain s' \<nu>' where e: "e = (s', \<nu>')" by (cases e)
  from Cons.prems(1) e have s'_notin: "s' \<notin> set (map fst entries)" and dist: "distinct (map fst entries)"
    by simp_all
  show ?case
  proof (cases "s = s'")
    case True
    with Cons.prems(2) e s'_notin have "\<nu> = \<nu>'"
      by (auto simp: image_iff)
    with True e s'_notin show ?thesis
      by (simp add: extend_table_list_notin)
  next
    case False
    with Cons.prems(2) e have "(s, \<nu>) \<in> set entries" by auto
    with Cons.IH[OF dist this, of "\<Sigma>(s' \<mapsto> \<nu>')"] e show ?thesis by (simp add: fun_upd_def)
  qed
qed

lemma F4_ext:
  assumes "wf_table \<Sigma>"
    "distinct (map fst entries)"
    "set (map fst entries) \<inter> dom \<Sigma> = {}"
    "\<forall>(s, \<nu>) \<in> set entries. is_err_law \<nu>"
  shows "wf_table (extend_table_list \<Sigma> entries) \<and> \<Sigma> \<sqsubseteq> extend_table_list \<Sigma> entries"
proof
  have fin: "finite (dom (extend_table_list \<Sigma> entries))"
    using \<open>wf_table \<Sigma>\<close> by (simp add: wf_table_def dom_extend_table_list)
  have laws: "\<forall>s \<mu>. extend_table_list \<Sigma> entries s = Some \<mu> \<longrightarrow> is_err_law \<mu>"
  proof (intro allI impI)
    fix s \<mu> assume eq: "extend_table_list \<Sigma> entries s = Some \<mu>"
    show "is_err_law \<mu>"
    proof (cases "s \<in> set (map fst entries)")
      case True
      then obtain \<nu> where mem: "(s, \<nu>) \<in> set entries" by auto
      from extend_table_list_lookup[OF assms(2) mem, of \<Sigma>] eq have "\<mu> = \<nu>" by simp
      with assms(4) mem show ?thesis by auto
    next
      case False
      from extend_table_list_notin[OF False, of \<Sigma>] eq have "\<Sigma> s = Some \<mu>" by simp
      with \<open>wf_table \<Sigma>\<close> show ?thesis unfolding wf_table_def by blast
    qed
  qed
  with fin show "wf_table (extend_table_list \<Sigma> entries)"
    unfolding wf_table_def by blast

  show "\<Sigma> \<sqsubseteq> extend_table_list \<Sigma> entries"
  proof (unfold table_ext_def map_le_def, intro ballI)
    fix s assume "s \<in> dom \<Sigma>"
    with assms(3) have "s \<notin> set (map fst entries)" by auto
    then show "\<Sigma> s = extend_table_list \<Sigma> entries s"
      by (simp add: extend_table_list_notin)
  qed
qed

lemma F4_ext_single:
  assumes "wf_table \<Sigma>" "s \<notin> dom \<Sigma>" "is_err_law \<nu>"
  shows "wf_table (\<Sigma>(s \<mapsto> \<nu>)) \<and> \<Sigma> \<sqsubseteq> \<Sigma>(s \<mapsto> \<nu>)"
  using F4_ext[OF assms(1), of "[(s, \<nu>)]"] assms(2,3) by simp

lemma F4_proj_rv:
  shows "is_rv (proj_inst s) \<and> reads_only_rv {s} (proj_inst s)"
proof
  show "is_rv (proj_inst s)"
    unfolding is_rv_def proj_inst_def
    by (intro exI[of _ "{s}"] exI[of _ "\<lambda>y. y s"] conjI)
       (simp_all add: measurable_component_singleton)
  show "reads_only_rv {s} (proj_inst s)"
    unfolding reads_only_rv_def proj_inst_def
    by (auto dest: fun_cong[where x=s])
qed

lemma F4_joint_law:
  assumes "wf_table \<Sigma>"
    "distinct (map fst entries)"
    "set (map fst entries) \<inter> dom \<Sigma> = {}"
    "\<forall>(s, \<nu>) \<in> set entries. is_err_law \<nu>"
    "\<forall>Y \<in> set Ys. is_rv Y \<and> reads_only_rv (dom \<Sigma>) Y"
  shows "distr (P_table (extend_table_list \<Sigma> entries))
           (PiM {..<length Ys} (\<lambda>_. real_err_M) \<Otimes>\<^sub>M PiM {..<length entries} (\<lambda>_. real_err_M))
           (\<lambda>\<omega>. (joint_map Ys \<omega>, joint_map (map (\<lambda>(s, _). proj_inst s) entries) \<omega>)) =
         joint_law \<Sigma> Ys \<Otimes>\<^sub>M PiM {..<length entries} (\<lambda>i. snd (entries ! i))"
proof -
  let ?\<Sigma>' = "extend_table_list \<Sigma> entries"
  let ?Zs = "map (\<lambda>(s, _). proj_inst s) entries"
  let ?S = "set (map fst entries)"
  let ?I = "{..<length entries}"

  from F4_ext[OF assms(1-4)] have wf': "wf_table ?\<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> ?\<Sigma>'" by blast+
  have finD: "finite (dom \<Sigma>)" using \<open>wf_table \<Sigma>\<close> by (simp add: wf_table_def)
  have finS: "finite ?S" by simp
  have disj: "dom \<Sigma> \<inter> ?S = {}" using assms(3) by auto
  have lenZ: "length ?Zs = length entries" by simp

  have Zs_ok: "\<forall>Z \<in> set ?Zs. is_rv Z \<and> reads_only_rv ?S Z"
  proof
    fix Z assume "Z \<in> set ?Zs"
    then obtain s \<nu> where mem: "(s, \<nu>) \<in> set entries" and Z: "Z = proj_inst s" by auto
    have "s \<in> ?S" using mem by (auto intro: rev_image_eqI)
    with F4_proj_rv[of s] Z show "is_rv Z \<and> reads_only_rv ?S Z"
      by (auto intro: F1_enlarge_rv)
  qed

  have step1:
    "distr (P_table ?\<Sigma>')
       (PiM {..<length Ys} (\<lambda>_. real_err_M) \<Otimes>\<^sub>M PiM ?I (\<lambda>_. real_err_M))
       (\<lambda>\<omega>. (joint_map Ys \<omega>, joint_map ?Zs \<omega>)) =
     joint_law ?\<Sigma>' Ys \<Otimes>\<^sub>M joint_law ?\<Sigma>' ?Zs"
    using F2_indep_rv[OF wf' finD finS disj assms(5) Zs_ok] lenZ by simp

  have step2: "joint_law ?\<Sigma>' Ys = joint_law \<Sigma> Ys"
    by (rule F2_ext_joint_law[OF \<open>wf_table \<Sigma>\<close> wf' ext assms(5)])

  have step3: "joint_law ?\<Sigma>' ?Zs = PiM ?I (\<lambda>i. snd (entries ! i))"
  proof -
    let ?f = "\<lambda>i. fst (entries ! i)"
    have inj_f: "inj_on ?f ?I"
      using \<open>distinct (map fst entries)\<close>
      by (auto simp: inj_on_def distinct_conv_nth)
    have hat_eq: "\<And>i. i \<in> ?I \<Longrightarrow> hat_table ?\<Sigma>' (?f i) = snd (entries ! i)"
    proof -
      fix i assume "i \<in> ?I"
      then have i: "i < length entries" by simp
      then have "(fst (entries ! i), snd (entries ! i)) \<in> set entries"
        by (simp add: nth_mem)
      from extend_table_list_lookup[OF assms(2) this, of \<Sigma>]
      show "hat_table ?\<Sigma>' (?f i) = snd (entries ! i)"
        by (simp add: hat_table_def)
    qed
    have sets_eq: "sets (PiM ?I (\<lambda>i. hat_table ?\<Sigma>' (?f i))) = sets (PiM ?I (\<lambda>_. real_err_M))"
      by (rule sets_PiM_cong) (simp_all add: sets_hat_table[OF wf'])
    have map_eq: "joint_map ?Zs = (\<lambda>\<omega>. restrict (\<lambda>i. \<omega> (?f i)) ?I)"
      by (auto simp: joint_map_def restrict_def fun_eq_iff proj_inst_def case_prod_beta)

    have "joint_law ?\<Sigma>' ?Zs = distr (P_table ?\<Sigma>') (PiM ?I (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict (\<lambda>i. \<omega> (?f i)) ?I)"
      by (simp add: joint_law_def lenZ map_eq)
    also have "\<dots> = distr (PiM UNIV (hat_table ?\<Sigma>')) (PiM ?I (\<lambda>i. hat_table ?\<Sigma>' (?f i)))
                          (\<lambda>\<omega>. restrict (\<lambda>i. \<omega> (?f i)) ?I)"
      unfolding P_table_def by (rule distr_cong[OF refl sets_eq[symmetric] refl])
    also have "\<dots> = PiM ?I (\<lambda>i. hat_table ?\<Sigma>' (?f i))"
      by (rule distr_PiM_reindex[OF prob_space_hat_table[OF wf'] inj_f]) simp
    also have "\<dots> = PiM ?I (\<lambda>i. snd (entries ! i))"
      by (rule PiM_cong[OF refl]) (simp add: hat_eq)
    finally show ?thesis .
  qed

  show ?thesis
    using step1 step2 step3 by simp
qed

lemma is_err_law_out_law:
  assumes "wf_table \<Sigma>" "wf_scalar a"
  shows "is_err_law (out_law \<Sigma> a)"
proof (cases a)
  case (SReal r)
  then show ?thesis by simp
next
  case (SRV X)
  with \<open>wf_scalar a\<close> have "is_rv X" by simp
  have "prob_space (distr (P_table \<Sigma>) real_err_M X)"
    by (rule prob_space.prob_space_distr[OF prob_space_P_table[OF \<open>wf_table \<Sigma>\<close>]
                                            is_rv_measurable_P_table[OF \<open>wf_table \<Sigma>\<close> \<open>is_rv X\<close>]])
  with SRV show ?thesis by (simp add: is_err_law_def)
qed

end
