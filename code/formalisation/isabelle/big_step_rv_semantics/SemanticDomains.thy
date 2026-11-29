theory SemanticDomains
  imports Types
begin

section \<open>Failure Value and Error Laws\<close>

type_synonym real_err = "real option"

definition real_err_M :: "real_err measure" where
  "real_err_M = sigma UNIV {B. Some -` B \<in> sets borel}"

lemma sigma_algebra_real_err:
  "sigma_algebra UNIV {B :: real_err set. Some -` B \<in> sets borel}"
proof (unfold sigma_algebra_iff2, intro conjI ballI allI impI)
  show "{B :: real_err set. Some -` B \<in> sets borel} \<subseteq> Pow UNIV"
    by simp
  show "{} \<in> {B :: real_err set. Some -` B \<in> sets borel}"
    by simp
next
  fix A :: "real_err set"
  assume "A \<in> {B :: real_err set. Some -` B \<in> sets borel}"
  then have "Some -` A \<in> sets borel" by simp
  then have c: "space borel - Some -` A \<in> sets borel" by blast
  have "Some -` (UNIV - A) = space borel - Some -` A" by auto
  with c show "UNIV - A \<in> {B :: real_err set. Some -` B \<in> sets borel}" by simp
next
  fix A :: "nat \<Rightarrow> real_err set"
  assume "range A \<subseteq> {B :: real_err set. Some -` B \<in> sets borel}"
  then have "\<And>i. Some -` A i \<in> sets borel" by auto
  then have "(\<Union>i. Some -` A i) \<in> sets borel" by blast
  moreover have "Some -` (\<Union>i. A i) = (\<Union>i. Some -` A i)" by blast
  ultimately show "(\<Union>i. A i) \<in> {B :: real_err set. Some -` B \<in> sets borel}" by simp
qed

lemma space_real_err_M[simp]: "space real_err_M = UNIV"
  unfolding real_err_M_def by simp

lemma sets_real_err_M: "sets real_err_M = {B. Some -` B \<in> sets borel}"
  unfolding real_err_M_def
  using sigma_algebra.sigma_sets_eq[OF sigma_algebra_real_err]
  by (simp add: sets_measure_of)

lemma sets_real_err_M_iff[simp]: "B \<in> sets real_err_M \<longleftrightarrow> Some -` B \<in> sets borel"
  by (simp add: sets_real_err_M)

lemma measurable_Some[measurable]: "Some \<in> measurable borel real_err_M"
  by (rule measurableI) auto

lemma measurable_real_err_Some[measurable]:
  assumes "sets \<nu> = sets borel"
  shows "Some \<in> measurable \<nu> real_err_M"
  using assms sets_eq_imp_space_eq[OF assms]
  by (intro measurableI) auto

lemma sets_real_err_M_None[simp]: "{None} \<in> sets real_err_M"
proof -
  have "Some -` {None :: real_err} = {}" by auto
  then show ?thesis by simp
qed

lemma sets_real_err_M_Some_image[simp]:
  assumes "A \<in> sets borel"
  shows "Some ` A \<in> sets real_err_M"
proof -
  have "Some -` (Some ` A) = A" by (auto simp: inj_image_mem_iff)
  with assms show ?thesis by simp
qed

definition is_err_law :: "real_err measure \<Rightarrow> bool" where
  "is_err_law \<mu> \<longleftrightarrow> prob_space \<mu> \<and> sets \<mu> = sets real_err_M"

definition embed_real_law :: "real measure \<Rightarrow> real_err measure" where
  "embed_real_law \<nu> = distr \<nu> real_err_M Some"

definition delta_err :: "real_err \<Rightarrow> real_err measure" where
  "delta_err r = return real_err_M r"

lemma is_err_law_embed_real_law:
  assumes "is_real_law \<nu>"
  shows "is_err_law (embed_real_law \<nu>)"
proof -
  interpret prob_space \<nu>
    using assms by (simp add: is_real_law_def)
  have "Some \<in> measurable \<nu> real_err_M"
    using assms by (simp add: is_real_law_def measurable_real_err_Some)
  then have "prob_space (distr \<nu> real_err_M Some)"
    by (rule prob_space_distr)
  then show ?thesis
    by (simp add: is_err_law_def embed_real_law_def)
qed

lemma is_err_law_delta_err[simp]: "is_err_law (delta_err r)"
  unfolding is_err_law_def delta_err_def
  by (simp add: prob_space_return)

section \<open>Law Tables and Product Law\<close>

type_synonym law_table = "nat \<Rightarrow> real_err measure option"

definition wf_table :: "law_table \<Rightarrow> bool" where
  "wf_table \<Sigma> \<longleftrightarrow> finite (dom \<Sigma>) \<and> (\<forall>s \<mu>. \<Sigma> s = Some \<mu> \<longrightarrow> is_err_law \<mu>)"

definition table_ext :: "law_table \<Rightarrow> law_table \<Rightarrow> bool" (infix "\<sqsubseteq>" 50) where
  "table_ext \<Sigma> \<Sigma>' \<longleftrightarrow> \<Sigma> \<subseteq>\<^sub>m \<Sigma>'"

lemma table_ext_refl[simp]: "\<Sigma> \<sqsubseteq> \<Sigma>"
  by (simp add: table_ext_def map_le_refl)

lemma table_ext_trans: "\<Sigma> \<sqsubseteq> \<Sigma>' \<Longrightarrow> \<Sigma>' \<sqsubseteq> \<Sigma>'' \<Longrightarrow> \<Sigma> \<sqsubseteq> \<Sigma>''"
  unfolding table_ext_def by (rule map_le_trans)

lemma table_ext_dom: "\<Sigma> \<sqsubseteq> \<Sigma>' \<Longrightarrow> dom \<Sigma> \<subseteq> dom \<Sigma>'"
  unfolding table_ext_def by (rule map_le_implies_dom_le)

definition fresh_inst :: "law_table \<Rightarrow> nat" where
  "fresh_inst \<Sigma> = (LEAST s. s \<notin> dom \<Sigma>)"

lemma fresh_inst_notin_dom:
  assumes "finite (dom \<Sigma>)"
  shows "fresh_inst \<Sigma> \<notin> dom \<Sigma>"
proof -
  have "\<exists>s::nat. s \<notin> dom \<Sigma>"
    using assms finite_subset by (metis ex_new_if_finite infinite_UNIV_nat)
  then show ?thesis
    unfolding fresh_inst_def by (rule LeastI_ex)
qed

definition hat_table :: "law_table \<Rightarrow> nat \<Rightarrow> real_err measure" where
  "hat_table \<Sigma> i = (case \<Sigma> i of Some \<mu> \<Rightarrow> \<mu> | None \<Rightarrow> delta_err (Some 0))"

lemma is_err_law_hat_table:
  assumes "wf_table \<Sigma>"
  shows "is_err_law (hat_table \<Sigma> i)"
  using assms unfolding wf_table_def hat_table_def
  by (cases "\<Sigma> i") auto

type_synonym outcome = "nat \<Rightarrow> real_err"

definition P_table :: "law_table \<Rightarrow> outcome measure" where
  "P_table \<Sigma> = PiM UNIV (hat_table \<Sigma>)"

lemma prob_space_P_table:
  assumes "wf_table \<Sigma>"
  shows "prob_space (P_table \<Sigma>)"
  unfolding P_table_def
  by (rule prob_space_PiM) (use is_err_law_hat_table[OF assms] in \<open>simp add: is_err_law_def\<close>)

lemma space_P_table[simp]:
  assumes "wf_table \<Sigma>"
  shows "space (P_table \<Sigma>) = UNIV"
proof -
  have "\<And>i. space (hat_table \<Sigma> i) = UNIV"
    using is_err_law_hat_table[OF assms]
    by (simp add: is_err_law_def sets_eq_imp_space_eq)
  then show ?thesis
    unfolding P_table_def space_PiM by simp
qed

section \<open>Random Variables, Values, and States\<close>

definition reads_only_rv :: "nat set \<Rightarrow> (outcome \<Rightarrow> real_err) \<Rightarrow> bool" where
  "reads_only_rv T X \<longleftrightarrow> (\<forall>\<omega> \<omega>'. restrict \<omega> T = restrict \<omega>' T \<longrightarrow> X \<omega> = X \<omega>')"

definition is_rv :: "(outcome \<Rightarrow> real_err) \<Rightarrow> bool" where
  "is_rv X \<longleftrightarrow>
    (\<exists>T g. finite T \<and> g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and>
           (\<forall>\<omega>. X \<omega> = g (restrict \<omega> T)))"

definition proj_inst :: "nat \<Rightarrow> outcome \<Rightarrow> real_err" where
  "proj_inst s \<omega> = \<omega> s"

datatype scalar_val =
  SReal real_err
| SRV "outcome \<Rightarrow> real_err"

datatype val =
  VScalar scalar_val
| VVec "scalar_val list"

fun is_real_val :: "val \<Rightarrow> bool" where
  "is_real_val (VScalar (SReal _)) = True"
| "is_real_val _ = False"

fun is_scalar_val :: "val \<Rightarrow> bool" where
  "is_scalar_val (VScalar _) = True"
| "is_scalar_val (VVec _) = False"

fun reads_only_scalar :: "nat set \<Rightarrow> scalar_val \<Rightarrow> bool" where
  "reads_only_scalar _ (SReal _) = True"
| "reads_only_scalar T (SRV X) = reads_only_rv T X"

fun reads_only_val :: "nat set \<Rightarrow> val \<Rightarrow> bool" where
  "reads_only_val T (VScalar a) = reads_only_scalar T a"
| "reads_only_val T (VVec vs) = (\<forall>a \<in> set vs. reads_only_scalar T a)"

fun wf_scalar :: "scalar_val \<Rightarrow> bool" where
  "wf_scalar (SReal _) = True"
| "wf_scalar (SRV X) = is_rv X"

fun wf_val :: "val \<Rightarrow> bool" where
  "wf_val (VScalar a) = wf_scalar a"
| "wf_val (VVec vs) = (vs \<noteq> [] \<and> (\<forall>a \<in> set vs. wf_scalar a))"

fun at_val :: "scalar_val \<Rightarrow> outcome \<Rightarrow> real_err" where
  "at_val (SReal r) _ = r"
| "at_val (SRV X) \<omega> = X \<omega>"

fun out_law :: "law_table \<Rightarrow> scalar_val \<Rightarrow> real_err measure" where
  "out_law _ (SReal r) = delta_err r"
| "out_law \<Sigma> (SRV X) = distr (P_table \<Sigma>) real_err_M X"

type_synonym val_env = "vname \<Rightarrow> val option"

definition wf_state :: "val_env \<Rightarrow> law_table \<Rightarrow> bool" where
  "wf_state \<eta> \<Sigma> \<longleftrightarrow>
    finite (dom \<eta>) \<and> wf_table \<Sigma> \<and>
    (\<forall>x v. \<eta> x = Some v \<longrightarrow> wf_val v \<and> reads_only_val (dom \<Sigma>) v)"

section \<open>Runtime Typing and Agreement\<close>

fun scalar_has_type :: "law_table \<Rightarrow> scalar_val \<Rightarrow> scalar_ty \<Rightarrow> bool" where
  "scalar_has_type _ (SReal _) TReal = True"
| "scalar_has_type \<Sigma> (SRV X) TDist = (is_rv X \<and> reads_only_rv (dom \<Sigma>) X)"
| "scalar_has_type _ _ _ = False"

fun val_has_type :: "law_table \<Rightarrow> val \<Rightarrow> ty \<Rightarrow> bool" where
  "val_has_type \<Sigma> (VScalar a) (TScalar \<alpha>) = scalar_has_type \<Sigma> a \<alpha>"
| "val_has_type \<Sigma> (VVec vs) (TVec \<alpha>s) = (vs \<noteq> [] \<and> list_all2 (scalar_has_type \<Sigma>) vs \<alpha>s)"
| "val_has_type _ _ _ = False"

definition state_agrees :: "val_env \<Rightarrow> law_table \<Rightarrow> ty_env \<Rightarrow> bool" where
  "state_agrees \<eta> \<Sigma> \<Gamma> \<longleftrightarrow>
    wf_table \<Sigma> \<and> finite (dom \<Gamma>) \<and> dom \<eta> = dom \<Gamma> \<and>
    (\<forall>x \<tau>. \<Gamma> x = Some \<tau> \<longrightarrow> (\<exists>v. \<eta> x = Some v \<and> val_has_type \<Sigma> v \<tau>))"

lemma val_has_type_imp_wf:
  assumes "val_has_type \<Sigma> v \<tau>"
  shows "wf_val v \<and> reads_only_val (dom \<Sigma>) v"
  using assms
proof (cases v; cases \<tau>)
  fix a \<alpha>
  assume "v = VScalar a" "\<tau> = TScalar \<alpha>" "val_has_type \<Sigma> v \<tau>"
  then show ?thesis by (cases a; cases \<alpha>) simp_all
next
  fix vs \<alpha>s
  assume "v = VVec vs" "\<tau> = TVec \<alpha>s" "val_has_type \<Sigma> v \<tau>"
  then have "vs \<noteq> []" and all: "list_all2 (scalar_has_type \<Sigma>) vs \<alpha>s" by simp_all
  have "\<forall>a \<in> set vs. wf_scalar a \<and> reads_only_scalar (dom \<Sigma>) a"
  proof
    fix a assume "a \<in> set vs"
    then obtain i where i: "i < length vs" "vs ! i = a" by (meson in_set_conv_nth)
    with all have "scalar_has_type \<Sigma> a (\<alpha>s ! i)"
      by (auto simp: list_all2_conv_all_nth)
    then show "wf_scalar a \<and> reads_only_scalar (dom \<Sigma>) a"
      by (cases a; cases "\<alpha>s ! i") simp_all
  qed
  with \<open>v = VVec vs\<close> \<open>vs \<noteq> []\<close> show ?thesis by simp
qed simp_all

lemma state_agrees_imp_wf_state:
  assumes "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "wf_state \<eta> \<Sigma>"
proof -
  from assms have wf: "wf_table \<Sigma>" and fin: "finite (dom \<Gamma>)" and dom_eq: "dom \<eta> = dom \<Gamma>"
    and typed: "\<And>x \<tau>. \<Gamma> x = Some \<tau> \<Longrightarrow> \<exists>v. \<eta> x = Some v \<and> val_has_type \<Sigma> v \<tau>"
    unfolding state_agrees_def by auto
  have "\<forall>x v. \<eta> x = Some v \<longrightarrow> wf_val v \<and> reads_only_val (dom \<Sigma>) v"
  proof (intro allI impI)
    fix x v assume "\<eta> x = Some v"
    then have "x \<in> dom \<eta>" by blast
    with dom_eq obtain \<tau> where "\<Gamma> x = Some \<tau>" by (auto simp: dom_def)
    from typed[OF this] \<open>\<eta> x = Some v\<close> have "val_has_type \<Sigma> v \<tau>" by simp
    then show "wf_val v \<and> reads_only_val (dom \<Sigma>) v"
      by (rule val_has_type_imp_wf)
  qed
  with wf fin dom_eq show ?thesis
    unfolding wf_state_def by simp
qed

section \<open>Joint-Law Helpers for Foundations\<close>

definition joint_map :: "(outcome \<Rightarrow> real_err) list \<Rightarrow> outcome \<Rightarrow> nat \<Rightarrow> real_err" where
  "joint_map Ys \<omega> = restrict (\<lambda>i. (Ys ! i) \<omega>) {..<length Ys}"

definition joint_law :: "law_table \<Rightarrow> (outcome \<Rightarrow> real_err) list \<Rightarrow> (nat \<Rightarrow> real_err) measure" where
  "joint_law \<Sigma> Ys = distr (P_table \<Sigma>) (PiM {..<length Ys} (\<lambda>_. real_err_M)) (joint_map Ys)"

definition extend_table_list :: "law_table \<Rightarrow> (nat \<times> real_err measure) list \<Rightarrow> law_table" where
  "extend_table_list \<Sigma> entries = foldl (\<lambda>t (s, \<nu>). t(s \<mapsto> \<nu>)) \<Sigma> entries"

end
