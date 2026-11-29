theory Foundations
  imports BigStep
begin

section \<open>F1: Random Variables as Functions of What They Read\<close>

lemma F1_factor:
  assumes "is_rv X" "finite T" "reads_only_rv T X"
  shows "\<exists>g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M. \<forall>\<omega>. X \<omega> = g (restrict \<omega> T)"
  sorry

lemma F1_enlarge_rv:
  assumes "reads_only_rv T X" "T \<subseteq> T'"
  shows "reads_only_rv T' X"
  sorry

lemma F1_enlarge_scalar:
  assumes "reads_only_scalar T a" "T \<subseteq> T'"
  shows "reads_only_scalar T' a"
  sorry

lemma F1_enlarge:
  assumes "reads_only_val T v" "T \<subseteq> T'"
  shows "reads_only_val T' v"
  sorry

section \<open>F2: Product Laws\<close>

lemma F2_marginal:
  assumes "wf_table \<Sigma>" "finite T"
  shows "distr (P_table \<Sigma>) (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T) = PiM T (hat_table \<Sigma>)"
  sorry

lemma F2_disjoint_blocks:
  assumes "wf_table \<Sigma>" "finite T1" "finite T2" "T1 \<inter> T2 = {}"
  shows "distr (P_table \<Sigma>) (PiM T1 (\<lambda>_. real_err_M) \<Otimes>\<^sub>M PiM T2 (\<lambda>_. real_err_M))
           (\<lambda>\<omega>. (restrict \<omega> T1, restrict \<omega> T2)) =
         distr (P_table \<Sigma>) (PiM T1 (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T1) \<Otimes>\<^sub>M
         distr (P_table \<Sigma>) (PiM T2 (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T2)"
  sorry

lemma F2_indep_rv:
  assumes "wf_table \<Sigma>" "finite T1" "finite T2" "T1 \<inter> T2 = {}"
    "\<forall>Y \<in> set Ys. is_rv Y \<and> reads_only_rv T1 Y"
    "\<forall>Z \<in> set Zs. is_rv Z \<and> reads_only_rv T2 Z"
  shows "distr (P_table \<Sigma>) (PiM {..<length Ys} (\<lambda>_. real_err_M) \<Otimes>\<^sub>M PiM {..<length Zs} (\<lambda>_. real_err_M))
           (\<lambda>\<omega>. (joint_map Ys \<omega>, joint_map Zs \<omega>)) =
         joint_law \<Sigma> Ys \<Otimes>\<^sub>M joint_law \<Sigma> Zs"
  sorry

lemma F2_ext_marginal:
  assumes "wf_table \<Sigma>" "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'" "T \<subseteq> dom \<Sigma>"
  shows "distr (P_table \<Sigma>') (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T) =
         distr (P_table \<Sigma>) (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T)"
  sorry

lemma F2_ext_joint_law:
  assumes "wf_table \<Sigma>" "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'"
    "\<forall>Y \<in> set Ys. is_rv Y \<and> reads_only_rv (dom \<Sigma>) Y"
  shows "joint_law \<Sigma>' Ys = joint_law \<Sigma> Ys"
  sorry

lemma F2_ext_out_law:
  assumes "wf_table \<Sigma>" "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'"
    "is_rv X" "reads_only_rv (dom \<Sigma>) X"
  shows "distr (P_table \<Sigma>') real_err_M X = distr (P_table \<Sigma>) real_err_M X"
  sorry

section \<open>F3: Pointwise Functions Stay Random Variables\<close>

lemma F3_pointwise:
  assumes "finite T"
    "\<forall>a \<in> set Ys. wf_scalar a \<and> reads_only_scalar T a"
    "h \<in> measurable (PiM {..<length Ys} (\<lambda>_. real_err_M)) real_err_M"
  shows "is_rv (\<lambda>\<omega>. h (restrict (\<lambda>i. at_val (Ys ! i) \<omega>) {..<length Ys})) \<and>
         reads_only_rv T (\<lambda>\<omega>. h (restrict (\<lambda>i. at_val (Ys ! i) \<omega>) {..<length Ys}))"
  sorry

lemma F3_strict_op:
  shows "(\<lambda>(x, y). strict_op bop x y) \<in> measurable (real_err_M \<Otimes>\<^sub>M real_err_M) real_err_M"
  sorry

lemma F3_op_RV:
  assumes "finite T1" "finite T2"
    "wf_scalar a" "wf_scalar b"
    "reads_only_scalar T1 a" "reads_only_scalar T2 b"
  shows "wf_scalar (op_scalar a bop b) \<and> reads_only_scalar (T1 \<union> T2) (op_scalar a bop b)"
  sorry

lemma F3_op_Dot:
  assumes "finite T1" "finite T2"
    "vs \<noteq> []" "length vs = length ws"
    "\<forall>a \<in> set vs. wf_scalar a \<and> reads_only_scalar T1 a"
    "\<forall>b \<in> set ws. wf_scalar b \<and> reads_only_scalar T2 b"
    "op_val (VVec vs) Mul (VVec ws) = Some (VScalar r)"
  shows "wf_scalar r \<and> reads_only_scalar (T1 \<union> T2) r"
  sorry

section \<open>F4: New Instances\<close>

lemma F4_ext:
  assumes "wf_table \<Sigma>"
    "distinct (map fst entries)"
    "set (map fst entries) \<inter> dom \<Sigma> = {}"
    "\<forall>(s, \<nu>) \<in> set entries. is_err_law \<nu>"
  shows "wf_table (extend_table_list \<Sigma> entries) \<and> \<Sigma> \<sqsubseteq> extend_table_list \<Sigma> entries"
  sorry

lemma F4_ext_single:
  assumes "wf_table \<Sigma>" "s \<notin> dom \<Sigma>" "is_err_law \<nu>"
  shows "wf_table (\<Sigma>(s \<mapsto> \<nu>)) \<and> \<Sigma> \<sqsubseteq> \<Sigma>(s \<mapsto> \<nu>)"
  sorry

lemma F4_proj_rv:
  shows "is_rv (proj_inst s) \<and> reads_only_rv {s} (proj_inst s)"
  sorry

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
  sorry

lemma is_err_law_out_law:
  assumes "wf_table \<Sigma>" "wf_scalar a"
  shows "is_err_law (out_law \<Sigma> a)"
  sorry

end
