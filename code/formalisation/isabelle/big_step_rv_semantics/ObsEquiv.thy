theory ObsEquiv
  imports TypeSafety
begin

text \<open>
  State shapes, observational equivalence (\<open>\<approx>\<close>), and primitive
  observation-preserving state transitions (A2).

  An observation \<open>obs (\<eta>, \<Sigma>)\<close> pairs the deterministic variable shape map
  (\<open>shape_env \<eta>\<close>) with the joint pushforward law (\<open>obs_law \<eta> \<Sigma>\<close>) of all
  stochastic positions in \<open>\<eta>\<close>. This theory establishes the primitive
  observation-preserving steps: forgetting variables (\<open>obs_equiv_forgetting\<close>,
  \<open>obs_equiv_forget_fresh\<close>), computing deterministic measurable functions of
  existing positions (\<open>obs_equiv_computing\<close>), adjoining independent fresh
  instances (\<open>obs_equiv_new_instances\<close>), replacing bindings
  (\<open>obs_equiv_replace_var\<close>), and constructing/projecting vectors
  (\<open>obs_equiv_singleton_vec\<close>, \<open>obs_equiv_cons_vec\<close>, \<open>obs_equiv_extract_vec\<close>).
\<close>

section \<open>Observations and Observation Equivalence\<close>

text \<open>
  Static shapes of scalar/vector values and environments, stochastic position
  tuples, and the joint observable law \<open>obs_law\<close> defining \<open>(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)\<close>.
\<close>

datatype scalar_shape = ShReal real_err | ShRV
datatype val_shape = ShScalar scalar_shape | ShVec "scalar_shape list"
type_synonym state_shape = "vname \<Rightarrow> val_shape option"
type_synonym pos = "vname \<times> nat"

fun shape_scalar :: "scalar_val \<Rightarrow> scalar_shape" where
  "shape_scalar (SReal r) = ShReal r"
| "shape_scalar (SRV _) = ShRV"

fun shape_val :: "val \<Rightarrow> val_shape" where
  "shape_val (VScalar a) = ShScalar (shape_scalar a)"
| "shape_val (VVec vs) = ShVec (map shape_scalar vs)"

definition shape_env :: "val_env \<Rightarrow> state_shape" where
  "shape_env \<eta> x = map_option shape_val (\<eta> x)"

\<comment> \<open>Temporary alias for downstream Validator.thy until Wave C.\<close>
abbreviation sh :: "val_env \<Rightarrow> state_shape" where
  "sh \<equiv> shape_env"

lemmas sh_def = shape_env_def

fun val_rv_pos :: "val \<Rightarrow> nat set" where
  "val_rv_pos (VScalar (SReal _)) = {}"
| "val_rv_pos (VScalar (SRV _)) = {0}"
| "val_rv_pos (VVec vs) = {j. j < length vs \<and> \<not> is_sreal (vs ! j)}"

definition rv_pos :: "val_env \<Rightarrow> pos set" where
  "rv_pos \<eta> = {(x, j). \<exists>v. \<eta> x = Some v \<and> j \<in> val_rv_pos v}"

fun val_at_pos :: "val \<Rightarrow> nat \<Rightarrow> scalar_val" where
  "val_at_pos (VScalar a) _ = a"
| "val_at_pos (VVec vs) j = vs ! j"

definition env_rv_tuple :: "val_env \<Rightarrow> outcome \<Rightarrow> pos \<Rightarrow> real_err" where
  "env_rv_tuple \<eta> \<omega> = restrict (\<lambda>q. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) (rv_pos \<eta>)"

definition obs_law :: "val_env \<Rightarrow> law_table \<Rightarrow> (pos \<Rightarrow> real_err) measure" where
  "obs_law \<eta> \<Sigma> = distr (P_table \<Sigma>) (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)) (env_rv_tuple \<eta>)"

definition obs :: "val_env \<times> law_table \<Rightarrow> state_shape \<times> (pos \<Rightarrow> real_err) measure" where
  "obs S = (shape_env (fst S), obs_law (fst S) (snd S))"

definition obs_equiv :: "val_env \<times> law_table \<Rightarrow> val_env \<times> law_table \<Rightarrow> bool" (infix "\<approx>" 50) where
  "S1 \<approx> S2 \<longleftrightarrow> obs S1 = obs S2"

definition val_rv_tuple :: "val \<Rightarrow> outcome \<Rightarrow> nat \<Rightarrow> real_err" where
  "val_rv_tuple v \<omega> = restrict (\<lambda>j. at_val (val_at_pos v j) \<omega>) (val_rv_pos v)"

definition val_rv_law :: "law_table \<Rightarrow> val \<Rightarrow> (nat \<Rightarrow> real_err) measure" where
  "val_rv_law \<Sigma> v = distr (P_table \<Sigma>) (PiM (val_rv_pos v) (\<lambda>_. real_err_M)) (val_rv_tuple v)"

lemma shape_scalar_eq_is_sreal:
  "shape_scalar a = shape_scalar b \<Longrightarrow> is_sreal a \<longleftrightarrow> is_sreal b"
  by (cases a; cases b) simp_all

lemma shape_scalar_is_sreal_eq:
  "shape_scalar a = shape_scalar b \<Longrightarrow> is_sreal a \<Longrightarrow> a = b"
  by (cases a; cases b) simp_all

lemma shape_scalar_op_scalar:
  "shape_scalar a1 = shape_scalar a2 \<Longrightarrow> shape_scalar b1 = shape_scalar b2 \<Longrightarrow>
   shape_scalar (op_scalar a1 bop b1) = shape_scalar (op_scalar a2 bop b2)"
  by (cases a1; cases a2; cases b1; cases b2) simp_all

lemma shape_val_VVec_eq_len:
  "shape_val (VVec xs) = shape_val (VVec ys) \<Longrightarrow> length xs = length ys"
  by (metis length_map shape_val.simps(2) val_shape.inject(2))

lemma map_shape_scalar_nth:
  "map shape_scalar xs = map shape_scalar ys \<Longrightarrow> j < length xs \<Longrightarrow>
   shape_scalar (xs ! j) = shape_scalar (ys ! j)"
  by (metis map_eq_imp_length_eq nth_map)

lemma shape_val_map2_op:
  assumes l1: "length vs1 = length ws1" and l2: "length vs1 = length vs2" and l3: "length ws1 = length ws2"
    and sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
    and sb: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (ws1 ! j) = shape_scalar (ws2 ! j)"
  shows "shape_val (VVec (map2 (\<lambda>a b. op_scalar a bop b) vs1 ws1)) =
         shape_val (VVec (map2 (\<lambda>a b. op_scalar a bop b) vs2 ws2))"
proof -
  let ?xs = "map shape_scalar (map2 (\<lambda>a b. op_scalar a bop b) vs1 ws1)"
  let ?ys = "map shape_scalar (map2 (\<lambda>a b. op_scalar a bop b) vs2 ws2)"
  have "?xs = ?ys"
  proof (rule nth_equalityI)
    show "length ?xs = length ?ys" using l1 l2 l3 by simp
  next
    fix i assume "i < length ?xs"
    with l1 l2 l3 have i: "i < length vs1" "i < length ws1" "i < length vs2" "i < length ws2" by simp_all
    from i show "?xs ! i = ?ys ! i"
      by (simp add: shape_scalar_op_scalar[OF sa[OF i(1)] sb[OF i(1)]])
  qed
  thus ?thesis by simp
qed

lemma shape_val_map_op:
  assumes l2: "length vs1 = length vs2" and sc: "shape_scalar c1 = shape_scalar c2"
    and sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
  shows "shape_val (VVec (map (\<lambda>a. op_scalar a bop c1) vs1)) =
         shape_val (VVec (map (\<lambda>a. op_scalar a bop c2) vs2))"
proof -
  let ?xs = "map shape_scalar (map (\<lambda>a. op_scalar a bop c1) vs1)"
  let ?ys = "map shape_scalar (map (\<lambda>a. op_scalar a bop c2) vs2)"
  have "?xs = ?ys"
  proof (rule nth_equalityI)
    show "length ?xs = length ?ys" using l2 by simp
  next
    fix i assume "i < length ?xs"
    with l2 have i: "i < length vs1" "i < length vs2" by simp_all
    from i show "?xs ! i = ?ys ! i"
      by (simp add: shape_scalar_op_scalar[OF sa[OF i(1)] sc])
  qed
  thus ?thesis by simp
qed

lemma shape_val_eq_val_rv_pos:
  assumes "shape_val v1 = shape_val v2"
  shows "val_rv_pos v1 = val_rv_pos v2"
  using assms
proof (cases v1; cases v2)
  fix a b assume "v1 = VScalar a" "v2 = VScalar b" "shape_val v1 = shape_val v2"
  then show ?thesis by (cases a; cases b) simp_all
next
  fix vs1 vs2 assume v: "v1 = VVec vs1" "v2 = VVec vs2" and eq: "shape_val v1 = shape_val v2"
  from v eq have map_eq: "map shape_scalar vs1 = map shape_scalar vs2" by simp
  from map_eq_imp_length_eq[OF this] have len: "length vs1 = length vs2" .
  have nth_eq: "\<And>j. j < length vs1 \<Longrightarrow> is_sreal (vs1 ! j) \<longleftrightarrow> is_sreal (vs2 ! j)"
  proof -
    fix j assume j: "j < length vs1"
    from arg_cong[OF map_eq, of "\<lambda>xs. xs ! j"] j len
    have "shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)" by simp
    then show "is_sreal (vs1 ! j) \<longleftrightarrow> is_sreal (vs2 ! j)"
      by (rule shape_scalar_eq_is_sreal)
  qed
  from v len nth_eq show ?thesis by auto
qed simp_all

lemma shape_env_eq_dom:
  assumes "shape_env \<eta>1 = shape_env \<eta>2"
  shows "dom \<eta>1 = dom \<eta>2"
proof (intro set_eqI)
  fix x
  show "x \<in> dom \<eta>1 \<longleftrightarrow> x \<in> dom \<eta>2"
    using fun_cong[OF assms, of x]
    by (cases "\<eta>1 x"; cases "\<eta>2 x") (simp_all add: shape_env_def dom_def)
qed

lemmas sh_eq_dom = shape_env_eq_dom

lemma shape_env_eq_rv_pos:
  assumes "shape_env \<eta>1 = shape_env \<eta>2"
  shows "rv_pos \<eta>1 = rv_pos \<eta>2"
proof -
  have "\<And>x v1 v2. \<eta>1 x = Some v1 \<Longrightarrow> \<eta>2 x = Some v2 \<Longrightarrow> val_rv_pos v1 = val_rv_pos v2"
  proof -
    fix x v1 v2 assume "\<eta>1 x = Some v1" "\<eta>2 x = Some v2"
    with fun_cong[OF assms, of x] have "shape_val v1 = shape_val v2" by (simp add: shape_env_def)
    then show "val_rv_pos v1 = val_rv_pos v2" by (rule shape_val_eq_val_rv_pos)
  qed
  moreover from shape_env_eq_dom[OF assms] have "dom \<eta>1 = dom \<eta>2" .
  ultimately show ?thesis unfolding rv_pos_def by blast
qed

lemmas sh_eq_rv_pos = shape_env_eq_rv_pos

lemma rv_pos_remove: "rv_pos (\<eta>(x := None)) = {q \<in> rv_pos \<eta>. fst q \<noteq> x}"
  unfolding rv_pos_def by (auto split: if_splits)

lemma rv_pos_upd_notin:
  assumes "\<zeta> \<notin> dom \<eta>"
  shows "rv_pos (\<eta>(\<zeta> \<mapsto> v)) = rv_pos \<eta> \<union> ({\<zeta>} \<times> val_rv_pos v)"
  using assms unfolding rv_pos_def dom_def by (auto split: if_splits)

lemma val_at_pos_rv:
  assumes "wf_val v" "reads_only_val T v" "j \<in> val_rv_pos v"
  shows "\<exists>X. val_at_pos v j = SRV X \<and> is_rv X \<and> reads_only_rv T X"
  using assms
proof (cases v)
  case (VScalar a)
  with assms show ?thesis by (cases a) auto
next
  case (VVec vs)
  with assms have j: "j < length vs" "\<not> is_sreal (vs ! j)"
    and wf: "wf_scalar (vs ! j)" and ro: "reads_only_scalar T (vs ! j)" by auto
  from j(2) obtain X where "vs ! j = SRV X" by (cases "vs ! j") auto
  with VVec wf ro show ?thesis by simp
qed

lemma env_rv_pos_mem:
  assumes "wf_state \<eta> \<Sigma>" "q \<in> rv_pos \<eta>"
  shows "\<exists>X. val_at_pos (the (\<eta> (fst q))) (snd q) = SRV X \<and> is_rv X \<and> reads_only_rv (dom \<Sigma>) X"
proof -
  obtain x j v where q: "q = (x, j)" and hx: "\<eta> x = Some v" and hj: "j \<in> val_rv_pos v"
    using assms(2) unfolding rv_pos_def by auto
  from assms(1) hx have "wf_val v" "reads_only_val (dom \<Sigma>) v" unfolding wf_state_def by auto
  from val_at_pos_rv[OF this hj] q hx show ?thesis by simp
qed

lemma measurable_env_rv_tuple:
  assumes "wf_state \<eta> \<Sigma>"
  shows "env_rv_tuple \<eta> \<in> measurable (P_table \<Sigma>) (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M))"
  unfolding env_rv_tuple_def
proof (rule measurable_restrict)
  fix q assume q: "q \<in> rv_pos \<eta>"
  from env_rv_pos_mem[OF assms q] obtain X where
    eq: "val_at_pos (the (\<eta> (fst q))) (snd q) = SRV X" and rv: "is_rv X" by blast
  from assms have "wf_table \<Sigma>" unfolding wf_state_def by simp
  with is_rv_measurable_P_table[OF _ rv] eq show
    "(\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<in> measurable (P_table \<Sigma>) real_err_M"
    by simp
qed

lemma measurable_val_rv_tuple:
  assumes "wf_table \<Sigma>" "wf_val v"
  shows "val_rv_tuple v \<in> measurable (P_table \<Sigma>) (PiM (val_rv_pos v) (\<lambda>_. real_err_M))"
  unfolding val_rv_tuple_def
proof (rule measurable_restrict)
  fix j assume j: "j \<in> val_rv_pos v"
  from assms(2) j obtain X where eq: "val_at_pos v j = SRV X" and rv: "is_rv X"
    by (cases v; cases "val_at_pos v j") (auto, metis nth_mem wf_scalar.simps(2))
  from is_rv_measurable_P_table[OF assms(1) rv] eq
  show "(\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>) \<in> measurable (P_table \<Sigma>) real_err_M" by simp
qed

lemma F1_factor_PiM:
  assumes "finite T" "\<forall>q \<in> Q. is_rv (Ys q) \<and> reads_only_rv T (Ys q)"
  shows "\<exists>G \<in> measurable (PiM T (\<lambda>_. real_err_M)) (PiM Q (\<lambda>_. real_err_M)).
           \<forall>\<omega>. restrict (\<lambda>q. Ys q \<omega>) Q = G (restrict \<omega> T)"
proof -
  have "\<forall>q. \<exists>g. q \<in> Q \<longrightarrow>
          g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and> (\<forall>\<omega>. Ys q \<omega> = g (restrict \<omega> T))"
  proof
    fix q show "\<exists>g. q \<in> Q \<longrightarrow>
        g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and> (\<forall>\<omega>. Ys q \<omega> = g (restrict \<omega> T))"
      using assms F1_factor[OF _ \<open>finite T\<close>, of "Ys q"] by (cases "q \<in> Q") auto
  qed
  then obtain g where g_prop: "\<And>q. q \<in> Q \<Longrightarrow>
      g q \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and> (\<forall>\<omega>. Ys q \<omega> = g q (restrict \<omega> T))"
    by (metis choice)
  define G where "G y = restrict (\<lambda>q. g q y) Q" for y
  have G_meas: "G \<in> measurable (PiM T (\<lambda>_. real_err_M)) (PiM Q (\<lambda>_. real_err_M))"
    unfolding G_def by (rule measurable_restrict) (simp add: g_prop)
  have "\<forall>\<omega>. restrict (\<lambda>q. Ys q \<omega>) Q = G (restrict \<omega> T)"
    unfolding G_def using g_prop by (auto simp: restrict_def)
  with G_meas show ?thesis by blast
qed

lemma out_law_eq_of_obs_equiv:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 \<zeta> = Some (VScalar (SRV X1))"
    and h2: "\<eta>2 \<zeta> = Some (VScalar (SRV X2))"
  shows "out_law \<Sigma>1 (SRV X1) = out_law \<Sigma>2 (SRV X2)"
proof -
  from eq have Q_eq: "rv_pos \<eta>1 = rv_pos \<eta>2" and law_eq: "obs_law \<eta>1 \<Sigma>1 = obs_law \<eta>2 \<Sigma>2"
    by (auto simp: obs_equiv_def obs_def dest!: shape_env_eq_rv_pos)
  from h1 have q1: "(\<zeta>, 0) \<in> rv_pos \<eta>1" by (simp add: rv_pos_def)
  have m1: "(\<lambda>y. y (\<zeta>, 0)) \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
    by (rule measurable_component_singleton[OF q1])
  have e1: "(\<lambda>y. y (\<zeta>, 0)) \<circ> env_rv_tuple \<eta>1 = X1"
    using h1 q1 by (intro HOL.ext) (simp add: env_rv_tuple_def)
  have e2: "(\<lambda>y. y (\<zeta>, 0)) \<circ> env_rv_tuple \<eta>2 = X2"
    using h2 Q_eq q1 by (intro HOL.ext) (simp add: env_rv_tuple_def)
  have "out_law \<Sigma>1 (SRV X1) = distr (P_table \<Sigma>1) real_err_M ((\<lambda>y. y (\<zeta>, 0)) \<circ> env_rv_tuple \<eta>1)"
    by (simp add: e1)
  also have "\<dots> = distr (obs_law \<eta>1 \<Sigma>1) real_err_M (\<lambda>y. y (\<zeta>, 0))"
    using distr_distr[OF m1 measurable_env_rv_tuple[OF wf1]] by (simp add: obs_law_def)
  also have "\<dots> = distr (obs_law \<eta>2 \<Sigma>2) real_err_M (\<lambda>y. y (\<zeta>, 0))"
    by (simp add: law_eq)
  also have "\<dots> = distr (P_table \<Sigma>2) real_err_M ((\<lambda>y. y (\<zeta>, 0)) \<circ> env_rv_tuple \<eta>2)"
    using distr_distr[OF m1[unfolded Q_eq] measurable_env_rv_tuple[OF wf2]] Q_eq
    by (simp add: obs_law_def)
  also have "\<dots> = out_law \<Sigma>2 (SRV X2)" by (simp add: e2)
  finally show ?thesis .
qed

lemma val_rv_law_proj_inst:
  assumes wfT: "wf_table \<Sigma>" and s: "s \<notin> dom \<Sigma>" and law: "is_err_law \<mu>"
  shows "val_rv_law (\<Sigma>(s \<mapsto> \<mu>)) (VScalar (SRV (proj_inst s))) = PiM {0} (\<lambda>_. \<mu>)"
proof -
  let ?\<Sigma>' = "\<Sigma>(s \<mapsto> \<mu>)"
  from F4_ext_single[OF wfT s law] have wfT': "wf_table ?\<Sigma>'" by simp
  have inj: "inj_on (\<lambda>_::nat. s) {0}" by (simp add: inj_on_def)
  have hat: "hat_table ?\<Sigma>' s = \<mu>" by (simp add: hat_table_def)
  have sets_eq: "sets (PiM {0} (\<lambda>_. hat_table ?\<Sigma>' s)) = sets (PiM {0} (\<lambda>_. real_err_M))"
    by (rule sets_PiM_cong) (simp_all add: sets_hat_table[OF wfT'])
  have tup: "val_rv_tuple (VScalar (SRV (proj_inst s))) = (\<lambda>\<omega>. restrict (\<lambda>_. \<omega> s) {0})"
    by (intro HOL.ext) (simp add: val_rv_tuple_def proj_inst_def restrict_def)
  have "val_rv_law ?\<Sigma>' (VScalar (SRV (proj_inst s))) =
        distr (PiM UNIV (hat_table ?\<Sigma>')) (PiM {0} (\<lambda>_. hat_table ?\<Sigma>' s)) (\<lambda>\<omega>. restrict (\<lambda>_. \<omega> s) {0})"
    unfolding val_rv_law_def P_table_def tup
    by (simp, rule distr_cong[OF refl sets_eq[symmetric] refl])
  also have "\<dots> = PiM {0} (\<lambda>_. hat_table ?\<Sigma>' s)"
    by (rule distr_PiM_reindex[OF prob_space_hat_table[OF wfT'] inj]) simp
  finally show ?thesis using hat by simp
qed

lemma ex_fresh_vname:
  assumes "finite (S :: vname set)"
  shows "\<exists>\<zeta>. \<zeta> \<notin> S"
  using assms ex_new_if_finite infinite_UNIV_listI by blast

section \<open>Primitive Observation-Preserving Steps\<close>

text \<open>
  Primitive lemmas showing that \<open>obs_equiv\<close> is preserved by forgetting variables,
  computing measurable expressions, adjoining fresh independent instances,
  replacing bindings, and building or indexing vectors.
\<close>

lemma obs_equiv_forgetting:
  assumes "wf_state \<eta>1 \<Sigma>1" "wf_state \<eta>2 \<Sigma>2" "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
  shows "(\<eta>1(x := None), \<Sigma>1) \<approx> (\<eta>2(x := None), \<Sigma>2) \<and>
         wf_state (\<eta>1(x := None)) \<Sigma>1 \<and> wf_state (\<eta>2(x := None)) \<Sigma>2"
proof -
  from assms(3) have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" and law_eq: "obs_law \<eta>1 \<Sigma>1 = obs_law \<eta>2 \<Sigma>2"
    by (simp_all add: obs_equiv_def obs_def)
  have sh': "shape_env (\<eta>1(x := None)) = shape_env (\<eta>2(x := None))"
    using fun_cong[OF sh_eq] by (intro ext) (simp add: shape_env_def)
  from shape_env_eq_rv_pos[OF sh'] have Q'_eq: "rv_pos (\<eta>1(x := None)) = rv_pos (\<eta>2(x := None))" .
  have law': "\<And>\<eta> \<Sigma>. wf_state \<eta> \<Sigma> \<Longrightarrow>
    obs_law (\<eta>(x := None)) \<Sigma> =
      distr (obs_law \<eta> \<Sigma>) (PiM (rv_pos (\<eta>(x := None))) (\<lambda>_. real_err_M))
        (\<lambda>y. restrict y (rv_pos (\<eta>(x := None))))"
  proof -
    fix \<eta> \<Sigma> assume wf: "wf_state \<eta> \<Sigma>"
    have sub: "rv_pos (\<eta>(x := None)) \<subseteq> rv_pos \<eta>" by (simp add: rv_pos_remove subset_iff)
    have r_meas: "(\<lambda>y. restrict y (rv_pos (\<eta>(x := None)))) \<in>
                    measurable (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M))
                               (PiM (rv_pos (\<eta>(x := None))) (\<lambda>_. real_err_M))"
      by (rule measurable_restrict_subset[OF sub])
    have comp_eq: "(\<lambda>y. restrict y (rv_pos (\<eta>(x := None)))) \<circ> env_rv_tuple \<eta> = env_rv_tuple (\<eta>(x := None))"
    proof (intro ext)
      fix \<omega> q
      show "((\<lambda>y. restrict y (rv_pos (\<eta>(x := None)))) \<circ> env_rv_tuple \<eta>) \<omega> q = env_rv_tuple (\<eta>(x := None)) \<omega> q"
        using sub by (cases "q \<in> rv_pos (\<eta>(x := None))") (auto simp: env_rv_tuple_def rv_pos_remove)
    qed
    have "distr (obs_law \<eta> \<Sigma>) (PiM (rv_pos (\<eta>(x := None))) (\<lambda>_. real_err_M))
            (\<lambda>y. restrict y (rv_pos (\<eta>(x := None)))) =
          distr (P_table \<Sigma>) (PiM (rv_pos (\<eta>(x := None))) (\<lambda>_. real_err_M))
            ((\<lambda>y. restrict y (rv_pos (\<eta>(x := None)))) \<circ> env_rv_tuple \<eta>)"
      unfolding obs_law_def by (rule distr_distr[OF r_meas measurable_env_rv_tuple[OF wf]])
    also have "\<dots> = obs_law (\<eta>(x := None)) \<Sigma>" by (simp add: obs_law_def comp_eq)
    finally show "obs_law (\<eta>(x := None)) \<Sigma> =
      distr (obs_law \<eta> \<Sigma>) (PiM (rv_pos (\<eta>(x := None))) (\<lambda>_. real_err_M))
        (\<lambda>y. restrict y (rv_pos (\<eta>(x := None))))" ..
  qed
  from law'[OF assms(1)] law'[OF assms(2)] law_eq Q'_eq
  have "obs_law (\<eta>1(x := None)) \<Sigma>1 = obs_law (\<eta>2(x := None)) \<Sigma>2" by simp
  moreover have "wf_state (\<eta>1(x := None)) \<Sigma>1" "wf_state (\<eta>2(x := None)) \<Sigma>2"
    using assms(1,2) unfolding wf_state_def by auto
  ultimately show ?thesis using sh' by (simp add: obs_equiv_def obs_def)
qed

lemmas A2_forgetting = obs_equiv_forgetting

lemma obs_equiv_forget_fresh:
  assumes wf1: "wf_state (\<eta>1(\<zeta> \<mapsto> u1)) \<Sigma>1"
    and wf2: "wf_state (\<eta>2(\<zeta> \<mapsto> u2)) \<Sigma>2"
    and eq: "(\<eta>1(\<zeta> \<mapsto> u1), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> u2), \<Sigma>2)"
    and n1: "\<zeta> \<notin> dom \<eta>1"
    and n2: "\<zeta> \<notin> dom \<eta>2"
  shows "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<and> wf_state \<eta>1 \<Sigma>1 \<and> wf_state \<eta>2 \<Sigma>2"
proof -
  have drop1: "(\<eta>1(\<zeta> \<mapsto> u1))(\<zeta> := None) = \<eta>1"
    using n1 by (intro ext) (auto simp: fun_upd_def domIff)
  have drop2: "(\<eta>2(\<zeta> \<mapsto> u2))(\<zeta> := None) = \<eta>2"
    using n2 by (intro ext) (auto simp: fun_upd_def domIff)
  from obs_equiv_forgetting[OF wf1 wf2 eq, of \<zeta>] drop1 drop2 show ?thesis by simp
qed

lemma obs_equiv_forget_fresh_upd:
  assumes wf1: "wf_state (\<eta>1(\<zeta>0 \<mapsto> u1, \<zeta> \<mapsto> v1)) \<Sigma>1"
    and wf2: "wf_state (\<eta>2(\<zeta>0 \<mapsto> u2, \<zeta> \<mapsto> v2)) \<Sigma>2"
    and eq: "(\<eta>1(\<zeta>0 \<mapsto> u1, \<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>2(\<zeta>0 \<mapsto> u2, \<zeta> \<mapsto> v2), \<Sigma>2)"
    and n1: "\<zeta>0 \<notin> dom \<eta>1"
    and n2: "\<zeta>0 \<notin> dom \<eta>2"
    and ne: "\<zeta>0 \<noteq> \<zeta>"
  shows "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2"
proof -
  have sw1: "\<eta>1(\<zeta>0 \<mapsto> u1, \<zeta> \<mapsto> v1) = (\<eta>1(\<zeta> \<mapsto> v1))(\<zeta>0 \<mapsto> u1)"
    and sw2: "\<eta>2(\<zeta>0 \<mapsto> u2, \<zeta> \<mapsto> v2) = (\<eta>2(\<zeta> \<mapsto> v2))(\<zeta>0 \<mapsto> u2)"
    using ne by (intro ext; simp add: fun_upd_def)+
  have n1': "\<zeta>0 \<notin> dom (\<eta>1(\<zeta> \<mapsto> v1))" and n2': "\<zeta>0 \<notin> dom (\<eta>2(\<zeta> \<mapsto> v2))"
    using n1 n2 ne by simp_all
  from obs_equiv_forget_fresh[OF wf1[unfolded sw1] wf2[unfolded sw2] eq[unfolded sw1 sw2] n1' n2']
  show ?thesis .
qed

lemma obs_equiv_computing_wf:
  assumes wf: "wf_state \<eta> \<Sigma>" and nmem: "\<zeta> \<notin> dom \<eta>"
    and ne: "v \<noteq> VVec []"
    and h_ok: "\<forall>j \<in> val_rv_pos v. h j \<in> measurable (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)) real_err_M \<and>
                 (\<forall>\<omega>. at_val (val_at_pos v j) \<omega> = h j (env_rv_tuple \<eta> \<omega>))"
  shows "wf_state (\<eta>(\<zeta> \<mapsto> v)) \<Sigma>"
proof -
  from wf have finD: "finite (dom \<Sigma>)" unfolding wf_state_def wf_table_def by simp
  have Ys_ok: "\<forall>q \<in> rv_pos \<eta>. is_rv (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<and>
                               reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>)"
  proof
    fix q assume "q \<in> rv_pos \<eta>"
    from env_rv_pos_mem[OF wf this] obtain X where
      "val_at_pos (the (\<eta> (fst q))) (snd q) = SRV X" "is_rv X" "reads_only_rv (dom \<Sigma>) X" by blast
    then show "is_rv (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<and>
               reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>)" by simp
  qed
  from F1_factor_PiM[OF finD Ys_ok] obtain G where
    G_meas: "G \<in> measurable (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M))"
    and G_eq_raw: "\<forall>\<omega>. restrict (\<lambda>q. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) (rv_pos \<eta>) =
                       G (restrict \<omega> (dom \<Sigma>))"
    by blast
  have G_eq: "\<forall>\<omega>. env_rv_tuple \<eta> \<omega> = G (restrict \<omega> (dom \<Sigma>))"
    unfolding env_rv_tuple_def using G_eq_raw by simp
  have sc_ok: "\<And>j. j \<in> val_rv_pos v \<Longrightarrow>
      is_rv (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>) \<and> reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)"
  proof -
    fix j assume j: "j \<in> val_rv_pos v"
    with h_ok have hj_m: "h j \<in> measurable (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)) real_err_M"
      and hj_e: "\<forall>\<omega>. at_val (val_at_pos v j) \<omega> = (h j \<circ> G) (restrict \<omega> (dom \<Sigma>))"
      using G_eq by auto
    have comp_m: "(h j \<circ> G) \<in> measurable (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_comp[OF G_meas hj_m])
    have "is_rv (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)"
      unfolding is_rv_def using finD comp_m hj_e by blast
    moreover have "reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)"
      unfolding reads_only_rv_def using hj_e by metis
    ultimately show "is_rv (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>) \<and>
                     reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)" ..
  qed
  have "wf_val v \<and> reads_only_val (dom \<Sigma>) v"
  proof (cases v)
    case (VScalar a)
    then show ?thesis using sc_ok[of 0] by (cases a) simp_all
  next
    case (VVec vs)
    with ne have vs_ne: "vs \<noteq> []" by simp
    have "\<forall>a \<in> set vs. wf_scalar a \<and> reads_only_scalar (dom \<Sigma>) a"
    proof
      fix a assume "a \<in> set vs"
      then obtain j where j: "j < length vs" "vs ! j = a" by (meson in_set_conv_nth)
      show "wf_scalar a \<and> reads_only_scalar (dom \<Sigma>) a"
      proof (cases a)
        case (SReal r) thus ?thesis by simp
      next
        case (SRV X)
        with VVec j have "j \<in> val_rv_pos v" by simp
        from sc_ok[OF this] VVec j SRV show ?thesis by simp
      qed
    qed
    with VVec vs_ne show ?thesis by simp
  qed
  then show ?thesis using wf_state_upd[OF wf] by blast
qed

lemmas A2_computing_wf = obs_equiv_computing_wf

lemma obs_equiv_computing:
  assumes "wf_state \<eta>1 \<Sigma>1" "wf_state \<eta>2 \<Sigma>2" "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    "\<zeta> \<notin> dom \<eta>1" "shape_val v1 = shape_val v2" "v1 \<noteq> VVec []"
    "\<forall>j \<in> val_rv_pos v1. h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos v1 j) \<omega> = h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos v2 j) \<omega> = h j (env_rv_tuple \<eta>2 \<omega>))"
  shows "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2"
proof -
  from assms(3) have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" and law_eq: "obs_law \<eta>1 \<Sigma>1 = obs_law \<eta>2 \<Sigma>2"
    by (simp_all add: obs_equiv_def obs_def)
  from shape_env_eq_dom[OF sh_eq] assms(4) have notin2: "\<zeta> \<notin> dom \<eta>2" by simp
  have sh': "shape_env (\<eta>1(\<zeta> \<mapsto> v1)) = shape_env (\<eta>2(\<zeta> \<mapsto> v2))"
  proof (intro ext)
    fix x
    show "shape_env (\<eta>1(\<zeta> \<mapsto> v1)) x = shape_env (\<eta>2(\<zeta> \<mapsto> v2)) x"
      using fun_cong[OF sh_eq, of x] assms(5) by (simp add: shape_env_def)
  qed
  from shape_env_eq_rv_pos[OF sh_eq] have Q_eq: "rv_pos \<eta>1 = rv_pos \<eta>2" .
  from shape_env_eq_rv_pos[OF sh'] have Q'_eq: "rv_pos (\<eta>1(\<zeta> \<mapsto> v1)) = rv_pos (\<eta>2(\<zeta> \<mapsto> v2))" .
  from shape_val_eq_val_rv_pos[OF assms(5)] have J_eq: "val_rv_pos v1 = val_rv_pos v2" .
  have ne2: "v2 \<noteq> VVec []"
    using assms(5,6) by (cases v1; cases v2) (auto dest: map_eq_imp_length_eq)

  have wf1': "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1"
    using obs_equiv_computing_wf[OF assms(1,4,6)] assms(7) by blast
  have wf2': "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2"
    using obs_equiv_computing_wf[OF assms(2) notin2 ne2, of h] assms(7) Q_eq J_eq by simp

  let ?Q' = "rv_pos (\<eta>1(\<zeta> \<mapsto> v1))"
  define H :: "(pos \<Rightarrow> real_err) \<Rightarrow> pos \<Rightarrow> real_err" where
    "H y = restrict (\<lambda>q. if fst q = \<zeta> then h (snd q) y else y q) ?Q'" for y
  have H_meas: "H \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) (PiM ?Q' (\<lambda>_. real_err_M))"
    unfolding H_def
  proof (rule measurable_restrict)
    fix q assume q: "q \<in> ?Q'"
    show "(\<lambda>y. if fst q = \<zeta> then h (snd q) y else y q)
            \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
    proof (cases "fst q = \<zeta>")
      case True
      with q assms(4) have "snd q \<in> val_rv_pos v1"
        by (auto simp: rv_pos_upd_notin rv_pos_def)
      with True assms(7) show ?thesis by simp
    next
      case False
      with q assms(4) have "q \<in> rv_pos \<eta>1" by (auto simp: rv_pos_upd_notin)
      with False show ?thesis by (simp add: measurable_component_singleton)
    qed
  qed
  have law': "\<And>\<eta> \<Sigma> v. wf_state \<eta> \<Sigma> \<Longrightarrow> \<zeta> \<notin> dom \<eta> \<Longrightarrow>
      rv_pos \<eta> = rv_pos \<eta>1 \<Longrightarrow> rv_pos (\<eta>(\<zeta> \<mapsto> v)) = ?Q' \<Longrightarrow>
      (\<forall>j \<in> val_rv_pos v1. \<forall>\<omega>. at_val (val_at_pos v j) \<omega> = h j (env_rv_tuple \<eta> \<omega>)) \<Longrightarrow>
      obs_law (\<eta>(\<zeta> \<mapsto> v)) \<Sigma> = distr (obs_law \<eta> \<Sigma>) (PiM ?Q' (\<lambda>_. real_err_M)) H"
  proof -
    fix \<eta> \<Sigma> v assume wf: "wf_state \<eta> \<Sigma>" and nmem: "\<zeta> \<notin> dom \<eta>"
      and Qeq: "rv_pos \<eta> = rv_pos \<eta>1" and Q'eq: "rv_pos (\<eta>(\<zeta> \<mapsto> v)) = ?Q'"
      and h_eq: "\<forall>j \<in> val_rv_pos v1. \<forall>\<omega>. at_val (val_at_pos v j) \<omega> = h j (env_rv_tuple \<eta> \<omega>)"
    have comp_eq: "H \<circ> env_rv_tuple \<eta> = env_rv_tuple (\<eta>(\<zeta> \<mapsto> v))"
    proof (intro ext)
      fix \<omega> q
      show "(H \<circ> env_rv_tuple \<eta>) \<omega> q = env_rv_tuple (\<eta>(\<zeta> \<mapsto> v)) \<omega> q"
      proof (cases "q \<in> ?Q'")
        case False
        then show ?thesis using Q'eq by (simp add: H_def env_rv_tuple_def)
      next
        case True
        show ?thesis
        proof (cases "fst q = \<zeta>")
          case True_f: True
          with True assms(4) have "snd q \<in> val_rv_pos v1"
            by (auto simp: rv_pos_upd_notin rv_pos_def)
          from True True_f h_eq[rule_format, OF this, of \<omega>] Q'eq
          show ?thesis by (simp add: H_def env_rv_tuple_def)
        next
          case False_f: False
          with True Q'eq nmem have "q \<in> rv_pos \<eta>" by (auto simp: rv_pos_upd_notin)
          with True False_f Q'eq show ?thesis by (simp add: H_def env_rv_tuple_def)
        qed
      qed
    qed
    have H_m: "H \<in> measurable (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)) (PiM ?Q' (\<lambda>_. real_err_M))"
      using H_meas Qeq by simp
    have "distr (obs_law \<eta> \<Sigma>) (PiM ?Q' (\<lambda>_. real_err_M)) H =
          distr (P_table \<Sigma>) (PiM ?Q' (\<lambda>_. real_err_M)) (H \<circ> env_rv_tuple \<eta>)"
      unfolding obs_law_def by (rule distr_distr[OF H_m measurable_env_rv_tuple[OF wf]])
    also have "\<dots> = obs_law (\<eta>(\<zeta> \<mapsto> v)) \<Sigma>" by (simp add: obs_law_def Q'eq comp_eq)
    finally show "obs_law (\<eta>(\<zeta> \<mapsto> v)) \<Sigma> =
      distr (obs_law \<eta> \<Sigma>) (PiM ?Q' (\<lambda>_. real_err_M)) H" ..
  qed
  have h1: "\<forall>j \<in> val_rv_pos v1. \<forall>\<omega>. at_val (val_at_pos v1 j) \<omega> = h j (env_rv_tuple \<eta>1 \<omega>)"
    and h2: "\<forall>j \<in> val_rv_pos v1. \<forall>\<omega>. at_val (val_at_pos v2 j) \<omega> = h j (env_rv_tuple \<eta>2 \<omega>)"
    using assms(7) by blast+
  from law'[OF assms(1,4) refl refl h1]
       law'[OF assms(2) notin2 Q_eq[symmetric] Q'_eq[symmetric] h2]
       law_eq sh'
  show ?thesis using wf1' wf2' by (simp add: obs_equiv_def obs_def)
qed

lemmas A2_computing = obs_equiv_computing

definition combine_pos ::
  "vname \<Rightarrow> pos set \<Rightarrow> (pos \<Rightarrow> real_err) \<times> (nat \<Rightarrow> real_err) \<Rightarrow> pos \<Rightarrow> real_err" where
  "combine_pos \<zeta> Q' p = restrict (\<lambda>q. if fst q = \<zeta> then snd p (snd q) else fst p q) Q'"

lemma obs_law_extend_indep:
  assumes wf: "wf_state \<eta> \<Sigma>" and nmem: "\<zeta> \<notin> dom \<eta>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and wfv: "wf_val v" and rov: "reads_only_val (dom \<Sigma>' - dom \<Sigma>) v"
  shows "obs_law (\<eta>(\<zeta> \<mapsto> v)) \<Sigma>' =
         distr (obs_law \<eta> \<Sigma> \<Otimes>\<^sub>M val_rv_law \<Sigma>' v)
               (PiM (rv_pos (\<eta>(\<zeta> \<mapsto> v))) (\<lambda>_. real_err_M))
               (combine_pos \<zeta> (rv_pos (\<eta>(\<zeta> \<mapsto> v))))"
proof -
  let ?T1 = "dom \<Sigma>"
  let ?T2 = "dom \<Sigma>' - dom \<Sigma>"
  let ?R1 = "PiM ?T1 (\<lambda>_. real_err_M)"
  let ?R2 = "PiM ?T2 (\<lambda>_. real_err_M)"
  let ?NQ = "PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)"
  let ?NJ = "PiM (val_rv_pos v) (\<lambda>_. real_err_M)"
  let ?Q' = "rv_pos (\<eta>(\<zeta> \<mapsto> v))"
  from wf have wfT: "wf_table \<Sigma>" and fin1: "finite ?T1" unfolding wf_state_def wf_table_def by simp_all
  from wf' have fin2: "finite ?T2" unfolding wf_table_def by simp
  have disj: "?T1 \<inter> ?T2 = {}" by blast

  have Ys_ok: "\<forall>q \<in> rv_pos \<eta>. is_rv (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<and>
                               reads_only_rv ?T1 (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>)"
  proof
    fix q assume "q \<in> rv_pos \<eta>"
    from env_rv_pos_mem[OF wf this] obtain X where
      "val_at_pos (the (\<eta> (fst q))) (snd q) = SRV X" "is_rv X" "reads_only_rv ?T1 X" by blast
    then show "is_rv (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<and>
               reads_only_rv ?T1 (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>)" by simp
  qed
  from F1_factor_PiM[OF fin1 Ys_ok] obtain G where
    G_meas: "G \<in> measurable ?R1 ?NQ"
    and G_eq_raw: "\<forall>\<omega>. restrict (\<lambda>q. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) (rv_pos \<eta>) =
                       G (restrict \<omega> ?T1)"
    by blast
  have G_eq: "\<forall>\<omega>. env_rv_tuple \<eta> \<omega> = G (restrict \<omega> ?T1)"
    unfolding env_rv_tuple_def using G_eq_raw by simp

  have Zs_ok: "\<forall>j \<in> val_rv_pos v. is_rv (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>) \<and>
                                  reads_only_rv ?T2 (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)"
  proof
    fix j assume "j \<in> val_rv_pos v"
    from val_at_pos_rv[OF wfv rov this] obtain X where
      "val_at_pos v j = SRV X" "is_rv X" "reads_only_rv ?T2 X" by blast
    then show "is_rv (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>) \<and>
               reads_only_rv ?T2 (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)" by simp
  qed
  from F1_factor_PiM[OF fin2 Zs_ok] obtain H where
    H_meas: "H \<in> measurable ?R2 ?NJ"
    and H_eq_raw: "\<forall>\<omega>. restrict (\<lambda>j. at_val (val_at_pos v j) \<omega>) (val_rv_pos v) = H (restrict \<omega> ?T2)"
    by blast
  have H_eq: "\<forall>\<omega>. val_rv_tuple v \<omega> = H (restrict \<omega> ?T2)"
    unfolding val_rv_tuple_def using H_eq_raw by simp

  let ?M1 = "distr (P_table \<Sigma>') ?R1 (\<lambda>\<omega>. restrict \<omega> ?T1)"
  let ?M2 = "distr (P_table \<Sigma>') ?R2 (\<lambda>\<omega>. restrict \<omega> ?T2)"
  have M1_eq: "?M1 = distr (P_table \<Sigma>) ?R1 (\<lambda>\<omega>. restrict \<omega> ?T1)"
    by (rule F2_ext_marginal[OF wfT wf' ext subset_refl])
  have r1_m: "(\<lambda>\<omega>. restrict \<omega> ?T1) \<in> measurable (P_table \<Sigma>') ?R1" by (rule measurable_restrict_P_table[OF wf'])
  have r2_m: "(\<lambda>\<omega>. restrict \<omega> ?T2) \<in> measurable (P_table \<Sigma>') ?R2" by (rule measurable_restrict_P_table[OF wf'])
  have r12_m: "(\<lambda>\<omega>. (restrict \<omega> ?T1, restrict \<omega> ?T2)) \<in> measurable (P_table \<Sigma>') (?R1 \<Otimes>\<^sub>M ?R2)"
    by (intro measurable_Pair r1_m r2_m)
  have GH_m: "(\<lambda>(x, y). (G x, H y)) \<in> measurable (?R1 \<Otimes>\<^sub>M ?R2) (?NQ \<Otimes>\<^sub>M ?NJ)"
  proof -
    have "(\<lambda>p. G (fst p)) \<in> measurable (?R1 \<Otimes>\<^sub>M ?R2) ?NQ"
      using measurable_comp[OF measurable_fst G_meas] by (simp add: comp_def)
    moreover have "(\<lambda>p. H (snd p)) \<in> measurable (?R1 \<Otimes>\<^sub>M ?R2) ?NJ"
      using measurable_comp[OF measurable_snd H_meas] by (simp add: comp_def)
    ultimately show ?thesis unfolding case_prod_beta by (rule measurable_Pair)
  qed
  have G_meas_M1: "G \<in> measurable ?M1 ?NQ" using G_meas by simp
  have H_meas_M2: "H \<in> measurable ?M2 ?NJ" using H_meas by simp
  have sf_H: "sigma_finite_measure (distr ?M2 ?NJ H)"
    by (rule prob_space_imp_sigma_finite[OF prob_space.prob_space_distr[OF
             prob_space.prob_space_distr[OF prob_space_P_table[OF wf'] r2_m] H_meas_M2]])
  have p_comp: "(\<lambda>(x, y). (G x, H y)) \<circ> (\<lambda>\<omega>. (restrict \<omega> ?T1, restrict \<omega> ?T2)) =
                (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>))"
    using G_eq H_eq by (auto simp: comp_def fun_eq_iff)
  have G_comp: "G \<circ> (\<lambda>\<omega>. restrict \<omega> ?T1) = env_rv_tuple \<eta>"
    using G_eq by (auto simp: comp_def fun_eq_iff)
  have H_comp: "H \<circ> (\<lambda>\<omega>. restrict \<omega> ?T2) = val_rv_tuple v"
    using H_eq by (auto simp: comp_def fun_eq_iff)

  have indep: "distr (P_table \<Sigma>') (?NQ \<Otimes>\<^sub>M ?NJ) (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)) =
               obs_law \<eta> \<Sigma> \<Otimes>\<^sub>M val_rv_law \<Sigma>' v"
  proof -
    have "distr (P_table \<Sigma>') (?NQ \<Otimes>\<^sub>M ?NJ) (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)) =
          distr (P_table \<Sigma>') (?NQ \<Otimes>\<^sub>M ?NJ)
            ((\<lambda>(x, y). (G x, H y)) \<circ> (\<lambda>\<omega>. (restrict \<omega> ?T1, restrict \<omega> ?T2)))"
      by (simp add: p_comp)
    also have "\<dots> = distr (distr (P_table \<Sigma>') (?R1 \<Otimes>\<^sub>M ?R2) (\<lambda>\<omega>. (restrict \<omega> ?T1, restrict \<omega> ?T2)))
                          (?NQ \<Otimes>\<^sub>M ?NJ) (\<lambda>(x, y). (G x, H y))"
      by (rule distr_distr[symmetric, OF GH_m r12_m])
    also have "\<dots> = distr (?M1 \<Otimes>\<^sub>M ?M2) (?NQ \<Otimes>\<^sub>M ?NJ) (\<lambda>(x, y). (G x, H y))"
      by (simp add: F2_disjoint_blocks[OF wf' fin1 fin2 disj])
    also have "\<dots> = distr ?M1 ?NQ G \<Otimes>\<^sub>M distr ?M2 ?NJ H"
      by (rule pair_measure_distr[symmetric, OF G_meas_M1 H_meas_M2 sf_H])
    also have "\<dots> = distr (P_table \<Sigma>) ?NQ (G \<circ> (\<lambda>\<omega>. restrict \<omega> ?T1)) \<Otimes>\<^sub>M
                    distr (P_table \<Sigma>') ?NJ (H \<circ> (\<lambda>\<omega>. restrict \<omega> ?T2))"
      by (simp add: M1_eq distr_distr[OF G_meas measurable_restrict_P_table[OF wfT]]
                    distr_distr[OF H_meas r2_m])
    also have "\<dots> = obs_law \<eta> \<Sigma> \<Otimes>\<^sub>M val_rv_law \<Sigma>' v"
      by (simp add: obs_law_def val_rv_law_def G_comp H_comp)
    finally show ?thesis .
  qed

  have C_meas: "combine_pos \<zeta> ?Q' \<in> measurable (?NQ \<Otimes>\<^sub>M ?NJ) (PiM ?Q' (\<lambda>_. real_err_M))"
    unfolding combine_pos_def
  proof (rule measurable_restrict)
    fix q assume q: "q \<in> ?Q'"
    show "(\<lambda>p. if fst q = \<zeta> then snd p (snd q) else fst p q)
            \<in> measurable (?NQ \<Otimes>\<^sub>M ?NJ) real_err_M"
    proof (cases "fst q = \<zeta>")
      case True
      with q nmem have sm: "snd q \<in> val_rv_pos v"
        by (auto simp: rv_pos_upd_notin rv_pos_def)
      have "(\<lambda>p. snd p (snd q)) = (\<lambda>u. u (snd q)) \<circ> snd" by (simp add: comp_def)
      also have "\<dots> \<in> measurable (?NQ \<Otimes>\<^sub>M ?NJ) real_err_M"
        by (rule measurable_comp[OF measurable_snd measurable_component_singleton[OF sm]])
      finally show ?thesis using True by simp
    next
      case False
      with q nmem have qm: "q \<in> rv_pos \<eta>" by (auto simp: rv_pos_upd_notin)
      have "(\<lambda>p. fst p q) = (\<lambda>y. y q) \<circ> fst" by (simp add: comp_def)
      also have "\<dots> \<in> measurable (?NQ \<Otimes>\<^sub>M ?NJ) real_err_M"
        by (rule measurable_comp[OF measurable_fst measurable_component_singleton[OF qm]])
      finally show ?thesis using False by simp
    qed
  qed

  have C_comp: "combine_pos \<zeta> ?Q' \<circ> (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)) = env_rv_tuple (\<eta>(\<zeta> \<mapsto> v))"
  proof (intro HOL.ext)
    fix \<omega> q
    show "(combine_pos \<zeta> ?Q' \<circ> (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>))) \<omega> q =
          env_rv_tuple (\<eta>(\<zeta> \<mapsto> v)) \<omega> q"
    proof (cases "q \<in> ?Q'")
      case False
      then show ?thesis by (simp add: combine_pos_def env_rv_tuple_def)
    next
      case True
      show ?thesis
      proof (cases "fst q = \<zeta>")
        case True_f: True
        with True nmem have "snd q \<in> val_rv_pos v"
          by (auto simp: rv_pos_upd_notin rv_pos_def)
        with True True_f show ?thesis
          by (simp add: combine_pos_def env_rv_tuple_def val_rv_tuple_def)
      next
        case False_f: False
        with True nmem have "q \<in> rv_pos \<eta>" by (auto simp: rv_pos_upd_notin)
        with True False_f show ?thesis
          by (simp add: combine_pos_def env_rv_tuple_def)
      qed
    qed
  qed

  have pair_m: "(\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)) \<in> measurable (P_table \<Sigma>') (?NQ \<Otimes>\<^sub>M ?NJ)"
    by (intro measurable_Pair measurable_env_rv_tuple[OF wf_state_ext[OF wf wf' ext]]
              measurable_val_rv_tuple[OF wf' wfv])
  have "distr (obs_law \<eta> \<Sigma> \<Otimes>\<^sub>M val_rv_law \<Sigma>' v) (PiM ?Q' (\<lambda>_. real_err_M)) (combine_pos \<zeta> ?Q') =
        distr (distr (P_table \<Sigma>') (?NQ \<Otimes>\<^sub>M ?NJ) (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)))
              (PiM ?Q' (\<lambda>_. real_err_M)) (combine_pos \<zeta> ?Q')"
    by (simp add: indep)
  also have "\<dots> = distr (P_table \<Sigma>') (PiM ?Q' (\<lambda>_. real_err_M))
                        (combine_pos \<zeta> ?Q' \<circ> (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)))"
    by (rule distr_distr[OF C_meas pair_m])
  also have "\<dots> = obs_law (\<eta>(\<zeta> \<mapsto> v)) \<Sigma>'" by (simp add: obs_law_def C_comp)
  finally show ?thesis ..
qed

lemma obs_equiv_new_instances:
  assumes "wf_state \<eta>1 \<Sigma>1" "wf_state \<eta>2 \<Sigma>2" "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    "\<zeta> \<notin> dom \<eta>1" "wf_table \<Sigma>1'" "wf_table \<Sigma>2'" "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" "\<Sigma>2 \<sqsubseteq> \<Sigma>2'"
    "shape_val v1 = shape_val v2" "wf_val v1" "wf_val v2"
    "reads_only_val (dom \<Sigma>1' - dom \<Sigma>1) v1" "reads_only_val (dom \<Sigma>2' - dom \<Sigma>2) v2"
    "val_rv_law \<Sigma>1' v1 = val_rv_law \<Sigma>2' v2"
  shows "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'"
proof -
  from assms(3) have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" and law_eq: "obs_law \<eta>1 \<Sigma>1 = obs_law \<eta>2 \<Sigma>2"
    by (simp_all add: obs_equiv_def obs_def)
  from shape_env_eq_dom[OF sh_eq] assms(4) have notin2: "\<zeta> \<notin> dom \<eta>2" by simp
  have sh': "shape_env (\<eta>1(\<zeta> \<mapsto> v1)) = shape_env (\<eta>2(\<zeta> \<mapsto> v2))"
  proof (intro ext)
    fix x
    show "shape_env (\<eta>1(\<zeta> \<mapsto> v1)) x = shape_env (\<eta>2(\<zeta> \<mapsto> v2)) x"
      using fun_cong[OF sh_eq, of x] assms(9) by (simp add: shape_env_def)
  qed
  from shape_env_eq_rv_pos[OF sh'] have Q'_eq: "rv_pos (\<eta>1(\<zeta> \<mapsto> v1)) = rv_pos (\<eta>2(\<zeta> \<mapsto> v2))" .
  have wf1': "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1'"
    by (rule wf_state_upd[OF wf_state_ext[OF assms(1,5,7)] assms(10)
          F1_enlarge[OF assms(12) Diff_subset]])
  have wf2': "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'"
    by (rule wf_state_upd[OF wf_state_ext[OF assms(2,6,8)] assms(11)
          F1_enlarge[OF assms(13) Diff_subset]])
  from obs_law_extend_indep[OF assms(1,4,5,7,10,12)]
       obs_law_extend_indep[OF assms(2) notin2 assms(6,8,11,13)]
       Q'_eq law_eq assms(14) sh' wf1' wf2'
  show ?thesis by (simp add: obs_equiv_def obs_def)
qed

lemmas A2_new_instances = obs_equiv_new_instances

lemma obs_equiv_replace_var:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2)"
    and wfe1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1" and wfe2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2"
    and nmem: "\<zeta> \<notin> dom \<eta>1" and nmem2: "\<zeta> \<notin> dom \<eta>2" and neq: "\<zeta> \<noteq> x" and nev: "v1 \<noteq> VVec []"
  shows "(\<eta>1(x \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>2(x \<mapsto> v2), \<Sigma>2) \<and>
         wf_state (\<eta>1(x \<mapsto> v1)) \<Sigma>1 \<and> wf_state (\<eta>2(x \<mapsto> v2)) \<Sigma>2"
proof -
  from eq have sh_eq: "shape_env (\<eta>1(\<zeta> \<mapsto> v1)) = shape_env (\<eta>2(\<zeta> \<mapsto> v2))"
    by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of \<zeta>] have shv: "shape_val v1 = shape_val v2" by (simp add: shape_env_def)
  from obs_equiv_forgetting[OF wfe1 wfe2 eq, of x]
  have eq_rm: "((\<eta>1(\<zeta> \<mapsto> v1))(x := None), \<Sigma>1) \<approx> ((\<eta>2(\<zeta> \<mapsto> v2))(x := None), \<Sigma>2)"
    and wfrm1: "wf_state ((\<eta>1(\<zeta> \<mapsto> v1))(x := None)) \<Sigma>1"
    and wfrm2: "wf_state ((\<eta>2(\<zeta> \<mapsto> v2))(x := None)) \<Sigma>2" by blast+
  have x_notin: "x \<notin> dom ((\<eta>1(\<zeta> \<mapsto> v1))(x := None))" by simp
  let ?h = "\<lambda>j y. y (\<zeta>, j)"
  have h_ok: "\<forall>j \<in> val_rv_pos v1. ?h j \<in> measurable (PiM (rv_pos ((\<eta>1(\<zeta> \<mapsto> v1))(x := None))) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos v1 j) \<omega> = ?h j (env_rv_tuple ((\<eta>1(\<zeta> \<mapsto> v1))(x := None)) \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos v2 j) \<omega> = ?h j (env_rv_tuple ((\<eta>2(\<zeta> \<mapsto> v2))(x := None)) \<omega>))"
  proof (intro ballI conjI allI)
    fix j assume j: "j \<in> val_rv_pos v1"
    from shape_val_eq_val_rv_pos[OF shv] j have j2: "j \<in> val_rv_pos v2" by simp
    from neq j have q1: "(\<zeta>, j) \<in> rv_pos ((\<eta>1(\<zeta> \<mapsto> v1))(x := None))"
      unfolding rv_pos_def by auto
    from neq j2 have q2: "(\<zeta>, j) \<in> rv_pos ((\<eta>2(\<zeta> \<mapsto> v2))(x := None))"
      unfolding rv_pos_def by auto
    show "?h j \<in> measurable (PiM (rv_pos ((\<eta>1(\<zeta> \<mapsto> v1))(x := None))) (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_component_singleton[OF q1])
    fix \<omega>
    show "at_val (val_at_pos v1 j) \<omega> = ?h j (env_rv_tuple ((\<eta>1(\<zeta> \<mapsto> v1))(x := None)) \<omega>)"
      using q1 neq by (simp add: env_rv_tuple_def)
    show "at_val (val_at_pos v2 j) \<omega> = ?h j (env_rv_tuple ((\<eta>2(\<zeta> \<mapsto> v2))(x := None)) \<omega>)"
      using q2 neq by (simp add: env_rv_tuple_def)
  qed
  from obs_equiv_computing[OF wfrm1 wfrm2 eq_rm x_notin shv nev h_ok]
  have eq_add: "(((\<eta>1(\<zeta> \<mapsto> v1))(x := None))(x \<mapsto> v1), \<Sigma>1) \<approx> (((\<eta>2(\<zeta> \<mapsto> v2))(x := None))(x \<mapsto> v2), \<Sigma>2)"
    and wfadd1: "wf_state (((\<eta>1(\<zeta> \<mapsto> v1))(x := None))(x \<mapsto> v1)) \<Sigma>1"
    and wfadd2: "wf_state (((\<eta>2(\<zeta> \<mapsto> v2))(x := None))(x \<mapsto> v2)) \<Sigma>2" by blast+
  have upd1: "(((\<eta>1(\<zeta> \<mapsto> v1))(x := None))(x \<mapsto> v1)) = (\<eta>1(x \<mapsto> v1))(\<zeta> \<mapsto> v1)"
    and upd2: "(((\<eta>2(\<zeta> \<mapsto> v2))(x := None))(x \<mapsto> v2)) = (\<eta>2(x \<mapsto> v2))(\<zeta> \<mapsto> v2)"
    using neq by (intro ext; auto simp: fun_upd_def)+
  have nmem1': "\<zeta> \<notin> dom (\<eta>1(x \<mapsto> v1))" and nmem2': "\<zeta> \<notin> dom (\<eta>2(x \<mapsto> v2))"
    using nmem nmem2 neq by simp_all
  from obs_equiv_forget_fresh[OF wfadd1[unfolded upd1] wfadd2[unfolded upd2] eq_add[unfolded upd1 upd2] nmem1' nmem2']
  show ?thesis .
qed

lemmas A2_replace_var = obs_equiv_replace_var

lemma obs_equiv_singleton_vec:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 z = Some (VScalar a1)" and h2: "\<eta>2 z = Some (VScalar a2)"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "(\<eta>1(\<zeta> \<mapsto> VVec [a1]), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> VVec [a2]), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VVec [a1])) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta> \<mapsto> VVec [a2])) \<Sigma>2"
proof -
  from eq have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of z] h1 h2 have sha: "shape_scalar a1 = shape_scalar a2"
    by (simp add: shape_env_def)
  let ?h = "\<lambda>_ y. y (z, 0)"
  have h_ok: "\<forall>j \<in> val_rv_pos (VVec [a1]). ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VVec [a1]) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VVec [a2]) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
  proof (intro ballI conjI allI)
    fix j assume hj: "j \<in> val_rv_pos (VVec [a1])"
    with sha have "j = 0 \<and> \<not> is_sreal a1 \<and> \<not> is_sreal a2" by (cases a1; cases a2) auto
    then have j0: "j = 0" and ns1: "\<not> is_sreal a1" and ns2: "\<not> is_sreal a2" by blast+
    from h1 ns1 have q1: "(z, 0) \<in> rv_pos \<eta>1" by (cases a1) (auto simp: rv_pos_def)
    from h2 ns2 have q2: "(z, 0) \<in> rv_pos \<eta>2" by (cases a2) (auto simp: rv_pos_def)
    show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_component_singleton[OF q1])
    fix \<omega>
    show "at_val (val_at_pos (VVec [a1]) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)"
      using j0 q1 h1 by (simp add: env_rv_tuple_def)
    show "at_val (val_at_pos (VVec [a2]) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>)"
      using j0 q2 h2 by (simp add: env_rv_tuple_def)
  qed
  have shv: "shape_val (VVec [a1]) = shape_val (VVec [a2])" using sha by simp
  from obs_equiv_computing[OF wf1 wf2 eq nmem shv _ h_ok] show ?thesis by simp
qed

lemmas A2_singleton_vec = obs_equiv_singleton_vec

lemma obs_equiv_cons_vec:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1a: "\<eta>1 z1 = Some (VScalar a1)" and h2a: "\<eta>2 z1 = Some (VScalar a2)"
    and h1b: "\<eta>1 z2 = Some (VVec as1)" and h2b: "\<eta>2 z2 = Some (VVec as2)"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "(\<eta>1(\<zeta> \<mapsto> VVec (a1 # as1)), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> VVec (a2 # as2)), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VVec (a1 # as1))) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta> \<mapsto> VVec (a2 # as2))) \<Sigma>2"
proof -
  from eq have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of z1] h1a h2a have sha: "shape_scalar a1 = shape_scalar a2"
    by (simp add: shape_env_def)
  from fun_cong[OF sh_eq, of z2] h1b h2b have shas: "shape_val (VVec as1) = shape_val (VVec as2)"
    by (simp add: shape_env_def)
  have shv: "shape_val (VVec (a1 # as1)) = shape_val (VVec (a2 # as2))" using sha shas by simp
  have l_as: "length as1 = length as2" by (rule shape_val_VVec_eq_len[OF shas])
  let ?h = "\<lambda>j y. if j = 0 then y (z1, 0) else y (z2, j - 1)"
  have h_ok: "\<forall>j \<in> val_rv_pos (VVec (a1 # as1)). ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VVec (a1 # as1)) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VVec (a2 # as2)) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
  proof (intro ballI conjI allI)
    fix j assume hj: "j \<in> val_rv_pos (VVec (a1 # as1))"
    from shape_val_eq_val_rv_pos[OF shv] hj have hj2: "j \<in> val_rv_pos (VVec (a2 # as2))" by simp
    show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
    proof (cases "j = 0")
      case True
      with hj h1a have "(z1, 0) \<in> rv_pos \<eta>1" by (cases a1) (auto simp: rv_pos_def)
      with True show ?thesis by (simp add: measurable_component_singleton)
    next
      case False
      with hj h1b have "(z2, j - 1) \<in> rv_pos \<eta>1" by (auto simp: rv_pos_def)
      with False show ?thesis by (simp add: measurable_component_singleton)
    qed
    fix \<omega>
    show "at_val (val_at_pos (VVec (a1 # as1)) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)"
    proof (cases "j = 0")
      case True
      with hj h1a have "(z1, 0) \<in> rv_pos \<eta>1" by (cases a1) (auto simp: rv_pos_def)
      with True h1a show ?thesis by (simp add: env_rv_tuple_def)
    next
      case False
      with hj h1b have "(z2, j - 1) \<in> rv_pos \<eta>1" by (auto simp: rv_pos_def)
      with False h1b show ?thesis by (simp add: env_rv_tuple_def)
    qed
    show "at_val (val_at_pos (VVec (a2 # as2)) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>)"
    proof (cases "j = 0")
      case True
      with hj2 h2a have "(z1, 0) \<in> rv_pos \<eta>2" by (cases a2) (auto simp: rv_pos_def)
      with True h2a show ?thesis by (simp add: env_rv_tuple_def)
    next
      case False
      with hj2 h2b have "(z2, j - 1) \<in> rv_pos \<eta>2" by (auto simp: rv_pos_def)
      with False h2b show ?thesis by (simp add: env_rv_tuple_def)
    qed
  qed
  from obs_equiv_computing[OF wf1 wf2 eq nmem shv _ h_ok] show ?thesis by simp
qed

lemmas A2_cons_vec = obs_equiv_cons_vec

lemma obs_equiv_extract_vec:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 z = Some (VVec vs1)" and h2: "\<eta>2 z = Some (VVec vs2)"
    and idx: "idx < length vs1" and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "(\<eta>1(\<zeta> \<mapsto> VScalar (vs1 ! idx)), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> VScalar (vs2 ! idx)), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VScalar (vs1 ! idx))) \<Sigma>1 \<and>
         wf_state (\<eta>2(\<zeta> \<mapsto> VScalar (vs2 ! idx))) \<Sigma>2"
proof -
  from eq have sh_eq: "shape_env \<eta>1 z = shape_env \<eta>2 z" by (simp add: obs_equiv_def obs_def)
  with h1 h2 have shv: "map shape_scalar vs1 = map shape_scalar vs2" by (simp add: shape_env_def)
  then have len_eq: "length vs1 = length vs2" by (rule map_eq_imp_length_eq)
  from shv idx len_eq have sha: "shape_scalar (vs1 ! idx) = shape_scalar (vs2 ! idx)"
    by (metis nth_map)
  show ?thesis
  proof (cases "vs1 ! idx")
    case (SReal r)
    with sha have vs2_eq: "vs2 ! idx = SReal r" by (cases "vs2 ! idx") simp_all
    with SReal have ok: "\<forall>j \<in> val_rv_pos (VScalar (vs1 ! idx)).
        (\<lambda>_. r) \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
        (\<forall>\<omega>. at_val (val_at_pos (VScalar (vs1 ! idx)) j) \<omega> = (\<lambda>_. r) (env_rv_tuple \<eta>1 \<omega>)) \<and>
        (\<forall>\<omega>. at_val (val_at_pos (VScalar (vs2 ! idx)) j) \<omega> = (\<lambda>_. r) (env_rv_tuple \<eta>2 \<omega>))"
      by simp
    from obs_equiv_computing[OF wf1 wf2 eq nmem _ _ ok] sha SReal vs2_eq
    show ?thesis by simp
  next
    case (SRV X)
    with sha obtain Y where y_eq: "vs2 ! idx = SRV Y"
      by (cases "vs2 ! idx") simp_all
    let ?h = "\<lambda>(_::nat) (y::pos \<Rightarrow> real_err). y (z, idx)"
    have q1: "(z, idx) \<in> rv_pos \<eta>1" using h1 idx SRV by (auto simp: rv_pos_def)
    have q2: "(z, idx) \<in> rv_pos \<eta>2" using h2 idx len_eq y_eq by (auto simp: rv_pos_def)
    have ok: "\<forall>j \<in> val_rv_pos (VScalar (vs1 ! idx)).
        ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
        (\<forall>\<omega>. at_val (val_at_pos (VScalar (vs1 ! idx)) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
        (\<forall>\<omega>. at_val (val_at_pos (VScalar (vs2 ! idx)) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
      using SRV y_eq h1 h2 q1 q2 measurable_component_singleton[OF q1]
      by (auto simp: env_rv_tuple_def)
    from obs_equiv_computing[OF wf1 wf2 eq nmem _ _ ok] sha SRV y_eq
    show ?thesis by simp
  qed
qed

end
