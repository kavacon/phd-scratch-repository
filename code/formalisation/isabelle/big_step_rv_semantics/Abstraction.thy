theory Abstraction
  imports Denotation ObsEquiv
begin

text \<open>
  Abstraction theorems (A3--A5) showing that denotational evaluation respects
  observational equivalence (\<open>\<approx>\<close>) and lifts to observation space.

  - \<open>A3\<close>: operator computation (\<open>A3_op_val_computing\<close>), independent resampling
    (\<open>A3_dist_indep_step\<close>), and structural expression abstraction
    (\<open>A3_expr_abstraction\<close>) via \<open>expr_obs_congruent\<close>.
  - \<open>A4\<close>: statement and program abstraction (\<open>A4_stmt_abstraction\<close>,
    \<open>A4_prog_abstraction\<close>).
  - \<open>A5\<close>: quotient lifting to well-formed observations (\<open>denote_stmt_obs\<close>,
    \<open>denote_prog_obs\<close>) and sequential compositionality (\<open>A5_lifted_seq\<close>).
\<close>

section \<open>A3: Expression Abstraction\<close>

text \<open>
  Projection of scalar shapes from observable RV tuples, operator-level
  congruence helpers, and structural induction over expressions.
\<close>

definition scalar_proj :: "scalar_shape \<Rightarrow> pos \<Rightarrow> (pos \<Rightarrow> real_err) \<Rightarrow> real_err" where
  "scalar_proj s q y = (case s of ShReal r \<Rightarrow> r | ShRV \<Rightarrow> y q)"

lemma measurable_scalar_proj:
  "(s = ShRV \<Longrightarrow> q \<in> Q) \<Longrightarrow> scalar_proj s q \<in> measurable (PiM Q (\<lambda>_. real_err_M)) real_err_M"
  unfolding scalar_proj_def by (cases s) (simp_all add: measurable_component_singleton)

lemma scalar_proj_eval:
  assumes "shape_scalar a = s"
    and "s = ShRV \<Longrightarrow> q \<in> rv_pos \<eta> \<and> at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega> = at_val a \<omega>"
  shows "at_val a \<omega> = scalar_proj s q (env_rv_tuple \<eta> \<omega>)"
  using assms(2) unfolding assms(1)[symmetric] by (cases a) (auto simp: scalar_proj_def env_rv_tuple_def)

lemma op_scalar_proj_ok:
  assumes sa: "shape_scalar a1 = shape_scalar a2"
    and sb: "shape_scalar b1 = shape_scalar b2"
    and qa1: "shape_scalar a1 = ShRV \<Longrightarrow>
      q1 \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 (fst q1))) (snd q1)) \<omega> = at_val a1 \<omega>)"
    and qa2: "shape_scalar a2 = ShRV \<Longrightarrow>
      q1 \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 (fst q1))) (snd q1)) \<omega> = at_val a2 \<omega>)"
    and qb1: "shape_scalar b1 = ShRV \<Longrightarrow>
      q2 \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 (fst q2))) (snd q2)) \<omega> = at_val b1 \<omega>)"
    and qb2: "shape_scalar b2 = ShRV \<Longrightarrow>
      q2 \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 (fst q2))) (snd q2)) \<omega> = at_val b2 \<omega>)"
  shows "(\<lambda>y. strict_op b' (scalar_proj (shape_scalar a1) q1 y) (scalar_proj (shape_scalar b1) q2 y))
           \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
         (\<forall>\<omega>. at_val (op_scalar a1 b' b1) \<omega> =
           strict_op b' (scalar_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>1 \<omega>))
                        (scalar_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>1 \<omega>))) \<and>
         (\<forall>\<omega>. at_val (op_scalar a2 b' b2) \<omega> =
           strict_op b' (scalar_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>2 \<omega>))
                        (scalar_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>2 \<omega>)))"
proof (intro conjI allI)
  show "(\<lambda>y. strict_op b' (scalar_proj (shape_scalar a1) q1 y) (scalar_proj (shape_scalar b1) q2 y))
          \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
    by (rule measurable_strict_op_comp[OF measurable_scalar_proj measurable_scalar_proj])
       (use qa1 qb1 in auto)
  fix \<omega>
  have e1: "at_val a1 \<omega> = scalar_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>1 \<omega>)"
    using scalar_proj_eval[OF refl, of a1 q1 \<eta>1 \<omega>] qa1 by auto
  have e2: "at_val b1 \<omega> = scalar_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>1 \<omega>)"
    using scalar_proj_eval[OF refl, of b1 q2 \<eta>1 \<omega>] qb1 by auto
  have e3: "at_val a2 \<omega> = scalar_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>2 \<omega>)"
    using scalar_proj_eval[OF sa[symmetric], of q1 \<eta>2 \<omega>] sa qa2 by auto
  have e4: "at_val b2 \<omega> = scalar_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>2 \<omega>)"
    using scalar_proj_eval[OF sb[symmetric], of q2 \<eta>2 \<omega>] sb qb2 by auto
  show "at_val (op_scalar a1 b' b1) \<omega> =
        strict_op b' (scalar_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>1 \<omega>))
                     (scalar_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>1 \<omega>))"
    using e1 e2 by (cases a1; cases b1) simp_all
  show "at_val (op_scalar a2 b' b2) \<omega> =
        strict_op b' (scalar_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>2 \<omega>))
                     (scalar_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>2 \<omega>))"
    using e3 e4 by (cases a2; cases b2) simp_all
qed

lemma op_val_vec_zip_computing:
  assumes shv1: "shape_val (VVec vs1) = shape_val (VVec vs2)"
    and shv2: "shape_val (VVec ws1) = shape_val (VVec ws2)"
    and h11: "\<eta>1 z1 = Some (VVec vs1)" and h12: "\<eta>2 z1 = Some (VVec vs2)"
    and h21: "\<eta>1 z2 = Some (VVec ws1)" and h22: "\<eta>2 z2 = Some (VVec ws2)"
    and ne: "vs1 \<noteq> []" and len_vw: "length vs1 = length ws1"
    and w1_eq: "w1 = VVec (map2 (\<lambda>a b. op_scalar a b' b) vs1 ws1)"
    and w2_eq: "w2 = VVec (map2 (\<lambda>a b. op_scalar a b' b) vs2 ws2)"
  shows "\<exists>h. shape_val w1 = shape_val w2 \<and> w1 \<noteq> VVec [] \<and>
    (\<forall>j \<in> val_rv_pos w1. h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = h j (env_rv_tuple \<eta>2 \<omega>)))"
proof -
  have len_v: "length vs1 = length vs2" by (rule shape_val_VVec_eq_len[OF shv1])
  have len_w: "length ws1 = length ws2" by (rule shape_val_VVec_eq_len[OF shv2])
  have sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
    using shv1 by (auto intro: map_shape_scalar_nth)
  have sb: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (ws1 ! j) = shape_scalar (ws2 ! j)"
    using shv2 len_vw by (auto intro: map_shape_scalar_nth)
  let ?h = "\<lambda>j y. strict_op b' (scalar_proj (shape_scalar (vs1 ! j)) (z1, j) y)
                                (scalar_proj (shape_scalar (ws1 ! j)) (z2, j) y)"
  have shw: "shape_val w1 = shape_val w2"
    unfolding w1_eq w2_eq by (rule shape_val_map2_op[OF len_vw len_v len_w sa sb])
  have h_ok: "\<forall>j \<in> val_rv_pos w1. ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
                (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
                (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
  proof
    fix j assume hj: "j \<in> val_rv_pos w1"
    with w1_eq len_vw have j: "j < length vs1" by simp
    have q11: "shape_scalar (vs1 ! j) = ShRV \<Longrightarrow>
      (z1, j) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z1)) j) \<omega> = at_val (vs1 ! j) \<omega>)"
      using h11 j by (cases "vs1 ! j") (auto simp: rv_pos_def)
    have q12: "shape_scalar (vs2 ! j) = ShRV \<Longrightarrow>
      (z1, j) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z1)) j) \<omega> = at_val (vs2 ! j) \<omega>)"
      using h12 j len_v by (cases "vs2 ! j") (auto simp: rv_pos_def)
    have q21: "shape_scalar (ws1 ! j) = ShRV \<Longrightarrow>
      (z2, j) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z2)) j) \<omega> = at_val (ws1 ! j) \<omega>)"
      using h21 j len_vw by (cases "ws1 ! j") (auto simp: rv_pos_def)
    have q22: "shape_scalar (ws2 ! j) = ShRV \<Longrightarrow>
      (z2, j) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z2)) j) \<omega> = at_val (ws2 ! j) \<omega>)"
      using h22 j len_vw len_w by (cases "ws2 ! j") (auto simp: rv_pos_def)
    have j_all: "j < length ws1" "j < length vs2" "j < length ws2"
      using j len_vw len_v len_w by simp_all
    from op_scalar_proj_ok[OF sa[OF j] sb[OF j], of "(z1, j)" \<eta>1 \<eta>2 "(z2, j)" b']
         q11 q12 q21 q22 j j_all w1_eq w2_eq
    show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
          (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
          (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))" by simp
  qed
  have ne_ws: "ws1 \<noteq> []" using ne len_vw by (cases vs1; cases ws1) simp_all
  from shw h_ok w1_eq ne ne_ws len_vw show ?thesis by (intro exI[of _ ?h]) simp
qed

lemma op_val_vec_map_computing:
  assumes shv: "shape_val (VVec vs1) = shape_val (VVec vs2)"
    and shc: "shape_scalar c1 = shape_scalar c2"
    and hv1: "\<eta>1 zv = Some (VVec vs1)" and hv2: "\<eta>2 zv = Some (VVec vs2)"
    and hc1: "\<eta>1 zc = Some (VScalar c1)" and hc2: "\<eta>2 zc = Some (VScalar c2)"
    and ne: "vs1 \<noteq> []"
    and w1_eq: "w1 = VVec (map (\<lambda>a. op_scalar a b' c1) vs1)"
    and w2_eq: "w2 = VVec (map (\<lambda>a. op_scalar a b' c2) vs2)"
  shows "\<exists>h. shape_val w1 = shape_val w2 \<and> w1 \<noteq> VVec [] \<and>
    (\<forall>j \<in> val_rv_pos w1. h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = h j (env_rv_tuple \<eta>2 \<omega>)))"
proof -
  have len_v: "length vs1 = length vs2" by (rule shape_val_VVec_eq_len[OF shv])
  have sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
    using shv by (auto intro: map_shape_scalar_nth)
  let ?h = "\<lambda>j y. strict_op b' (scalar_proj (shape_scalar (vs1 ! j)) (zv, j) y)
                                (scalar_proj (shape_scalar c1) (zc, 0) y)"
  have shw: "shape_val w1 = shape_val w2"
    unfolding w1_eq w2_eq by (rule shape_val_map_op[OF len_v shc sa])
  have h_ok: "\<forall>j \<in> val_rv_pos w1. ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
                (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
                (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
  proof
    fix j assume hj: "j \<in> val_rv_pos w1"
    with w1_eq have j: "j < length vs1" by simp
    have q11: "shape_scalar (vs1 ! j) = ShRV \<Longrightarrow>
      (zv, j) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 zv)) j) \<omega> = at_val (vs1 ! j) \<omega>)"
      using hv1 j by (cases "vs1 ! j") (auto simp: rv_pos_def)
    have q12: "shape_scalar (vs2 ! j) = ShRV \<Longrightarrow>
      (zv, j) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 zv)) j) \<omega> = at_val (vs2 ! j) \<omega>)"
      using hv2 j len_v by (cases "vs2 ! j") (auto simp: rv_pos_def)
    have q21: "shape_scalar c1 = ShRV \<Longrightarrow>
      (zc, 0) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 zc)) 0) \<omega> = at_val c1 \<omega>)"
      using hc1 by (cases c1) (auto simp: rv_pos_def)
    have q22: "shape_scalar c2 = ShRV \<Longrightarrow>
      (zc, 0) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 zc)) 0) \<omega> = at_val c2 \<omega>)"
      using hc2 by (cases c2) (auto simp: rv_pos_def)
    have j2: "j < length vs2" using j len_v by simp
    from op_scalar_proj_ok[OF sa[OF j] shc, of "(zv, j)" \<eta>1 \<eta>2 "(zc, 0)" b']
         q11 q12 q21 q22 j j2 w1_eq w2_eq
    show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
          (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
          (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))" by simp
  qed
  from shw h_ok w1_eq ne show ?thesis by (intro exI[of _ ?h]) simp
qed

lemma A3_op_val_computing:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h11: "\<eta>1 z1 = Some v11" and h12: "\<eta>2 z1 = Some v12"
    and h21: "\<eta>1 z2 = Some v21" and h22: "\<eta>2 z2 = Some v22"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "(op_val v11 bop v21 \<noteq> None) \<longleftrightarrow> (op_val v12 bop v22 \<noteq> None)"
    and "op_val v11 bop v21 = Some w1 \<Longrightarrow> op_val v12 bop v22 = Some w2 \<Longrightarrow>
         (\<eta>1(\<zeta> \<mapsto> w1), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> w2), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> w1)) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta> \<mapsto> w2)) \<Sigma>2"
proof -
  from eq have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of z1] h11 h12 have shv1: "shape_val v11 = shape_val v12"
    by (simp add: shape_env_def)
  from fun_cong[OF sh_eq, of z2] h21 h22 have shv2: "shape_val v21 = shape_val v22"
    by (simp add: shape_env_def)
  have op_none_iff: "(op_val v11 bop v21 \<noteq> None) \<longleftrightarrow> (op_val v12 bop v22 \<noteq> None)"
  proof (cases v11)
    case (VScalar a)
    show ?thesis
    proof (cases v21)
      case (VScalar b)
      with \<open>v11 = VScalar a\<close> shv1 shv2 obtain a' b' where "v12 = VScalar a'" "v22 = VScalar b'"
        by (cases v12; cases v22) auto
      with \<open>v11 = VScalar a\<close> VScalar show ?thesis by (cases bop) simp_all
    next
      case (VVec vs)
      with \<open>v11 = VScalar a\<close> shv1 shv2 obtain a' ws where "v12 = VScalar a'" "v22 = VVec ws" "length vs = length ws"
        by (cases v12; cases v22) (auto dest: map_eq_imp_length_eq)
      then have neq: "(vs = []) \<longleftrightarrow> (ws = [])" by (cases vs; cases ws; simp)
      with \<open>v11 = VScalar a\<close> VVec \<open>v12 = _\<close> \<open>v22 = _\<close> show ?thesis by (cases bop) auto
    qed
  next
    case (VVec vs)
    show ?thesis
    proof (cases v21)
      case (VScalar b)
      with \<open>v11 = VVec vs\<close> shv1 shv2 obtain ws b' where "v12 = VVec ws" "v22 = VScalar b'" "length vs = length ws"
        by (cases v12; cases v22) (auto dest: map_eq_imp_length_eq)
      then have neq: "(vs = []) \<longleftrightarrow> (ws = [])" by (cases vs; cases ws; simp)
      with \<open>v11 = VVec vs\<close> VScalar \<open>v12 = _\<close> \<open>v22 = _\<close> show ?thesis by (cases bop) auto
    next
      case (VVec ws)
      with \<open>v11 = VVec vs\<close> shv1 shv2 obtain vs' ws' where "v12 = VVec vs'" "v22 = VVec ws'"
        "length vs = length vs'" "length ws = length ws'"
        by (cases v12; cases v22) (auto dest: map_eq_imp_length_eq)
      then have neq: "(vs = []) \<longleftrightarrow> (vs' = [])" by (cases vs; cases vs'; simp)
      moreover have mul_vv:
        "\<And>xs ys. (op_val (VVec xs) Mul (VVec ys) \<noteq> None) \<longleftrightarrow> (xs \<noteq> [] \<and> length xs = length ys)"
        by (simp split: if_splits)
      ultimately show ?thesis using \<open>v11 = VVec vs\<close> VVec \<open>v12 = _\<close> \<open>v22 = _\<close>
        \<open>length vs = length vs'\<close> \<open>length ws = length ws'\<close>
        by (cases bop) (simp_all add: mul_vv)
    qed
  qed
  then show "(op_val v11 bop v21 \<noteq> None) \<longleftrightarrow> (op_val v12 bop v22 \<noteq> None)" .

  assume w1: "op_val v11 bop v21 = Some w1" and w2: "op_val v12 bop v22 = Some w2"
  have "\<exists>h. shape_val w1 = shape_val w2 \<and> w1 \<noteq> VVec [] \<and>
    (\<forall>j \<in> val_rv_pos w1. h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = h j (env_rv_tuple \<eta>2 \<omega>)))"
  proof (cases v11; cases v21)
    fix sa1 sb1 assume v11_eq: "v11 = VScalar sa1" and v21_eq: "v21 = VScalar sb1"
    with shv1 shv2 obtain sa2 sb2 where
      v12_eq: "v12 = VScalar sa2" and v22_eq: "v22 = VScalar sb2"
      and sa: "shape_scalar sa1 = shape_scalar sa2"
      and sb: "shape_scalar sb1 = shape_scalar sb2"
      by (cases v12; cases v22) auto
    from v11_eq v21_eq v12_eq v22_eq w1 w2
    have w1_eq: "w1 = VScalar (op_scalar sa1 bop sb1)"
      and w2_eq: "w2 = VScalar (op_scalar sa2 bop sb2)" by simp_all
    have q11: "shape_scalar sa1 = ShRV \<Longrightarrow>
      (z1, 0) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z1)) 0) \<omega> = at_val sa1 \<omega>)"
      using v11_eq h11 by (cases sa1) (auto simp: rv_pos_def)
    have q12: "shape_scalar sa2 = ShRV \<Longrightarrow>
      (z1, 0) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z1)) 0) \<omega> = at_val sa2 \<omega>)"
      using v12_eq h12 by (cases sa2) (auto simp: rv_pos_def)
    have q21: "shape_scalar sb1 = ShRV \<Longrightarrow>
      (z2, 0) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z2)) 0) \<omega> = at_val sb1 \<omega>)"
      using v21_eq h21 by (cases sb1) (auto simp: rv_pos_def)
    have q22: "shape_scalar sb2 = ShRV \<Longrightarrow>
      (z2, 0) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z2)) 0) \<omega> = at_val sb2 \<omega>)"
      using v22_eq h22 by (cases sb2) (auto simp: rv_pos_def)
    from op_scalar_proj_ok[OF sa sb, of "(z1, 0)" \<eta>1 \<eta>2 "(z2, 0)" bop] q11 q12 q21 q22
         shape_scalar_op_scalar[OF sa sb, of bop] w1_eq w2_eq
    show ?thesis
      by (intro exI[of _ "\<lambda>_ y. strict_op bop (scalar_proj (shape_scalar sa1) (z1, 0) y)
                                              (scalar_proj (shape_scalar sb1) (z2, 0) y)"]) auto
  next
    fix c1 vs1 assume v11_eq: "v11 = VScalar c1" and v21_eq: "v21 = VVec vs1"
    with shv1 shv2 obtain c2 vs2 where
      v12_eq: "v12 = VScalar c2" and v22_eq: "v22 = VVec vs2"
      by (cases v12; cases v22) auto
    show ?thesis
    proof (cases bop)
      case Mul
      from v11_eq v21_eq v12_eq v22_eq Mul w1 w2
      have ne: "vs1 \<noteq> []" and w1_eq: "w1 = VVec (map (\<lambda>a. op_scalar a Mul c1) vs1)"
        and w2_eq: "w2 = VVec (map (\<lambda>a. op_scalar a Mul c2) vs2)" by (auto split: if_splits)
      have shv: "shape_val (VVec vs1) = shape_val (VVec vs2)" using shv2 v21_eq v22_eq by simp
      have shc: "shape_scalar c1 = shape_scalar c2" using shv1 v11_eq v12_eq by simp
      show ?thesis
        by (rule op_val_vec_map_computing[OF shv shc h21[unfolded v21_eq] h22[unfolded v22_eq]
              h11[unfolded v11_eq] h12[unfolded v12_eq] ne w1_eq w2_eq])
    qed (use v11_eq v21_eq w1 in simp_all)
  next
    fix vs1 c1 assume v11_eq: "v11 = VVec vs1" and v21_eq: "v21 = VScalar c1"
    with shv1 shv2 obtain vs2 c2 where
      v12_eq: "v12 = VVec vs2" and v22_eq: "v22 = VScalar c2"
      by (cases v12; cases v22) auto
    have shv: "shape_val (VVec vs1) = shape_val (VVec vs2)" using shv1 v11_eq v12_eq by simp
    have shc: "shape_scalar c1 = shape_scalar c2" using shv2 v21_eq v22_eq by simp
    show ?thesis
    proof (cases bop)
      case Mul
      from v11_eq v21_eq v12_eq v22_eq Mul w1 w2
      have ne: "vs1 \<noteq> []" and w1_eq: "w1 = VVec (map (\<lambda>a. op_scalar a Mul c1) vs1)"
        and w2_eq: "w2 = VVec (map (\<lambda>a. op_scalar a Mul c2) vs2)" by (auto split: if_splits)
      show ?thesis
        by (rule op_val_vec_map_computing[OF shv shc h11[unfolded v11_eq] h12[unfolded v12_eq]
              h21[unfolded v21_eq] h22[unfolded v22_eq] ne w1_eq w2_eq])
    next
      case Div
      from v11_eq v21_eq v12_eq v22_eq Div w1 w2
      have ne: "vs1 \<noteq> []" and w1_eq: "w1 = VVec (map (\<lambda>a. op_scalar a Div c1) vs1)"
        and w2_eq: "w2 = VVec (map (\<lambda>a. op_scalar a Div c2) vs2)" by (auto split: if_splits)
      show ?thesis
        by (rule op_val_vec_map_computing[OF shv shc h11[unfolded v11_eq] h12[unfolded v12_eq]
              h21[unfolded v21_eq] h22[unfolded v22_eq] ne w1_eq w2_eq])
    qed (use v11_eq v21_eq w1 in simp_all)
  next
    fix vs1 ws1 assume v11_eq: "v11 = VVec vs1" and v21_eq: "v21 = VVec ws1"
    with shv1 shv2 obtain vs2 ws2 where
      v12_eq: "v12 = VVec vs2" and v22_eq: "v22 = VVec ws2"
      by (cases v12; cases v22) auto
    have shva: "shape_val (VVec vs1) = shape_val (VVec vs2)" using shv1 v11_eq v12_eq by simp
    have shvb: "shape_val (VVec ws1) = shape_val (VVec ws2)" using shv2 v21_eq v22_eq by simp
    show ?thesis
    proof (cases bop)
      case Add
      from v11_eq v21_eq v12_eq v22_eq Add w1 w2
      have ne: "vs1 \<noteq> []" and l1: "length vs1 = length ws1"
        and w1_eq: "w1 = VVec (map2 (\<lambda>a b. op_scalar a Add b) vs1 ws1)"
        and w2_eq: "w2 = VVec (map2 (\<lambda>a b. op_scalar a Add b) vs2 ws2)" by (auto split: if_splits)
      show ?thesis
        by (rule op_val_vec_zip_computing[OF shva shvb h11[unfolded v11_eq] h12[unfolded v12_eq]
              h21[unfolded v21_eq] h22[unfolded v22_eq] ne l1 w1_eq w2_eq])
    next
      case Sub
      from v11_eq v21_eq v12_eq v22_eq Sub w1 w2
      have ne: "vs1 \<noteq> []" and l1: "length vs1 = length ws1"
        and w1_eq: "w1 = VVec (map2 (\<lambda>a b. op_scalar a Sub b) vs1 ws1)"
        and w2_eq: "w2 = VVec (map2 (\<lambda>a b. op_scalar a Sub b) vs2 ws2)" by (auto split: if_splits)
      show ?thesis
        by (rule op_val_vec_zip_computing[OF shva shvb h11[unfolded v11_eq] h12[unfolded v12_eq]
              h21[unfolded v21_eq] h22[unfolded v22_eq] ne l1 w1_eq w2_eq])
    next
      case Mul
      from v11_eq v21_eq Mul w1 have ne: "vs1 \<noteq> []" and l1: "length vs1 = length ws1"
        by (auto split: if_splits)
      have l2: "length vs1 = length vs2" by (rule shape_val_VVec_eq_len[OF shva])
      have l3: "length ws1 = length ws2" by (rule shape_val_VVec_eq_len[OF shvb])
      have sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
        using shva by (auto intro: map_shape_scalar_nth)
      have sb: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (ws1 ! j) = shape_scalar (ws2 ! j)"
        using shvb l1 by (auto intro: map_shape_scalar_nth)
      have rv_eq1: "(\<forall>a \<in> set vs1. is_sreal a) \<longleftrightarrow> (\<forall>a \<in> set vs2. is_sreal a)"
        using l2 sa by (auto simp: all_set_conv_all_nth) (meson shape_scalar_eq_is_sreal)+
      have rv_eq2: "(\<forall>b \<in> set ws1. is_sreal b) \<longleftrightarrow> (\<forall>b \<in> set ws2. is_sreal b)"
        using l1 l3 sb by (auto simp: all_set_conv_all_nth) (meson shape_scalar_eq_is_sreal)+
      have real_iff: "((\<forall>a \<in> set vs1. is_sreal a) \<and> (\<forall>b \<in> set ws1. is_sreal b)) \<longleftrightarrow>
                      ((\<forall>a \<in> set vs2. is_sreal a) \<and> (\<forall>b \<in> set ws2. is_sreal b))"
        using rv_eq1 rv_eq2 by blast
      show ?thesis
      proof (cases "(\<forall>a \<in> set vs1. is_sreal a) \<and> (\<forall>b \<in> set ws1. is_sreal b)")
        case True
        have eq_v: "vs1 = vs2"
        proof (rule nth_equalityI)
          show "length vs1 = length vs2" by (rule l2)
        next
          fix j assume j: "j < length vs1"
          from True nth_mem[OF j] have "is_sreal (vs1 ! j)" by blast
          from shape_scalar_is_sreal_eq[OF sa[OF j] this] show "vs1 ! j = vs2 ! j" .
        qed
        have eq_w: "ws1 = ws2"
        proof (rule nth_equalityI)
          show "length ws1 = length ws2" by (rule l3)
        next
          fix j assume j: "j < length ws1"
          from True nth_mem[OF j] j l1 have "is_sreal (ws1 ! j)" and j1: "j < length vs1" by auto
          from shape_scalar_is_sreal_eq[OF sb[OF j1] this(1)] show "ws1 ! j = ws2 ! j" .
        qed
        with v11_eq v21_eq v12_eq v22_eq Mul w1 w2 True eq_v eq_w
        show ?thesis by (auto split: if_splits)
      next
        case False
        with v11_eq v21_eq v12_eq v22_eq Mul w1 w2 ne l1 l2 l3 real_iff obtain r1 r2 where
          w1_eq: "w1 = VScalar (SRV r1)" and w2_eq: "w2 = VScalar (SRV r2)"
          and r1_def: "r1 = (\<lambda>\<omega>. strict_sum (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs1 ws1))"
          and r2_def: "r2 = (\<lambda>\<omega>. strict_sum (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs2 ws2))"
          by (auto split: if_splits)
        let ?fs = "map (\<lambda>k y. strict_op Mul (scalar_proj (shape_scalar (vs1 ! k)) (z1, k) y)
                                            (scalar_proj (shape_scalar (ws1 ! k)) (z2, k) y)) [0..<length vs1]"
        let ?h = "\<lambda>_ y. strict_sum (map (\<lambda>f. f y) ?fs)"
        have fs_m: "\<And>f. f \<in> set ?fs \<Longrightarrow> f \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
        proof -
          fix f assume "f \<in> set ?fs"
          then obtain k where k: "k < length vs1"
            and fk: "f = (\<lambda>y. strict_op Mul (scalar_proj (shape_scalar (vs1 ! k)) (z1, k) y)
                                            (scalar_proj (shape_scalar (ws1 ! k)) (z2, k) y))" by auto
          have q1: "shape_scalar (vs1 ! k) = ShRV \<Longrightarrow> (z1, k) \<in> rv_pos \<eta>1"
            using v11_eq h11 k by (cases "vs1 ! k") (auto simp: rv_pos_def)
          have q2: "shape_scalar (ws1 ! k) = ShRV \<Longrightarrow> (z2, k) \<in> rv_pos \<eta>1"
            using v21_eq h21 k l1 by (cases "ws1 ! k") (auto simp: rv_pos_def)
          show "f \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
            unfolding fk by (rule measurable_strict_op_comp[OF measurable_scalar_proj measurable_scalar_proj])
                            (use q1 q2 in auto)
        qed
        have h_m: "?h 0 \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
          unfolding strict_sum_def by (rule measurable_foldl_strict_op[OF _ fs_m]) simp
        have e1: "\<And>\<omega>. r1 \<omega> = ?h 0 (env_rv_tuple \<eta>1 \<omega>)"
        proof -
          fix \<omega>
          have "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs1 ws1 =
                map (\<lambda>f. f (env_rv_tuple \<eta>1 \<omega>)) ?fs"
          proof (rule nth_equalityI)
            fix k assume k: "k < length (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs1 ws1)"
            with l1 have kv: "k < length vs1" by simp
            have q11: "shape_scalar (vs1 ! k) = ShRV \<Longrightarrow>
              (z1, k) \<in> rv_pos \<eta>1 \<and> at_val (val_at_pos (the (\<eta>1 z1)) k) \<omega> = at_val (vs1 ! k) \<omega>"
              using v11_eq h11 kv by (cases "vs1 ! k") (auto simp: rv_pos_def)
            have q21: "shape_scalar (ws1 ! k) = ShRV \<Longrightarrow>
              (z2, k) \<in> rv_pos \<eta>1 \<and> at_val (val_at_pos (the (\<eta>1 z2)) k) \<omega> = at_val (ws1 ! k) \<omega>"
              using v21_eq h21 kv l1 by (cases "ws1 ! k") (auto simp: rv_pos_def)
            show "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs1 ws1 ! k =
                  map (\<lambda>f. f (env_rv_tuple \<eta>1 \<omega>)) ?fs ! k"
              using kv l1 scalar_proj_eval[OF refl, of "vs1 ! k" "(z1, k)" \<eta>1 \<omega>]
                    scalar_proj_eval[OF refl, of "ws1 ! k" "(z2, k)" \<eta>1 \<omega>] q11 q21 by simp
          qed (simp add: l1)
          then show "r1 \<omega> = ?h 0 (env_rv_tuple \<eta>1 \<omega>)" by (simp add: r1_def)
        qed
        have e2: "\<And>\<omega>. r2 \<omega> = ?h 0 (env_rv_tuple \<eta>2 \<omega>)"
        proof -
          fix \<omega>
          have "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs2 ws2 =
                map (\<lambda>f. f (env_rv_tuple \<eta>2 \<omega>)) ?fs"
          proof (rule nth_equalityI)
            fix k assume k: "k < length (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs2 ws2)"
            with l1 l2 l3 have kv: "k < length vs1" by simp
            have q12: "shape_scalar (vs2 ! k) = ShRV \<Longrightarrow>
              (z1, k) \<in> rv_pos \<eta>2 \<and> at_val (val_at_pos (the (\<eta>2 z1)) k) \<omega> = at_val (vs2 ! k) \<omega>"
              using v12_eq h12 kv l2 by (cases "vs2 ! k") (auto simp: rv_pos_def)
            have q22: "shape_scalar (ws2 ! k) = ShRV \<Longrightarrow>
              (z2, k) \<in> rv_pos \<eta>2 \<and> at_val (val_at_pos (the (\<eta>2 z2)) k) \<omega> = at_val (ws2 ! k) \<omega>"
              using v22_eq h22 kv l1 l3 by (cases "ws2 ! k") (auto simp: rv_pos_def)
            have kv2: "k < length vs2" "k < length ws2" using kv l1 l2 l3 by simp_all
            show "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs2 ws2 ! k =
                  map (\<lambda>f. f (env_rv_tuple \<eta>2 \<omega>)) ?fs ! k"
              using kv kv2 sa[OF kv] sb[OF kv]
                    scalar_proj_eval[OF sa[OF kv, symmetric], of "(z1, k)" \<eta>2 \<omega>]
                    scalar_proj_eval[OF sb[OF kv, symmetric], of "(z2, k)" \<eta>2 \<omega>]
                    q12 q22 by simp
          qed (use l1 l2 l3 in auto)
          then show "r2 \<omega> = ?h 0 (env_rv_tuple \<eta>2 \<omega>)" by (simp add: r2_def)
        qed
        from w1_eq w2_eq h_m e1 e2 show ?thesis by (intro exI[of _ ?h]) simp
      qed
    next
      case Div
      with v11_eq v21_eq w1 show ?thesis by simp
    qed
  qed
  then obtain h where shw: "shape_val w1 = shape_val w2" and nev: "w1 \<noteq> VVec []"
    and h_ok: "\<forall>j \<in> val_rv_pos w1. h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = h j (env_rv_tuple \<eta>2 \<omega>))" by blast
  from obs_equiv_computing[OF wf1 wf2 eq nmem shw nev h_ok] show
    "(\<eta>1(\<zeta> \<mapsto> w1), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> w2), \<Sigma>2) \<and> wf_state (\<eta>1(\<zeta> \<mapsto> w1)) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta> \<mapsto> w2)) \<Sigma>2" .
qed

definition expr_obs_congruent ::
  "(val_env \<Rightarrow> law_table \<Rightarrow> ('a \<times> law_table) option) \<Rightarrow> ('a \<Rightarrow> val) \<Rightarrow>
   val_env \<Rightarrow> law_table \<Rightarrow> val_env \<Rightarrow> law_table \<Rightarrow> bool" where
  "expr_obs_congruent f wrap \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 \<longleftrightarrow>
     ((\<exists>v1 \<Sigma>1'. f \<eta>1 \<Sigma>1 = Some (v1, \<Sigma>1')) \<longleftrightarrow> (\<exists>v2 \<Sigma>2'. f \<eta>2 \<Sigma>2 = Some (v2, \<Sigma>2'))) \<and>
     (\<forall>v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>. f \<eta>1 \<Sigma>1 = Some (v1, \<Sigma>1') \<longrightarrow> f \<eta>2 \<Sigma>2 = Some (v2, \<Sigma>2') \<longrightarrow>
        \<zeta> \<notin> dom \<eta>1 \<longrightarrow>
        (\<eta>1(\<zeta> \<mapsto> wrap v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> wrap v2), \<Sigma>2') \<and>
        wf_state (\<eta>1(\<zeta> \<mapsto> wrap v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> wrap v2)) \<Sigma>2' \<and>
        \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2')"

lemma expr_obs_congruent_I:
  assumes "((\<exists>v1 \<Sigma>1'. f \<eta>1 \<Sigma>1 = Some (v1, \<Sigma>1')) \<longleftrightarrow> (\<exists>v2 \<Sigma>2'. f \<eta>2 \<Sigma>2 = Some (v2, \<Sigma>2')))"
    and "\<And>v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>. f \<eta>1 \<Sigma>1 = Some (v1, \<Sigma>1') \<Longrightarrow> f \<eta>2 \<Sigma>2 = Some (v2, \<Sigma>2') \<Longrightarrow>
           \<zeta> \<notin> dom \<eta>1 \<Longrightarrow>
           (\<eta>1(\<zeta> \<mapsto> wrap v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> wrap v2), \<Sigma>2') \<and>
           wf_state (\<eta>1(\<zeta> \<mapsto> wrap v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> wrap v2)) \<Sigma>2' \<and>
           \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
  shows "expr_obs_congruent f wrap \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2"
  using assms unfolding expr_obs_congruent_def by blast

lemma A3_dist_indep_step:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 z = Some (VScalar (SRV X1))" and h2: "\<eta>2 z = Some (VScalar (SRV X2))"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
    and s1_def: "s1 = fresh_inst \<Sigma>1" and sig1': "\<Sigma>1' = \<Sigma>1(s1 \<mapsto> out_law \<Sigma>1 (SRV X1))"
    and s2_def: "s2 = fresh_inst \<Sigma>2" and sig2': "\<Sigma>2' = \<Sigma>2(s2 \<mapsto> out_law \<Sigma>2 (SRV X2))"
  shows "(\<eta>1(\<zeta> \<mapsto> VScalar (SRV (proj_inst s1))), \<Sigma>1') \<approx>
         (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (proj_inst s2))), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VScalar (SRV (proj_inst s1)))) \<Sigma>1' \<and>
         wf_state (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (proj_inst s2)))) \<Sigma>2' \<and>
         \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
proof -
  let ?\<mu> = "out_law \<Sigma>1 (SRV X1)"
  from out_law_eq_of_obs_equiv[OF wf1 wf2 eq h1 h2]
  have law_eq: "out_law \<Sigma>2 (SRV X2) = ?\<mu>" by simp
  have wft1: "wf_table \<Sigma>1" using wf1 unfolding wf_state_def by simp
  have wf_X1: "wf_scalar (SRV X1)" using wf1 h1 unfolding wf_state_def by fastforce
  from wf2 have wft2: "wf_table \<Sigma>2" unfolding wf_state_def by simp
  from is_err_law_out_law[OF wft1 wf_X1] have err: "is_err_law ?\<mu>" .
  from E1_new_inst[OF wft1 err s1_def sig1']
  have wf1': "wf_table \<Sigma>1'" and ext1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and rv1: "is_rv (proj_inst s1)" by simp_all
  from E1_new_inst[OF wft2 err s2_def] sig2' law_eq
  have wf2': "wf_table \<Sigma>2'" and ext2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" and rv2: "is_rv (proj_inst s2)" by simp_all
  from wft1 wft2 fresh_inst_notin_dom s1_def s2_def
  have f1: "s1 \<notin> dom \<Sigma>1" and f2: "s2 \<notin> dom \<Sigma>2" unfolding wf_table_def by simp_all
  have ro1: "reads_only_rv {s1} (proj_inst s1)"
    by (auto simp: reads_only_rv_def proj_inst_def dest: fun_cong[where x=s1])
  have ro2: "reads_only_rv {s2} (proj_inst s2)"
    by (auto simp: reads_only_rv_def proj_inst_def dest: fun_cong[where x=s2])
  from sig1' f1 have sub1: "reads_only_val (dom \<Sigma>1' - dom \<Sigma>1) (VScalar (SRV (proj_inst s1)))"
    using ro1 by (auto intro: F1_enlarge_rv)
  from sig2' f2 have sub2: "reads_only_val (dom \<Sigma>2' - dom \<Sigma>2) (VScalar (SRV (proj_inst s2)))"
    using ro2 by (auto intro: F1_enlarge_rv)
  from val_rv_law_proj_inst[OF wft1 f1 err] val_rv_law_proj_inst[OF wft2 f2 err] sig1' sig2' law_eq
  have vrl: "val_rv_law \<Sigma>1' (VScalar (SRV (proj_inst s1))) = val_rv_law \<Sigma>2' (VScalar (SRV (proj_inst s2)))"
    by simp
  have shv: "shape_val (VScalar (SRV (proj_inst s1))) = shape_val (VScalar (SRV (proj_inst s2)))" by simp
  from obs_equiv_new_instances[OF wf1 wf2 eq nmem wf1' wf2' ext1 ext2 shv _ _ sub1 sub2 vrl]
    rv1 rv2 ext1 ext2 show ?thesis by simp
qed

lemma A3_expr_abstraction_congruent:
  "\<forall>\<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2. wf_state \<eta>1 \<Sigma>1 \<longrightarrow> wf_state \<eta>2 \<Sigma>2 \<longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<longrightarrow>
     expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2"
proof (induction e)
  case (EReal n)
  show ?case
  proof (intro allI impI, rule expr_obs_congruent_I)
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    show "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 (EReal n) = Some (v1, \<Sigma>1')) \<longleftrightarrow>
          (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 (EReal n) = Some (v2, \<Sigma>2'))" by simp
  next
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>
    assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
      and d1: "denote_e \<eta>1 \<Sigma>1 (EReal n) = Some (v1, \<Sigma>1')"
      and d2: "denote_e \<eta>2 \<Sigma>2 (EReal n) = Some (v2, \<Sigma>2')"
      and nmem: "\<zeta> \<notin> dom \<eta>1"
    from d1 d2 have v: "v1 = VScalar (SReal (Some n))" "v2 = VScalar (SReal (Some n))"
      and s: "\<Sigma>1' = \<Sigma>1" "\<Sigma>2' = \<Sigma>2" by simp_all
    from obs_equiv_computing[OF wf1 wf2 eq nmem, of v1 v2 "\<lambda>_ _. None"] v s
    show "(\<eta>1(\<zeta> \<mapsto> id v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> id v2), \<Sigma>2') \<and>
          wf_state (\<eta>1(\<zeta> \<mapsto> id v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> id v2)) \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
  qed
next
  case (EVar x)
  show ?case
  proof (intro allI impI, rule expr_obs_congruent_I)
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    from eq have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
    from shape_env_eq_dom[OF sh_eq] show "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 (EVar x) = Some (v1, \<Sigma>1')) \<longleftrightarrow>
          (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 (EVar x) = Some (v2, \<Sigma>2'))" by (auto simp: dom_def)
  next
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>
    assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
      and d1: "denote_e \<eta>1 \<Sigma>1 (EVar x) = Some (v1, \<Sigma>1')"
      and d2: "denote_e \<eta>2 \<Sigma>2 (EVar x) = Some (v2, \<Sigma>2')"
      and nmem: "\<zeta> \<notin> dom \<eta>1"
    from eq have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
    from d1 d2 have h1: "\<eta>1 x = Some v1" and h2: "\<eta>2 x = Some v2"
      and s: "\<Sigma>1' = \<Sigma>1" "\<Sigma>2' = \<Sigma>2" by auto
    from fun_cong[OF sh_eq, of x] h1 h2 have shv: "shape_val v1 = shape_val v2"
      by (simp add: shape_env_def)
    from wf1 h1 have "wf_val v1" unfolding wf_state_def by blast
    then have nev: "v1 \<noteq> VVec []" by (cases v1) auto
    let ?h = "\<lambda>j y. y (x, j)"
    have h_ok: "\<forall>j \<in> val_rv_pos v1. ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos v1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos v2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
    proof (intro ballI conjI allI)
      fix j assume j: "j \<in> val_rv_pos v1"
      from shape_val_eq_val_rv_pos[OF shv] j have j2: "j \<in> val_rv_pos v2" by simp
      from h1 j have q1: "(x, j) \<in> rv_pos \<eta>1" unfolding rv_pos_def by auto
      from h2 j2 have q2: "(x, j) \<in> rv_pos \<eta>2" unfolding rv_pos_def by auto
      show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
        by (rule measurable_component_singleton[OF q1])
      fix \<omega>
      show "at_val (val_at_pos v1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)"
        using q1 h1 by (simp add: env_rv_tuple_def)
      show "at_val (val_at_pos v2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>)"
        using q2 h2 by (simp add: env_rv_tuple_def)
    qed
    from obs_equiv_computing[OF wf1 wf2 eq nmem shv nev h_ok] s
    show "(\<eta>1(\<zeta> \<mapsto> id v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> id v2), \<Sigma>2') \<and>
          wf_state (\<eta>1(\<zeta> \<mapsto> id v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> id v2)) \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
  qed
next
  case (EDist \<nu>)
  show ?case
  proof (intro allI impI, rule expr_obs_congruent_I)
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    show "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 (EDist \<nu>) = Some (v1, \<Sigma>1')) \<longleftrightarrow>
          (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 (EDist \<nu>) = Some (v2, \<Sigma>2'))" by (simp add: Let_def)
  next
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>
    assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
      and d1: "denote_e \<eta>1 \<Sigma>1 (EDist \<nu>) = Some (v1, \<Sigma>1')"
      and d2: "denote_e \<eta>2 \<Sigma>2 (EDist \<nu>) = Some (v2, \<Sigma>2')"
      and nmem: "\<zeta> \<notin> dom \<eta>1"
    from d1 d2 obtain s1 s2 where law: "is_real_law \<nu>"
      and s1: "s1 = fresh_inst \<Sigma>1" "v1 = VScalar (SRV (proj_inst s1))" "\<Sigma>1' = \<Sigma>1(s1 \<mapsto> embed_real_law \<nu>)"
      and s2: "s2 = fresh_inst \<Sigma>2" "v2 = VScalar (SRV (proj_inst s2))" "\<Sigma>2' = \<Sigma>2(s2 \<mapsto> embed_real_law \<nu>)"
      by (auto simp: Let_def split: if_splits)
    from wf1 have wfT1: "wf_table \<Sigma>1" and fin1: "finite (dom \<Sigma>1)" unfolding wf_state_def wf_table_def by simp_all
    from wf2 have wfT2: "wf_table \<Sigma>2" and fin2: "finite (dom \<Sigma>2)" unfolding wf_state_def wf_table_def by simp_all
    note elaw = is_err_law_embed_real_law[OF law]
    from fresh_inst_notin_dom[OF fin1] s1(1) have n1: "s1 \<notin> dom \<Sigma>1" by simp
    from fresh_inst_notin_dom[OF fin2] s2(1) have n2: "s2 \<notin> dom \<Sigma>2" by simp
    from E1_new_inst[OF wfT1 elaw s1(1,3)]
    have wfT1': "wf_table \<Sigma>1'" and ext1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and wf_v1: "wf_val v1" using s1(2) by auto
    from E1_new_inst[OF wfT2 elaw s2(1,3)]
    have wfT2': "wf_table \<Sigma>2'" and ext2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" and wf_v2: "wf_val v2" using s2(2) by auto
    from s1(3) n1 have d1_sub: "{s1} \<subseteq> dom \<Sigma>1' - dom \<Sigma>1" by auto
    from s2(3) n2 have d2_sub: "{s2} \<subseteq> dom \<Sigma>2' - dom \<Sigma>2" by auto
    from F1_enlarge_rv[OF _ d1_sub] F4_proj_rv[of s1] s1(2)
    have ro1: "reads_only_val (dom \<Sigma>1' - dom \<Sigma>1) v1" by simp
    from F1_enlarge_rv[OF _ d2_sub] F4_proj_rv[of s2] s2(2)
    have ro2: "reads_only_val (dom \<Sigma>2' - dom \<Sigma>2) v2" by simp
    from val_rv_law_proj_inst[OF wfT1 n1 elaw] val_rv_law_proj_inst[OF wfT2 n2 elaw] s1(2,3) s2(2,3)
    have vlaw_eq: "val_rv_law \<Sigma>1' v1 = val_rv_law \<Sigma>2' v2" by simp
    from s1(2) s2(2) have shv: "shape_val v1 = shape_val v2" by simp
    from obs_equiv_new_instances[OF wf1 wf2 eq nmem wfT1' wfT2' ext1 ext2 shv wf_v1 wf_v2 ro1 ro2 vlaw_eq]
         ext1 ext2
    show "(\<eta>1(\<zeta> \<mapsto> id v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> id v2), \<Sigma>2') \<and>
          wf_state (\<eta>1(\<zeta> \<mapsto> id v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> id v2)) \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
  qed
next
  case (EOp bop e1 e2)
  show ?case
  proof (intro allI impI, rule expr_obs_congruent_I)
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
    from ex_fresh_vname[of "dom \<eta>1 \<union> expr_names e2"] fin1 obtain \<zeta>1 where
      z1_n: "\<zeta>1 \<notin> dom \<eta>1" and z1_e2: "\<zeta>1 \<notin> expr_names e2" by auto
    from EOp.IH(1)[rule_format, OF wf1 wf2 eq]
    have ih1: "expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e1) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2" .
    show "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 (EOp bop e1 e2) = Some (v1, \<Sigma>1')) \<longleftrightarrow>
          (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 (EOp bop e1 e2) = Some (v2, \<Sigma>2'))"
    proof (cases "denote_e \<eta>1 \<Sigma>1 e1")
      case None
      with ih1 have "denote_e \<eta>2 \<Sigma>2 e1 = None"
        unfolding expr_obs_congruent_def by (cases "denote_e \<eta>2 \<Sigma>2 e1") auto
      with None show ?thesis by simp
    next
      case (Some p1)
      then obtain v11 \<Sigma>1a where d11: "denote_e \<eta>1 \<Sigma>1 e1 = Some (v11, \<Sigma>1a)" by (cases p1) auto
      with ih1 obtain v12 \<Sigma>2a where d12: "denote_e \<eta>2 \<Sigma>2 e1 = Some (v12, \<Sigma>2a)"
        unfolding expr_obs_congruent_def by blast
      from ih1 d11 d12 z1_n have eq1: "(\<eta>1(\<zeta>1 \<mapsto> v11), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> v12), \<Sigma>2a)"
        and wfa1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> v11)) \<Sigma>1a" and wfa2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> v12)) \<Sigma>2a"
        unfolding expr_obs_congruent_def by auto
      have ag1: "denote_e (\<eta>1(\<zeta>1 \<mapsto> v11)) \<Sigma>1a e2 = denote_e \<eta>1 \<Sigma>1a e2"
        using z1_e2 by (intro denote_e_names_agree) auto
      have ag2: "denote_e (\<eta>2(\<zeta>1 \<mapsto> v12)) \<Sigma>2a e2 = denote_e \<eta>2 \<Sigma>2a e2"
        using z1_e2 by (intro denote_e_names_agree) auto
      from EOp.IH(2)[rule_format, OF wfa1 wfa2 eq1]
      have ih2: "expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e2) id (\<eta>1(\<zeta>1 \<mapsto> v11)) \<Sigma>1a (\<eta>2(\<zeta>1 \<mapsto> v12)) \<Sigma>2a" .
      show ?thesis
      proof (cases "denote_e \<eta>1 \<Sigma>1a e2")
        case None
        with ih2 ag1 ag2 have "denote_e \<eta>2 \<Sigma>2a e2 = None"
          unfolding expr_obs_congruent_def by (cases "denote_e \<eta>2 \<Sigma>2a e2") auto
        with d11 d12 None show ?thesis by simp
      next
        case (Some p2)
        then obtain v21 \<Sigma>1' where d21: "denote_e \<eta>1 \<Sigma>1a e2 = Some (v21, \<Sigma>1')" by (cases p2) auto
        from ih2 ag1 ag2 d21 obtain v22 \<Sigma>2' where d22: "denote_e \<eta>2 \<Sigma>2a e2 = Some (v22, \<Sigma>2')"
          unfolding expr_obs_congruent_def by auto
        from ex_fresh_vname[of "{\<zeta>1} \<union> dom \<eta>1"] fin1 obtain \<zeta>2 where
          z2_n: "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> v11))" by auto
        from ih2 ag1 ag2 d21 d22 z2_n
        have eq2: "(\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22), \<Sigma>2')"
          and wfb1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21)) \<Sigma>1'"
          and wfb2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22)) \<Sigma>2'" unfolding expr_obs_congruent_def by auto
        from ex_fresh_vname[of "{\<zeta>1, \<zeta>2} \<union> dom \<eta>1"] fin1 obtain \<zeta>3 where
          z3_n: "\<zeta>3 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21))" by auto
        have h11: "(\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21)) \<zeta>1 = Some v11"
          and h12: "(\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22)) \<zeta>1 = Some v12" using z2_n by auto
        have h21: "(\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21)) \<zeta>2 = Some v21"
          and h22: "(\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22)) \<zeta>2 = Some v22" by simp_all
        from A3_op_val_computing(1)[OF wfb1 wfb2 eq2 h11 h12 h21 h22 z3_n, of bop]
             d11 d12 d21 d22 show ?thesis by auto
      qed
    qed
  next
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>
    assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
      and d1: "denote_e \<eta>1 \<Sigma>1 (EOp bop e1 e2) = Some (v1, \<Sigma>1')"
      and d2: "denote_e \<eta>2 \<Sigma>2 (EOp bop e1 e2) = Some (v2, \<Sigma>2')"
      and nmem: "\<zeta> \<notin> dom \<eta>1"
    from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
    from eq have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
    from d1 obtain v11 \<Sigma>1a v21 where
      d11: "denote_e \<eta>1 \<Sigma>1 e1 = Some (v11, \<Sigma>1a)" and
      d21: "denote_e \<eta>1 \<Sigma>1a e2 = Some (v21, \<Sigma>1')" and
      op1: "op_val v11 bop v21 = Some v1"
      by (cases "denote_e \<eta>1 \<Sigma>1 e1"; cases "denote_e \<eta>1 (snd (the (denote_e \<eta>1 \<Sigma>1 e1))) e2")
         (auto split: option.split_asm)
    from d2 obtain v12 \<Sigma>2a v22 where
      d12: "denote_e \<eta>2 \<Sigma>2 e1 = Some (v12, \<Sigma>2a)" and
      d22: "denote_e \<eta>2 \<Sigma>2a e2 = Some (v22, \<Sigma>2')" and
      op2: "op_val v12 bop v22 = Some v2"
      by (cases "denote_e \<eta>2 \<Sigma>2 e1"; cases "denote_e \<eta>2 (snd (the (denote_e \<eta>2 \<Sigma>2 e1))) e2")
         (auto split: option.split_asm)
    from ex_fresh_vname[of "{\<zeta>} \<union> expr_names e2 \<union> dom \<eta>1"] fin1 obtain \<zeta>1 where
      z1_n: "\<zeta>1 \<notin> dom \<eta>1" and z1_ne: "\<zeta>1 \<noteq> \<zeta>" and z1_e2: "\<zeta>1 \<notin> expr_names e2" by auto
    from EOp.IH(1)[rule_format, OF wf1 wf2 eq] d11 d12 z1_n
    have eq1: "(\<eta>1(\<zeta>1 \<mapsto> v11), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> v12), \<Sigma>2a)"
      and wf1_e1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> v11)) \<Sigma>1a" and wf2_e1: "wf_state (\<eta>2(\<zeta>1 \<mapsto> v12)) \<Sigma>2a"
      and ext1a: "\<Sigma>1 \<sqsubseteq> \<Sigma>1a" and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" unfolding expr_obs_congruent_def by auto
    have ag1: "denote_e (\<eta>1(\<zeta>1 \<mapsto> v11)) \<Sigma>1a e2 = denote_e \<eta>1 \<Sigma>1a e2"
      using z1_e2 by (intro denote_e_names_agree) auto
    have ag2: "denote_e (\<eta>2(\<zeta>1 \<mapsto> v12)) \<Sigma>2a e2 = denote_e \<eta>2 \<Sigma>2a e2"
      using z1_e2 by (intro denote_e_names_agree) auto
    from ex_fresh_vname[of "{\<zeta>, \<zeta>1} \<union> dom \<eta>1"] fin1 obtain \<zeta>2 where
      z2_n: "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> v11))" and z2_ne: "\<zeta>2 \<noteq> \<zeta>" and z2_1: "\<zeta>2 \<noteq> \<zeta>1" by auto
    from EOp.IH(2)[rule_format, OF wf1_e1 wf2_e1 eq1] ag1 ag2 d21 d22 z2_n
    have eq2: "(\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22), \<Sigma>2')"
      and wf1_e2: "wf_state (\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21)) \<Sigma>1'"
      and wf2_e2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22)) \<Sigma>2'"
      and ext1b: "\<Sigma>1a \<sqsubseteq> \<Sigma>1'" and ext2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2'" unfolding expr_obs_congruent_def by auto
    from nmem z1_ne z2_ne have z_n: "\<zeta> \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21))" by simp
    have h11: "(\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21)) \<zeta>1 = Some v11"
      and h12: "(\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22)) \<zeta>1 = Some v12" using z2_1 by auto
    have h21: "(\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21)) \<zeta>2 = Some v21"
      and h22: "(\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22)) \<zeta>2 = Some v22" by simp_all
    from A3_op_val_computing(2)[OF wf1_e2 wf2_e2 eq2 h11 h12 h21 h22 z_n op1 op2]
    have eq3: "(\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21, \<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22, \<zeta> \<mapsto> v2), \<Sigma>2')"
      and wf1_op: "wf_state (\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21, \<zeta> \<mapsto> v1)) \<Sigma>1'"
      and wf2_op: "wf_state (\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22, \<zeta> \<mapsto> v2)) \<Sigma>2'" by blast+
    from shape_env_eq_dom[OF sh_eq] z1_n z2_n
    have z1_n2: "\<zeta>1 \<notin> dom \<eta>2" and z2_n2: "\<zeta>2 \<notin> dom \<eta>2" by auto
    have z2_n1': "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> v11))" and z2_n2': "\<zeta>2 \<notin> dom (\<eta>2(\<zeta>1 \<mapsto> v12))"
      using z2_n z2_n2 z2_1 by simp_all
    from obs_equiv_forget_fresh_upd[OF wf1_op wf2_op eq3 z2_n1' z2_n2' z2_ne]
    have eq4: "(\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta> \<mapsto> v2), \<Sigma>2')"
      and wf1_drop2: "wf_state (\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta> \<mapsto> v1)) \<Sigma>1'"
      and wf2_drop2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta> \<mapsto> v2)) \<Sigma>2'" by blast+
    from obs_equiv_forget_fresh_upd[OF wf1_drop2 wf2_drop2 eq4 z1_n z1_n2 z1_ne]
         table_ext_trans[OF ext1a ext1b] table_ext_trans[OF ext2a ext2b]
    show "(\<eta>1(\<zeta> \<mapsto> id v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> id v2), \<Sigma>2') \<and>
          wf_state (\<eta>1(\<zeta> \<mapsto> id v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> id v2)) \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
  qed
next
  case (EVec es)
  have list_ok:
    "es \<noteq> [] \<Longrightarrow> (\<forall>e \<in> set es. \<forall>\<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2. wf_state \<eta>1 \<Sigma>1 \<longrightarrow> wf_state \<eta>2 \<Sigma>2 \<longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<longrightarrow>
       expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2) \<Longrightarrow>
     (\<forall>\<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2. wf_state \<eta>1 \<Sigma>1 \<longrightarrow> wf_state \<eta>2 \<Sigma>2 \<longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<longrightarrow>
       expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e_list \<eta> \<Sigma> es) VVec \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2)"
  proof (induction es)
    case Nil thus ?case by simp
  next
    case (Cons e es')
    show ?case
    proof (cases "es' = []")
      case True
      show ?thesis
      proof (intro allI impI, rule expr_obs_congruent_I)
        fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
        from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
        from Cons.prems(2) wf1 wf2 eq have ih_e: "expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2"
          by (auto simp: id_def)
        from ex_fresh_vname[of "dom \<eta>1"] fin1 obtain \<zeta>0 where z0: "\<zeta>0 \<notin> dom \<eta>1" by blast
        show "(\<exists>as1 \<Sigma>1'. denote_e_list \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')) \<longleftrightarrow>
              (\<exists>as2 \<Sigma>2'. denote_e_list \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2'))"
        proof (cases "denote_e \<eta>1 \<Sigma>1 e")
          case None
          with ih_e have "denote_e \<eta>2 \<Sigma>2 e = None"
            unfolding expr_obs_congruent_def by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
          with None True show ?thesis by simp
        next
          case (Some p1)
          then obtain v1 \<Sigma>1' where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1')" by (cases p1) auto
          with ih_e obtain v2 \<Sigma>2' where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2')"
            unfolding expr_obs_congruent_def by blast
          from ih_e d1 d2 z0 have "(\<eta>1(\<zeta>0 \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta>0 \<mapsto> v2), \<Sigma>2')"
            unfolding expr_obs_congruent_def by auto
          then have "shape_env (\<eta>1(\<zeta>0 \<mapsto> v1)) \<zeta>0 = shape_env (\<eta>2(\<zeta>0 \<mapsto> v2)) \<zeta>0"
            by (simp add: obs_equiv_def obs_def)
          then have "shape_val v1 = shape_val v2" by (simp add: shape_env_def)
          then have "(\<exists>a1. v1 = VScalar a1) \<longleftrightarrow> (\<exists>a2. v2 = VScalar a2)" by (cases v1; cases v2) simp_all
          with d1 d2 True show ?thesis by (cases v1; cases v2) simp_all
        qed
      next
        fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 as1 \<Sigma>1' as2 \<Sigma>2' \<zeta>
        assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
          and dl1: "denote_e_list \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')"
          and dl2: "denote_e_list \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2')"
          and nmem: "\<zeta> \<notin> dom \<eta>1"
        from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
        from eq have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
        from Cons.prems(2) wf1 wf2 eq have ih_e: "expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2"
          by (auto simp: id_def)
        from dl1 dl2 True obtain a1 a2 where
          d1: "denote_e \<eta>1 \<Sigma>1 e = Some (VScalar a1, \<Sigma>1')" and as1: "as1 = [a1]" and
          d2: "denote_e \<eta>2 \<Sigma>2 e = Some (VScalar a2, \<Sigma>2')" and as2: "as2 = [a2]"
          by (cases "denote_e \<eta>1 \<Sigma>1 e"; cases "denote_e \<eta>2 \<Sigma>2 e")
             (auto split: option.split_asm prod.split_asm val.split_asm)
        from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom \<eta>1" and z1ne: "\<zeta>1 \<noteq> \<zeta>" by auto
        from shape_env_eq_dom[OF sh_eq] z1n have z1n2: "\<zeta>1 \<notin> dom \<eta>2" by auto
        from ih_e d1 d2 z1n have eq1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar a2), \<Sigma>2')"
          and wfa1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1'"
          and wfa2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2)) \<Sigma>2'"
          and ext1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ext2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" unfolding expr_obs_congruent_def by auto
        from nmem z1ne have z_n1: "\<zeta> \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar a1))" by simp
        have h1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1)) \<zeta>1 = Some (VScalar a1)"
          and h2: "(\<eta>2(\<zeta>1 \<mapsto> VScalar a2)) \<zeta>1 = Some (VScalar a2)" by simp_all
        from obs_equiv_singleton_vec[OF wfa1 wfa2 eq1 h1 h2 z_n1]
        have eq2: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta> \<mapsto> VVec [a1]), \<Sigma>1') \<approx>
                   (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta> \<mapsto> VVec [a2]), \<Sigma>2')"
          and wfb1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta> \<mapsto> VVec [a1])) \<Sigma>1'"
          and wfb2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta> \<mapsto> VVec [a2])) \<Sigma>2'" by blast+
        from obs_equiv_forget_fresh_upd[OF wfb1 wfb2 eq2 z1n z1n2 z1ne] as1 as2 ext1 ext2
        show "(\<eta>1(\<zeta> \<mapsto> VVec as1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec as2), \<Sigma>2') \<and>
              wf_state (\<eta>1(\<zeta> \<mapsto> VVec as1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> VVec as2)) \<Sigma>2' \<and>
              \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
      qed
    next
      case False
      from Cons.IH[OF False] Cons.prems(2) have ih_es:
        "\<forall>\<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2. wf_state \<eta>1 \<Sigma>1 \<longrightarrow> wf_state \<eta>2 \<Sigma>2 \<longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<longrightarrow>
           expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e_list \<eta> \<Sigma> es') VVec \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2" by simp
      show ?thesis
      proof (intro allI impI, rule expr_obs_congruent_I)
        fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
        from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
        from Cons.prems(2) wf1 wf2 eq have ih_e: "expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2"
          by (auto simp: id_def)
        have fin_nes: "finite (\<Union>x\<in>set es'. expr_names x)" by simp
        from ex_fresh_vname[of "dom \<eta>1 \<union> (\<Union>x\<in>set es'. expr_names x)"] fin1 fin_nes
        obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom \<eta>1" and z1es: "\<forall>x\<in>set es'. \<zeta>1 \<notin> expr_names x" by auto
        show "(\<exists>as1 \<Sigma>1'. denote_e_list \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')) \<longleftrightarrow>
              (\<exists>as2 \<Sigma>2'. denote_e_list \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2'))"
        proof (cases "denote_e \<eta>1 \<Sigma>1 e")
          case None
          with ih_e have "denote_e \<eta>2 \<Sigma>2 e = None"
            unfolding expr_obs_congruent_def by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
          with None show ?thesis by simp
        next
          case (Some p1)
          then obtain v1 \<Sigma>1a where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1a)" by (cases p1) auto
          with ih_e obtain v2 \<Sigma>2a where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2a)"
            unfolding expr_obs_congruent_def by blast
          from ih_e d1 d2 z1n have eq1: "(\<eta>1(\<zeta>1 \<mapsto> v1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> v2), \<Sigma>2a)"
            and wfa1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> v1)) \<Sigma>1a" and wfa2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> v2)) \<Sigma>2a"
            unfolding expr_obs_congruent_def by auto
          from eq1 have "shape_env (\<eta>1(\<zeta>1 \<mapsto> v1)) \<zeta>1 = shape_env (\<eta>2(\<zeta>1 \<mapsto> v2)) \<zeta>1"
            by (simp add: obs_equiv_def obs_def)
          then have shv: "shape_val v1 = shape_val v2" by (simp add: shape_env_def)
          have ag1: "denote_e_list (\<eta>1(\<zeta>1 \<mapsto> v1)) \<Sigma>1a es' = denote_e_list \<eta>1 \<Sigma>1a es'"
            using z1es by (intro denote_e_list_names_agree) auto
          have ag2: "denote_e_list (\<eta>2(\<zeta>1 \<mapsto> v2)) \<Sigma>2a es' = denote_e_list \<eta>2 \<Sigma>2a es'"
            using z1es by (intro denote_e_list_names_agree) auto
          from ih_es[rule_format, OF wfa1 wfa2 eq1] ag1 ag2
          have "(\<exists>as1 \<Sigma>1'. denote_e_list \<eta>1 \<Sigma>1a es' = Some (as1, \<Sigma>1')) \<longleftrightarrow>
                (\<exists>as2 \<Sigma>2'. denote_e_list \<eta>2 \<Sigma>2a es' = Some (as2, \<Sigma>2'))"
            unfolding expr_obs_congruent_def by simp
          with d1 d2 shv show ?thesis by (cases v1; cases v2) (auto split: option.split prod.split)
        qed
      next
        fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 as1 \<Sigma>1' as2 \<Sigma>2' \<zeta>
        assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
          and dl1: "denote_e_list \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')"
          and dl2: "denote_e_list \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2')"
          and nmem: "\<zeta> \<notin> dom \<eta>1"
        from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
        from eq have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
        from Cons.prems(2) wf1 wf2 eq have ih_e: "expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2"
          by (auto simp: id_def)
        have fin_nes: "finite (\<Union>x\<in>set es'. expr_names x)" by simp
        from dl1 obtain a1 \<Sigma>1a as1' where
          d1: "denote_e \<eta>1 \<Sigma>1 e = Some (VScalar a1, \<Sigma>1a)" and
          ds1: "denote_e_list \<eta>1 \<Sigma>1a es' = Some (as1', \<Sigma>1')" and as1: "as1 = a1 # as1'"
          by (cases "denote_e \<eta>1 \<Sigma>1 e"; cases "denote_e_list \<eta>1 (snd (the (denote_e \<eta>1 \<Sigma>1 e))) es'")
             (auto split: option.split_asm prod.split_asm val.split_asm)
        from dl2 obtain a2 \<Sigma>2a as2' where
          d2: "denote_e \<eta>2 \<Sigma>2 e = Some (VScalar a2, \<Sigma>2a)" and
          ds2: "denote_e_list \<eta>2 \<Sigma>2a es' = Some (as2', \<Sigma>2')" and as2: "as2 = a2 # as2'"
          by (cases "denote_e \<eta>2 \<Sigma>2 e"; cases "denote_e_list \<eta>2 (snd (the (denote_e \<eta>2 \<Sigma>2 e))) es'")
             (auto split: option.split_asm prod.split_asm val.split_asm)
        from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1 \<union> (\<Union>x\<in>set es'. expr_names x)"] fin1 fin_nes
        obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom \<eta>1" and z1ne: "\<zeta>1 \<noteq> \<zeta>"
          and z1es: "\<forall>x\<in>set es'. \<zeta>1 \<notin> expr_names x" by auto
        from ih_e d1 d2 z1n
        have eq1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar a2), \<Sigma>2a)"
          and wfa1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1a"
          and wfa2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2)) \<Sigma>2a"
          and ext1a: "\<Sigma>1 \<sqsubseteq> \<Sigma>1a" and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" unfolding expr_obs_congruent_def by auto
        have ag1: "denote_e_list (\<eta>1(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1a es' = denote_e_list \<eta>1 \<Sigma>1a es'"
          using z1es by (intro denote_e_list_names_agree) auto
        have ag2: "denote_e_list (\<eta>2(\<zeta>1 \<mapsto> VScalar a2)) \<Sigma>2a es' = denote_e_list \<eta>2 \<Sigma>2a es'"
          using z1es by (intro denote_e_list_names_agree) auto
        from ex_fresh_vname[of "{\<zeta>, \<zeta>1} \<union> dom \<eta>1"] fin1 obtain \<zeta>2 where
          z2n: "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar a1))" and z2ne: "\<zeta>2 \<noteq> \<zeta>" and z21: "\<zeta>2 \<noteq> \<zeta>1" by auto
        from ih_es[rule_format, OF wfa1 wfa2 eq1] ag1 ag2 ds1 ds2 z2n
        have eq2: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as1'), \<Sigma>1') \<approx>
                   (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VVec as2'), \<Sigma>2')"
          and wfb1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as1')) \<Sigma>1'"
          and wfb2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VVec as2')) \<Sigma>2'"
          and ext1b: "\<Sigma>1a \<sqsubseteq> \<Sigma>1'" and ext2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2'" unfolding expr_obs_congruent_def by auto
        from nmem z1ne z2ne have z_n2: "\<zeta> \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as1'))" by simp
        have ha1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as1')) \<zeta>1 = Some (VScalar a1)"
          and ha2: "(\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VVec as2')) \<zeta>1 = Some (VScalar a2)" using z21 by auto
        have hv1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as1')) \<zeta>2 = Some (VVec as1')"
          and hv2: "(\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VVec as2')) \<zeta>2 = Some (VVec as2')" by simp_all
        from obs_equiv_cons_vec[OF wfb1 wfb2 eq2 ha1 ha2 hv1 hv2 z_n2]
        have eq3: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as1', \<zeta> \<mapsto> VVec (a1 # as1')), \<Sigma>1') \<approx>
                   (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VVec as2', \<zeta> \<mapsto> VVec (a2 # as2')), \<Sigma>2')"
          and wfc1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as1', \<zeta> \<mapsto> VVec (a1 # as1'))) \<Sigma>1'"
          and wfc2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VVec as2', \<zeta> \<mapsto> VVec (a2 # as2'))) \<Sigma>2'" by blast+
        from shape_env_eq_dom[OF sh_eq] z1n z2n
        have z1n2: "\<zeta>1 \<notin> dom \<eta>2" and z2n2: "\<zeta>2 \<notin> dom \<eta>2" by auto
        have z2n1': "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar a1))"
          and z2n2': "\<zeta>2 \<notin> dom (\<eta>2(\<zeta>1 \<mapsto> VScalar a2))"
          using z2n z2n2 z21 by simp_all
        from obs_equiv_forget_fresh_upd[OF wfc1 wfc2 eq3 z2n1' z2n2' z2ne]
        have eq4: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta> \<mapsto> VVec (a1 # as1')), \<Sigma>1') \<approx>
                   (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta> \<mapsto> VVec (a2 # as2')), \<Sigma>2')"
          and wfd1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta> \<mapsto> VVec (a1 # as1'))) \<Sigma>1'"
          and wfd2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta> \<mapsto> VVec (a2 # as2'))) \<Sigma>2'" by blast+
        from obs_equiv_forget_fresh_upd[OF wfd1 wfd2 eq4 z1n z1n2 z1ne]
             as1 as2 table_ext_trans[OF ext1a ext1b] table_ext_trans[OF ext2a ext2b]
        show "(\<eta>1(\<zeta> \<mapsto> VVec as1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec as2), \<Sigma>2') \<and>
              wf_state (\<eta>1(\<zeta> \<mapsto> VVec as1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> VVec as2)) \<Sigma>2' \<and>
              \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
      qed
    qed
  qed
  have ih_all: "\<forall>e \<in> set es. \<forall>\<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2. wf_state \<eta>1 \<Sigma>1 \<longrightarrow> wf_state \<eta>2 \<Sigma>2 \<longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<longrightarrow>
     expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2"
    using EVec.IH by (auto simp: id_def)
  show ?case
  proof (intro allI impI, rule expr_obs_congruent_I)
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    show "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 (EVec es) = Some (v1, \<Sigma>1')) \<longleftrightarrow>
          (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 (EVec es) = Some (v2, \<Sigma>2'))"
    proof (cases "es = []")
      case True thus ?thesis by simp
    next
      case False
      from list_ok[OF False ih_all, rule_format, OF wf1 wf2 eq] False show ?thesis
        by (cases "denote_e_list \<eta>1 \<Sigma>1 es"; cases "denote_e_list \<eta>2 \<Sigma>2 es")
           (auto simp: expr_obs_congruent_def)
    qed
  next
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>
    assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
      and d1: "denote_e \<eta>1 \<Sigma>1 (EVec es) = Some (v1, \<Sigma>1')"
      and d2: "denote_e \<eta>2 \<Sigma>2 (EVec es) = Some (v2, \<Sigma>2')"
      and nmem: "\<zeta> \<notin> dom \<eta>1"
    from d1 d2 obtain as1 as2 where ne: "es \<noteq> []"
      and dl1: "denote_e_list \<eta>1 \<Sigma>1 es = Some (as1, \<Sigma>1')" and v1: "v1 = VVec as1"
      and dl2: "denote_e_list \<eta>2 \<Sigma>2 es = Some (as2, \<Sigma>2')" and v2: "v2 = VVec as2"
      by (auto split: if_splits option.split_asm prod.split_asm)
    from list_ok[OF ne ih_all, rule_format, OF wf1 wf2 eq] dl1 dl2 nmem v1 v2
    show "(\<eta>1(\<zeta> \<mapsto> id v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> id v2), \<Sigma>2') \<and>
          wf_state (\<eta>1(\<zeta> \<mapsto> id v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> id v2)) \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
      unfolding expr_obs_congruent_def by auto
  qed
next
  case (EDistIndep e)
  show ?case
  proof (intro allI impI, rule expr_obs_congruent_I)
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
    from EDistIndep.IH[rule_format, OF wf1 wf2 eq]
    have ih: "expr_obs_congruent (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2" .
    from ex_fresh_vname[of "dom \<eta>1"] fin1 obtain \<zeta>0 where z0: "\<zeta>0 \<notin> dom \<eta>1" by blast
    show "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 (EDistIndep e) = Some (v1, \<Sigma>1')) \<longleftrightarrow>
          (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 (EDistIndep e) = Some (v2, \<Sigma>2'))"
    proof (cases "denote_e \<eta>1 \<Sigma>1 e")
      case None
      with ih have "denote_e \<eta>2 \<Sigma>2 e = None"
        unfolding expr_obs_congruent_def by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
      with None show ?thesis by simp
    next
      case (Some p1)
      then obtain v1 \<Sigma>1a where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1a)" by (cases p1) auto
      with ih obtain v2 \<Sigma>2a where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2a)"
        unfolding expr_obs_congruent_def by blast
      from ih d1 d2 z0 have "(\<eta>1(\<zeta>0 \<mapsto> v1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>0 \<mapsto> v2), \<Sigma>2a)"
        unfolding expr_obs_congruent_def by auto
      then have "shape_env (\<eta>1(\<zeta>0 \<mapsto> v1)) \<zeta>0 = shape_env (\<eta>2(\<zeta>0 \<mapsto> v2)) \<zeta>0"
        by (simp add: obs_equiv_def obs_def)
      then have shv: "shape_val v1 = shape_val v2" by (simp add: shape_env_def)
      have "(\<exists>X1. v1 = VScalar (SRV X1)) \<longleftrightarrow> (\<exists>X2. v2 = VScalar (SRV X2))"
      proof (cases v1; cases v2)
        fix a1 a2 assume "v1 = VScalar a1" "v2 = VScalar a2"
        with shv show ?thesis by (cases a1; cases a2) simp_all
      qed (use shv in simp_all)
      with d1 d2 show ?thesis
        by (auto simp: Let_def split: val.splits scalar_val.splits)
    qed
  next
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>
    assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
      and d1: "denote_e \<eta>1 \<Sigma>1 (EDistIndep e) = Some (v1, \<Sigma>1')"
      and d2: "denote_e \<eta>2 \<Sigma>2 (EDistIndep e) = Some (v2, \<Sigma>2')"
      and nmem: "\<zeta> \<notin> dom \<eta>1"
    from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
    from eq have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
    from d1 obtain X1 \<Sigma>1a s1 where
      de1: "denote_e \<eta>1 \<Sigma>1 e = Some (VScalar (SRV X1), \<Sigma>1a)" and
      s1_eq: "s1 = fresh_inst \<Sigma>1a" and
      v1_eq: "v1 = VScalar (SRV (proj_inst s1))" and
      sig1': "\<Sigma>1' = \<Sigma>1a(s1 \<mapsto> out_law \<Sigma>1a (SRV X1))"
      by (auto simp: Let_def split: option.split_asm prod.split_asm val.split_asm scalar_val.split_asm)
    from d2 obtain X2 \<Sigma>2a s2 where
      de2: "denote_e \<eta>2 \<Sigma>2 e = Some (VScalar (SRV X2), \<Sigma>2a)" and
      s2_eq: "s2 = fresh_inst \<Sigma>2a" and
      v2_eq: "v2 = VScalar (SRV (proj_inst s2))" and
      sig2': "\<Sigma>2' = \<Sigma>2a(s2 \<mapsto> out_law \<Sigma>2a (SRV X2))"
      by (auto simp: Let_def split: option.split_asm prod.split_asm val.split_asm scalar_val.split_asm)
    from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>0 where
      z0n: "\<zeta>0 \<notin> dom \<eta>1" and z0ne: "\<zeta>0 \<noteq> \<zeta>" by auto
    from EDistIndep.IH[rule_format, OF wf1 wf2 eq] de1 de2 z0n
    have eq1: "(\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1)), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>0 \<mapsto> VScalar (SRV X2)), \<Sigma>2a)"
      and wfa1: "wf_state (\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1))) \<Sigma>1a"
      and wfa2: "wf_state (\<eta>2(\<zeta>0 \<mapsto> VScalar (SRV X2))) \<Sigma>2a"
      and ext1a: "\<Sigma>1 \<sqsubseteq> \<Sigma>1a" and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" unfolding expr_obs_congruent_def by auto
    from nmem z0ne have zn1: "\<zeta> \<notin> dom (\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1)))" by simp
    have h1: "(\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1))) \<zeta>0 = Some (VScalar (SRV X1))" by simp
    have h2: "(\<eta>2(\<zeta>0 \<mapsto> VScalar (SRV X2))) \<zeta>0 = Some (VScalar (SRV X2))" by simp
    from A3_dist_indep_step[OF wfa1 wfa2 eq1 h1 h2 zn1 s1_eq sig1' s2_eq sig2']
    have eq2: "(\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1), \<zeta> \<mapsto> VScalar (SRV (proj_inst s1))), \<Sigma>1') \<approx>
               (\<eta>2(\<zeta>0 \<mapsto> VScalar (SRV X2), \<zeta> \<mapsto> VScalar (SRV (proj_inst s2))), \<Sigma>2')"
      and wfb1: "wf_state (\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1), \<zeta> \<mapsto> VScalar (SRV (proj_inst s1)))) \<Sigma>1'"
      and wfb2: "wf_state (\<eta>2(\<zeta>0 \<mapsto> VScalar (SRV X2), \<zeta> \<mapsto> VScalar (SRV (proj_inst s2)))) \<Sigma>2'"
      and ext1b: "\<Sigma>1a \<sqsubseteq> \<Sigma>1'" and ext2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2'" by blast+
    from shape_env_eq_dom[OF sh_eq] z0n have z0n2: "\<zeta>0 \<notin> dom \<eta>2" by simp
    from obs_equiv_forget_fresh_upd[OF wfb1 wfb2 eq2 z0n z0n2 z0ne]
         table_ext_trans[OF ext1a ext1b] table_ext_trans[OF ext2a ext2b] v1_eq v2_eq
    show "(\<eta>1(\<zeta> \<mapsto> id v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> id v2), \<Sigma>2') \<and>
          wf_state (\<eta>1(\<zeta> \<mapsto> id v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> id v2)) \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
  qed
qed

lemma A3_expr_abstraction:
  assumes "wf_state \<eta>1 \<Sigma>1" "wf_state \<eta>2 \<Sigma>2" "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
  shows "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1')) \<longleftrightarrow>
         (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2'))"
    and "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1') \<Longrightarrow> denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2') \<Longrightarrow>
         \<zeta> \<notin> dom \<eta>1 \<Longrightarrow>
         (\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2' \<and>
         \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
  using A3_expr_abstraction_congruent[rule_format, OF assms] unfolding expr_obs_congruent_def by auto

section \<open>A4: Statement and Program Abstraction\<close>

text \<open>
  Observational equivalence is a congruence for statement execution and
  determines the final program distribution identically.
\<close>

lemma A4_stmt_abstraction:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
  shows "(\<exists>\<eta>1' \<Sigma>1'. denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')) \<longleftrightarrow>
         (\<exists>\<eta>2' \<Sigma>2'. denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2'))"
    and "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1') \<Longrightarrow> denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2') \<Longrightarrow>
         (\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and>
         \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
proof -
  from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
  from eq have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
  have stmt_defined_iff:
    "(\<exists>\<eta>1' \<Sigma>1'. denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')) \<longleftrightarrow>
     (\<exists>\<eta>2' \<Sigma>2'. denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2'))"
  proof (cases s)
    case (SAssign x e)
    from A3_expr_abstraction(1)[OF wf1 wf2 eq, of e] SAssign
    show ?thesis by (auto split: option.splits prod.splits)
  next
    case (SUpdate x bop e)
    show ?thesis
    proof (cases "\<eta>1 x")
      case None
      with fun_cong[OF sh_eq, of x] have "\<eta>2 x = None"
        by (cases "\<eta>2 x") (simp_all add: shape_env_def)
      with None SUpdate show ?thesis by simp
    next
      case (Some a1)
      from fun_cong[OF sh_eq, of x] Some obtain a2 where h2: "\<eta>2 x = Some a2"
        by (cases "\<eta>2 x") (simp_all add: shape_env_def)
      show ?thesis
      proof (cases "denote_e \<eta>1 \<Sigma>1 e")
        case None
        with A3_expr_abstraction(1)[OF wf1 wf2 eq, of e]
        have "denote_e \<eta>2 \<Sigma>2 e = None" by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
        with None Some h2 SUpdate show ?thesis by simp
      next
        case (Some p1)
        then obtain b1 \<Sigma>1a where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (b1, \<Sigma>1a)" by (cases p1) auto
        from A3_expr_abstraction(1)[OF wf1 wf2 eq, of e] d1
        obtain b2 \<Sigma>2a where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (b2, \<Sigma>2a)" by auto
        from ex_fresh_vname[of "{x} \<union> dom \<eta>1"] fin1 obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>1" and zx: "\<zeta> \<noteq> x" by auto
        from A3_expr_abstraction(2)[OF wf1 wf2 eq d1 d2 zn]
        have eq1: "(\<eta>1(\<zeta> \<mapsto> b1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta> \<mapsto> b2), \<Sigma>2a)"
          and wfa1: "wf_state (\<eta>1(\<zeta> \<mapsto> b1)) \<Sigma>1a" and wfa2: "wf_state (\<eta>2(\<zeta> \<mapsto> b2)) \<Sigma>2a" by blast+
        from ex_fresh_vname[of "{x, \<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>' where z'n: "\<zeta>' \<notin> dom (\<eta>1(\<zeta> \<mapsto> b1))" by auto
        have h11: "(\<eta>1(\<zeta> \<mapsto> b1)) x = Some a1" and h12: "(\<eta>2(\<zeta> \<mapsto> b2)) x = Some a2"
          using \<open>\<eta>1 x = Some a1\<close> h2 zx by auto
        have h21: "(\<eta>1(\<zeta> \<mapsto> b1)) \<zeta> = Some b1" and h22: "(\<eta>2(\<zeta> \<mapsto> b2)) \<zeta> = Some b2" by simp_all
        from A3_op_val_computing(1)[OF wfa1 wfa2 eq1 h11 h12 h21 h22 z'n, of bop]
             \<open>\<eta>1 x = Some a1\<close> h2 d1 d2 SUpdate show ?thesis by auto
      qed
    qed
  next
    case (SExpr e)
    from A3_expr_abstraction(1)[OF wf1 wf2 eq, of e] SExpr show ?thesis by auto
  qed
  have stmt_preserves_obs:
    "\<forall>\<eta>1' \<Sigma>1' \<eta>2' \<Sigma>2'. denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1') \<longrightarrow> denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2') \<longrightarrow>
       (\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
  proof (cases s)
    case (SAssign x e)
    show ?thesis
    proof (intro allI impI)
      fix \<eta>1' \<Sigma>1' \<eta>2' \<Sigma>2'
      assume ds1: "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')"
         and ds2: "denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2')"
      from ds1 SAssign obtain v1 where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1')" and e1': "\<eta>1' = \<eta>1(x \<mapsto> v1)"
        by (auto split: option.split_asm prod.split_asm)
      from ds2 SAssign obtain v2 where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2')" and e2': "\<eta>2' = \<eta>2(x \<mapsto> v2)"
        by (auto split: option.split_asm prod.split_asm)
      from shape_env_eq_dom[OF sh_eq] obtain \<zeta> where
        zn: "\<zeta> \<notin> dom \<eta>1" and zn2: "\<zeta> \<notin> dom \<eta>2" and zx: "\<zeta> \<noteq> x"
        using ex_fresh_vname[of "{x} \<union> dom \<eta>1"] fin1 by auto
      from A3_expr_abstraction(2)[OF wf1 wf2 eq d1 d2 zn]
      have eqv: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2')"
        and wfv1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1'" and wfv2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'"
        and ex1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ex2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" by blast+
      from wfv1 have nev: "v1 \<noteq> VVec []" by (auto simp: wf_state_def dest!: spec[where x=\<zeta>])
      from wfv1 wfv2 have wft1': "wf_table \<Sigma>1'" and wft2': "wf_table \<Sigma>2'" unfolding wf_state_def by simp_all
      from obs_equiv_replace_var[OF wf_state_ext[OF wf1 wft1' ex1] wf_state_ext[OF wf2 wft2' ex2]
                                    eqv wfv1 wfv2 zn zn2 zx nev]
           e1' e2' ex1 ex2
      show "(\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
        by simp
    qed
  next
    case (SUpdate x bop e)
    show ?thesis
    proof (intro allI impI)
      fix \<eta>1' \<Sigma>1' \<eta>2' \<Sigma>2'
      assume ds1: "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')"
         and ds2: "denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2')"
      from ds1 SUpdate obtain a1 b1 u1 where
        hx1: "\<eta>1 x = Some a1" and d1: "denote_e \<eta>1 \<Sigma>1 e = Some (b1, \<Sigma>1')"
        and op1: "op_val a1 bop b1 = Some u1" and e1': "\<eta>1' = \<eta>1(x \<mapsto> u1)"
        by (cases "\<eta>1 x"; cases "denote_e \<eta>1 \<Sigma>1 e") (auto split: option.split_asm)
      from ds2 SUpdate obtain a2 b2 u2 where
        hx2: "\<eta>2 x = Some a2" and d2: "denote_e \<eta>2 \<Sigma>2 e = Some (b2, \<Sigma>2')"
        and op2: "op_val a2 bop b2 = Some u2" and e2': "\<eta>2' = \<eta>2(x \<mapsto> u2)"
        by (cases "\<eta>2 x"; cases "denote_e \<eta>2 \<Sigma>2 e") (auto split: option.split_asm)
      from ex_fresh_vname[of "{x} \<union> dom \<eta>1"] fin1 obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>1" and zx: "\<zeta> \<noteq> x" by auto
      from ex_fresh_vname[of "{x, \<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>' where
        z'n: "\<zeta>' \<notin> dom \<eta>1" and z'x: "\<zeta>' \<noteq> x" and z'z: "\<zeta>' \<noteq> \<zeta>" by auto
      from A3_expr_abstraction(2)[OF wf1 wf2 eq d1 d2 zn]
      have eq1: "(\<eta>1(\<zeta> \<mapsto> b1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> b2), \<Sigma>2')"
        and wfa1: "wf_state (\<eta>1(\<zeta> \<mapsto> b1)) \<Sigma>1'" and wfa2: "wf_state (\<eta>2(\<zeta> \<mapsto> b2)) \<Sigma>2'"
        and ex1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ex2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" by blast+
      from z'n z'z have z'n1: "\<zeta>' \<notin> dom (\<eta>1(\<zeta> \<mapsto> b1))" by simp
      have h11: "(\<eta>1(\<zeta> \<mapsto> b1)) x = Some a1" and h12: "(\<eta>2(\<zeta> \<mapsto> b2)) x = Some a2" using hx1 hx2 zx by auto
      have h21: "(\<eta>1(\<zeta> \<mapsto> b1)) \<zeta> = Some b1" and h22: "(\<eta>2(\<zeta> \<mapsto> b2)) \<zeta> = Some b2" by simp_all
      from A3_op_val_computing(2)[OF wfa1 wfa2 eq1 h11 h12 h21 h22 z'n1 op1 op2]
      have eq2: "(\<eta>1(\<zeta> \<mapsto> b1, \<zeta>' \<mapsto> u1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> b2, \<zeta>' \<mapsto> u2), \<Sigma>2')"
        and wfb1: "wf_state (\<eta>1(\<zeta> \<mapsto> b1, \<zeta>' \<mapsto> u1)) \<Sigma>1'"
        and wfb2: "wf_state (\<eta>2(\<zeta> \<mapsto> b2, \<zeta>' \<mapsto> u2)) \<Sigma>2'" by blast+
      from shape_env_eq_dom[OF sh_eq] zn z'n have zn2: "\<zeta> \<notin> dom \<eta>2" and z'n2: "\<zeta>' \<notin> dom \<eta>2" by auto
      from obs_equiv_forget_fresh_upd[OF wfb1 wfb2 eq2 zn zn2 z'z[symmetric]]
      have eq3: "(\<eta>1(\<zeta>' \<mapsto> u1), \<Sigma>1') \<approx> (\<eta>2(\<zeta>' \<mapsto> u2), \<Sigma>2')"
        and wfc1: "wf_state (\<eta>1(\<zeta>' \<mapsto> u1)) \<Sigma>1'"
        and wfc2: "wf_state (\<eta>2(\<zeta>' \<mapsto> u2)) \<Sigma>2'" by blast+
      from wfc1 have nev: "u1 \<noteq> VVec []" and wft1': "wf_table \<Sigma>1'"
        by (auto simp: wf_state_def dest!: spec[where x=\<zeta>'])
      from wfc2 have wft2': "wf_table \<Sigma>2'" unfolding wf_state_def by simp
      from obs_equiv_replace_var[OF wf_state_ext[OF wf1 wft1' ex1] wf_state_ext[OF wf2 wft2' ex2]
                                    eq3 wfc1 wfc2 z'n z'n2 z'x nev]
           e1' e2' ex1 ex2
      show "(\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
    qed
  next
    case (SExpr e)
    show ?thesis
    proof (intro allI impI)
      fix \<eta>1' \<Sigma>1' \<eta>2' \<Sigma>2'
      assume ds1: "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')"
         and ds2: "denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2')"
      from ds1 SExpr obtain v1 where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1')" and e1': "\<eta>1' = \<eta>1"
        by (cases "denote_e \<eta>1 \<Sigma>1 e") auto
      from ds2 SExpr obtain v2 where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2')" and e2': "\<eta>2' = \<eta>2"
        by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
      from ex_fresh_vname[of "dom \<eta>1"] fin1 obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>1" by blast
      from shape_env_eq_dom[OF sh_eq] zn have zn2: "\<zeta> \<notin> dom \<eta>2" by simp
      from A3_expr_abstraction(2)[OF wf1 wf2 eq d1 d2 zn]
      have eq1: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2')"
        and wfa1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1'" and wfa2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'"
        and ex1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ex2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" by blast+
      from obs_equiv_forget_fresh[OF wfa1 wfa2 eq1 zn zn2] e1' e2' ex1 ex2
      show "(\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
    qed
  qed
  from stmt_defined_iff stmt_preserves_obs
  show "(\<exists>\<eta>1' \<Sigma>1'. denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')) \<longleftrightarrow>
        (\<exists>\<eta>2' \<Sigma>2'. denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2'))"
    and "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1') \<Longrightarrow> denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2') \<Longrightarrow>
         (\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
    by blast+
qed

lemma A4_prog_abstraction:
  assumes "wf_state \<eta>1 \<Sigma>1" "wf_state \<eta>2 \<Sigma>2" "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
  shows "denote_p \<eta>1 \<Sigma>1 p = denote_p \<eta>2 \<Sigma>2 p"
  using assms
proof (induction p arbitrary: \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2)
  case (PReturn e)
  from PReturn.prems(1) have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
  from ex_fresh_vname[of "dom \<eta>1"] fin1 obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>1" by blast
  show ?case
  proof (cases "denote_e \<eta>1 \<Sigma>1 e")
    case None
    with A3_expr_abstraction(1)[OF PReturn.prems, of e]
    have "denote_e \<eta>2 \<Sigma>2 e = None" by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
    with None show ?thesis by simp
  next
    case (Some p1)
    then obtain v1 \<Sigma>1' where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1')" by (cases p1) auto
    from A3_expr_abstraction(1)[OF PReturn.prems, of e] d1
    obtain v2 \<Sigma>2' where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2')" by auto
    from A3_expr_abstraction(2)[OF PReturn.prems d1 d2 zn]
    have eq1: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2')"
      and wfa1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1'" and wfa2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'" by blast+
    from eq1 have "shape_env (\<eta>1(\<zeta> \<mapsto> v1)) \<zeta> = shape_env (\<eta>2(\<zeta> \<mapsto> v2)) \<zeta>"
      by (simp add: obs_equiv_def obs_def)
    then have shv: "shape_val v1 = shape_val v2" by (simp add: shape_env_def)
    show ?thesis
    proof (cases v1)
      case (VVec _) with shv d1 d2 show ?thesis by (cases v2) simp_all
    next
      case (VScalar a1)
      with shv obtain a2 where v2e: "v2 = VScalar a2" and sha: "shape_scalar a1 = shape_scalar a2"
        by (cases v2) simp_all
      show ?thesis
      proof (cases a1)
        case (SReal r) with sha d1 d2 VScalar v2e show ?thesis by (cases a2) simp_all
      next
        case (SRV X1)
        with sha obtain X2 where a2e: "a2 = SRV X2" by (cases a2) simp_all
        have h1: "(\<eta>1(\<zeta> \<mapsto> v1)) \<zeta> = Some (VScalar (SRV X1))" using VScalar SRV by simp
        have h2: "(\<eta>2(\<zeta> \<mapsto> v2)) \<zeta> = Some (VScalar (SRV X2))" using v2e a2e by simp
        from out_law_eq_of_obs_equiv[OF wfa1 wfa2 eq1 h1 h2] SRV a2e
        have "out_law \<Sigma>1' a1 = out_law \<Sigma>2' a2" by simp
        with d1 d2 VScalar v2e show ?thesis by simp
      qed
    qed
  qed
next
  case (PSeq s p)
  show ?case
  proof (cases "denote_s \<eta>1 \<Sigma>1 s")
    case None
    with A4_stmt_abstraction(1)[OF PSeq.prems, of s]
    have "denote_s \<eta>2 \<Sigma>2 s = None" by (cases "denote_s \<eta>2 \<Sigma>2 s") auto
    with None show ?thesis by simp
  next
    case (Some st1)
    then obtain \<eta>1' \<Sigma>1' where ds1: "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')" by (cases st1) auto
    from A4_stmt_abstraction(1)[OF PSeq.prems, of s] ds1
    obtain \<eta>2' \<Sigma>2' where ds2: "denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2')" by auto
    from A4_stmt_abstraction(2)[OF PSeq.prems ds1 ds2]
    have eq': "(\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2')" and wf1': "wf_state \<eta>1' \<Sigma>1'" and wf2': "wf_state \<eta>2' \<Sigma>2'" by blast+
    from PSeq.IH[OF wf1' wf2' eq'] ds1 ds2 show ?thesis by simp
  qed
qed

section \<open>A5: Lifted Denotation on Observations and Compositionality\<close>

text \<open>
  Quotient lifting of statement and program denotations onto well-formed
  observations (\<open>denote_stmt_obs\<close>, \<open>denote_prog_obs\<close>) and sequential
  compositionality (\<open>A5_lifted_seq\<close>).
\<close>

definition wf_obs :: "state_shape \<times> (pos \<Rightarrow> real_err) measure \<Rightarrow> bool" where
  "wf_obs ob \<longleftrightarrow> (\<exists>\<eta> \<Sigma>. wf_state \<eta> \<Sigma> \<and> obs (\<eta>, \<Sigma>) = ob)"

definition pick_state :: "state_shape \<times> (pos \<Rightarrow> real_err) measure \<Rightarrow> val_env \<times> law_table" where
  "pick_state ob = (SOME st. wf_state (fst st) (snd st) \<and> obs st = ob)"

lemma pick_state_spec:
  assumes "wf_obs ob"
  shows "wf_state (fst (pick_state ob)) (snd (pick_state ob)) \<and> obs (pick_state ob) = ob"
  unfolding pick_state_def using assms unfolding wf_obs_def
  by (metis (mono_tags, lifting) fst_conv snd_conv someI_ex)

definition denote_stmt_obs ::
  "stmt \<Rightarrow> state_shape \<times> (pos \<Rightarrow> real_err) measure \<Rightarrow> (state_shape \<times> (pos \<Rightarrow> real_err) measure) option" where
  "denote_stmt_obs s ob =
     (if wf_obs ob then map_option obs (denote_s (fst (pick_state ob)) (snd (pick_state ob)) s) else None)"

definition denote_prog_obs ::
  "prog \<Rightarrow> state_shape \<times> (pos \<Rightarrow> real_err) measure \<Rightarrow> real_err measure option" where
  "denote_prog_obs p ob =
     (if wf_obs ob then denote_p (fst (pick_state ob)) (snd (pick_state ob)) p else None)"

abbreviation denote_s_sharp ::
  "stmt \<Rightarrow> state_shape \<times> (pos \<Rightarrow> real_err) measure \<Rightarrow> (state_shape \<times> (pos \<Rightarrow> real_err) measure) option" where
  "denote_s_sharp \<equiv> denote_stmt_obs"

abbreviation denote_p_sharp ::
  "prog \<Rightarrow> state_shape \<times> (pos \<Rightarrow> real_err) measure \<Rightarrow> real_err measure option" where
  "denote_p_sharp \<equiv> denote_prog_obs"

lemma A5_lifted_denote_s:
  assumes wf: "wf_state \<eta> \<Sigma>"
  shows "denote_stmt_obs s (obs (\<eta>, \<Sigma>)) = map_option obs (denote_s \<eta> \<Sigma> s)"
proof -
  let ?ob = "obs (\<eta>, \<Sigma>)"
  from wf have wfo: "wf_obs ?ob" unfolding wf_obs_def by blast
  from pick_state_spec[OF wfo] obtain \<eta>0 \<Sigma>0 where
    p_eq: "pick_state ?ob = (\<eta>0, \<Sigma>0)" and wf0: "wf_state \<eta>0 \<Sigma>0" and eq0: "(\<eta>0, \<Sigma>0) \<approx> (\<eta>, \<Sigma>)"
    by (cases "pick_state ?ob") (auto simp: obs_equiv_def)
  show ?thesis
  proof (cases "denote_s \<eta>0 \<Sigma>0 s")
    case None
    with A4_stmt_abstraction(1)[OF wf0 wf eq0, of s]
    have "denote_s \<eta> \<Sigma> s = None" by (cases "denote_s \<eta> \<Sigma> s") auto
    with wfo p_eq None show ?thesis by (simp add: denote_stmt_obs_def)
  next
    case (Some st0)
    then obtain \<eta>0' \<Sigma>0' where ds0: "denote_s \<eta>0 \<Sigma>0 s = Some (\<eta>0', \<Sigma>0')" by (cases st0) auto
    from A4_stmt_abstraction(1)[OF wf0 wf eq0, of s] ds0
    obtain \<eta>' \<Sigma>' where ds: "denote_s \<eta> \<Sigma> s = Some (\<eta>', \<Sigma>')" by auto
    from A4_stmt_abstraction(2)[OF wf0 wf eq0 ds0 ds]
    have "obs (\<eta>0', \<Sigma>0') = obs (\<eta>', \<Sigma>')" by (simp add: obs_equiv_def)
    with wfo p_eq ds0 ds show ?thesis by (simp add: denote_stmt_obs_def)
  qed
qed

lemma A5_lifted_denote_p:
  assumes wf: "wf_state \<eta> \<Sigma>"
  shows "denote_prog_obs p (obs (\<eta>, \<Sigma>)) = denote_p \<eta> \<Sigma> p"
proof -
  let ?ob = "obs (\<eta>, \<Sigma>)"
  from wf have wfo: "wf_obs ?ob" unfolding wf_obs_def by blast
  from pick_state_spec[OF wfo] obtain \<eta>0 \<Sigma>0 where
    p_eq: "pick_state ?ob = (\<eta>0, \<Sigma>0)" and wf0: "wf_state \<eta>0 \<Sigma>0" and eq0: "(\<eta>0, \<Sigma>0) \<approx> (\<eta>, \<Sigma>)"
    by (cases "pick_state ?ob") (auto simp: obs_equiv_def)
  from A4_prog_abstraction[OF wf0 wf eq0, of p] wfo p_eq show ?thesis
    by (simp add: denote_prog_obs_def)
qed

lemma A5_lifted_seq:
  assumes wfo: "wf_obs ob"
  shows "denote_prog_obs (PSeq s p) ob = Option.bind (denote_stmt_obs s ob) (denote_prog_obs p)"
proof -
  from pick_state_spec[OF wfo] obtain \<eta> \<Sigma> where
    wf: "wf_state \<eta> \<Sigma>" and ob_eq: "ob = obs (\<eta>, \<Sigma>)"
    by (cases "pick_state ob") auto
  show ?thesis
  proof (cases "denote_s \<eta> \<Sigma> s")
    case None
    then show ?thesis unfolding ob_eq using A5_lifted_denote_s[OF wf, of s] A5_lifted_denote_p[OF wf, of "PSeq s p"]
      by simp
  next
    case (Some st')
    then obtain \<eta>' \<Sigma>' where ds: "denote_s \<eta> \<Sigma> s = Some (\<eta>', \<Sigma>')" by (cases st') auto
    have eq_refl: "(\<eta>, \<Sigma>) \<approx> (\<eta>, \<Sigma>)" by (simp add: obs_equiv_def)
    from A4_stmt_abstraction(2)[OF wf wf eq_refl ds ds] have wf': "wf_state \<eta>' \<Sigma>'" by blast
    show ?thesis unfolding ob_eq
      using ds A5_lifted_denote_s[OF wf, of s] A5_lifted_denote_p[OF wf, of "PSeq s p"]
            A5_lifted_denote_p[OF wf', of p] by simp
  qed
qed

end
