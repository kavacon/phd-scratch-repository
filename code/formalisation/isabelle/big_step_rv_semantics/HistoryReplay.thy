theory HistoryReplay
  imports Adequacy
begin

text \<open>
  Scalar history replay for re-preparing random variables across fresh law-table
  extensions.

  This theory defines random-variable replay (\<open>replay_rv\<close>, \<open>replay_scalar\<close>)
  and fresh scalar instance allocation (\<open>fresh_scalar_inst\<close>), proves marginal
  preservation (\<open>replay_rv_marginal\<close>) and observational equivalence for
  replayed scalar bindings (\<open>replay_rv_obs_equiv*\<close>, \<open>replay_scalar_obs_equiv_gen\<close>),
  and derives replay soundness for \<open>EDistIndep\<close> (\<open>replay_dist_indep*\<close>).
\<close>

section \<open>History Replay for Scalar Re-preparation\<close>

text \<open>
  Re-indexing random variables along an injective table-domain renaming \<open>\<pi>\<close>,
  allocating fresh scalar instances, and preserving \<open>obs_equiv\<close> and program
  denotation across re-preparation.
\<close>

definition replay_rv :: "(nat \<Rightarrow> nat) \<Rightarrow> (outcome \<Rightarrow> real_err) \<Rightarrow> outcome \<Rightarrow> real_err" where
  "replay_rv \<pi> X \<omega> = X (\<lambda>t. \<omega> (\<pi> t))"

fun replay_scalar :: "(nat \<Rightarrow> nat) \<Rightarrow> scalar_val \<Rightarrow> scalar_val" where
  "replay_scalar _ (SReal r) = SReal r"
| "replay_scalar \<pi> (SRV X) = SRV (replay_rv \<pi> X)"

fun fresh_scalar_inst :: "law_table \<Rightarrow> scalar_val \<Rightarrow> scalar_val \<times> law_table" where
  "fresh_scalar_inst \<Sigma> (SReal r) = (SReal r, \<Sigma>)"
| "fresh_scalar_inst \<Sigma> (SRV X) =
    (let s = fresh_inst \<Sigma> in (SRV (proj_inst s), \<Sigma>(s \<mapsto> out_law \<Sigma> (SRV X))))"

lemma replay_rv_wf:
  assumes "is_rv X" "finite T" "reads_only_rv T X"
  shows "is_rv (replay_rv \<pi> X)" and "reads_only_rv (\<pi> ` T) (replay_rv \<pi> X)"
proof -
  from F1_factor[OF assms] obtain g where
    gm: "g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M"
    and geq: "\<forall>\<omega>. X \<omega> = g (restrict \<omega> T)" by blast
  define sub :: "(nat \<Rightarrow> real_err) \<Rightarrow> (nat \<Rightarrow> real_err)" where
    "sub y = restrict (\<lambda>t. y (\<pi> t)) T" for y
  have sub_m: "sub \<in> measurable (PiM (\<pi> ` T) (\<lambda>_. real_err_M)) (PiM T (\<lambda>_. real_err_M))"
    unfolding sub_def by (rule measurable_restrict) (simp add: measurable_component_singleton)
  define \<phi> :: "(nat \<Rightarrow> real_err) \<Rightarrow> real_err" where
    "\<phi> = g \<circ> sub"
  have phi_m: "\<phi> \<in> measurable (PiM (\<pi> ` T) (\<lambda>_. real_err_M)) real_err_M"
    unfolding \<phi>_def by (rule measurable_comp[OF sub_m gm])
  have r_eq: "\<forall>\<omega>. replay_rv \<pi> X \<omega> = \<phi> (restrict \<omega> (\<pi> ` T))"
  proof
    fix \<omega>
    have "restrict (\<lambda>t. \<omega> (\<pi> t)) T = sub (restrict \<omega> (\<pi> ` T))"
      unfolding sub_def by (auto simp: restrict_def fun_eq_iff)
    then show "replay_rv \<pi> X \<omega> = \<phi> (restrict \<omega> (\<pi> ` T))"
      by (simp add: replay_rv_def geq \<phi>_def)
  qed
  from phi_m r_eq finite_imageI[OF assms(2)]
  show "is_rv (replay_rv \<pi> X)" unfolding is_rv_def by blast
  from r_eq show "reads_only_rv (\<pi> ` T) (replay_rv \<pi> X)"
    unfolding reads_only_rv_def by metis
qed

lemma replay_rv_marginal:
  assumes wf: "wf_table \<Sigma>" and wf': "wf_table \<Sigma>'"
    and fin: "finite T" and rv: "is_rv X" and ro: "reads_only_rv T X"
    and inj: "inj_on \<pi> T" and same_law: "\<forall>t \<in> T. \<Sigma>' (\<pi> t) = \<Sigma> t"
  shows "out_law \<Sigma>' (SRV (replay_rv \<pi> X)) = out_law \<Sigma> (SRV X)"
proof -
  from F1_factor[OF rv fin ro] obtain g where
    gm: "g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M"
    and geq: "\<forall>\<omega>. X \<omega> = g (restrict \<omega> T)" by blast
  have X_eq: "X = g \<circ> (\<lambda>\<omega>. restrict \<omega> T)" using geq by (intro HOL.ext) simp
  have r_eq: "replay_rv \<pi> X = g \<circ> (\<lambda>\<omega>. restrict (\<lambda>t. \<omega> (\<pi> t)) T)"
    using geq by (intro HOL.ext) (simp add: replay_rv_def)
  have r1_m: "(\<lambda>\<omega>. restrict \<omega> T) \<in> measurable (P_table \<Sigma>) (PiM T (\<lambda>_. real_err_M))"
    by (rule measurable_restrict_P_table[OF wf])
  have r2_sub_m: "(\<lambda>y. restrict (\<lambda>t. y (\<pi> t)) T) \<in> measurable (PiM (\<pi> ` T) (\<lambda>_. real_err_M)) (PiM T (\<lambda>_. real_err_M))"
    by (rule measurable_restrict) (simp add: measurable_component_singleton)
  have r2_comp: "(\<lambda>y. restrict (\<lambda>t. y (\<pi> t)) T) \<circ> (\<lambda>\<omega>. restrict \<omega> (\<pi> ` T)) = (\<lambda>\<omega>. restrict (\<lambda>t. \<omega> (\<pi> t)) T)"
    by (intro HOL.ext) (auto simp: restrict_def)
  have r2_m: "(\<lambda>\<omega>. restrict (\<lambda>t. \<omega> (\<pi> t)) T) \<in> measurable (P_table \<Sigma>') (PiM T (\<lambda>_. real_err_M))"
    using measurable_comp[OF measurable_restrict_P_table[OF wf'] r2_sub_m] unfolding r2_comp .
  have hat_eq: "\<And>t. t \<in> T \<Longrightarrow> hat_table \<Sigma>' (\<pi> t) = hat_table \<Sigma> t"
    using same_law by (simp add: hat_table_def)
  have sets_eq: "sets (PiM T (\<lambda>t. hat_table \<Sigma>' (\<pi> t))) = sets (PiM T (\<lambda>_. real_err_M))"
    by (rule sets_PiM_cong) (simp_all add: sets_hat_table[OF wf'])
  have perm_law: "distr (P_table \<Sigma>') (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict (\<lambda>t. \<omega> (\<pi> t)) T) = PiM T (hat_table \<Sigma>)"
  proof -
    have "distr (P_table \<Sigma>') (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict (\<lambda>t. \<omega> (\<pi> t)) T) =
          distr (PiM UNIV (hat_table \<Sigma>')) (PiM T (\<lambda>t. hat_table \<Sigma>' (\<pi> t))) (\<lambda>\<omega>. restrict (\<lambda>t. \<omega> (\<pi> t)) T)"
      unfolding P_table_def by (rule distr_cong[OF refl sets_eq[symmetric] refl])
    also have "\<dots> = PiM T (\<lambda>t. hat_table \<Sigma>' (\<pi> t))"
      by (rule distr_PiM_reindex[OF prob_space_hat_table[OF wf'] inj]) simp
    also have "\<dots> = PiM T (hat_table \<Sigma>)"
      by (rule PiM_cong[OF refl]) (simp add: hat_eq)
    finally show ?thesis .
  qed
  have "out_law \<Sigma>' (SRV (replay_rv \<pi> X)) = distr (P_table \<Sigma>') real_err_M (g \<circ> (\<lambda>\<omega>. restrict (\<lambda>t. \<omega> (\<pi> t)) T))"
    by (simp add: r_eq)
  also have "\<dots> = distr (distr (P_table \<Sigma>') (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict (\<lambda>t. \<omega> (\<pi> t)) T)) real_err_M g"
    by (rule distr_distr[symmetric, OF gm r2_m])
  also have "\<dots> = distr (PiM T (hat_table \<Sigma>)) real_err_M g"
    by (simp add: perm_law)
  also have "\<dots> = distr (distr (P_table \<Sigma>) (PiM T (\<lambda>_. real_err_M)) (\<lambda>\<omega>. restrict \<omega> T)) real_err_M g"
    by (simp add: F2_marginal[OF wf fin])
  also have "\<dots> = out_law \<Sigma> (SRV X)"
    using distr_distr[OF gm r1_m] by (simp add: X_eq)
  finally show ?thesis .
qed

lemma val_rv_law_scalar_eq:
  assumes wf: "wf_table \<Sigma>" and wfa: "wf_scalar a"
  shows "val_rv_law \<Sigma> (VScalar a) =
         (case a of SReal _ \<Rightarrow> PiM {} (\<lambda>_. real_err_M)
          | SRV X \<Rightarrow> distr (out_law \<Sigma> (SRV X)) (PiM {0} (\<lambda>_. real_err_M)) (\<lambda>r. (\<lambda>_. undefined)(0 := r)))"
proof (cases a)
  case (SReal r)
  have "val_rv_tuple (VScalar (SReal r)) = (\<lambda>_. (\<lambda>_. undefined))"
    by (intro HOL.ext) (simp add: val_rv_tuple_def)
  then have "val_rv_law \<Sigma> (VScalar (SReal r)) = distr (P_table \<Sigma>) (PiM ({}::nat set) (\<lambda>_. real_err_M)) (\<lambda>_. (\<lambda>_. undefined))"
    by (simp add: val_rv_law_def)
  also have "\<dots> = PiM ({}::nat set) (\<lambda>_. real_err_M)"
  proof (rule measure_eqI)
    fix A assume A_sets_d: "A \<in> sets (distr (P_table \<Sigma>) (PiM ({}::nat set) (\<lambda>_. real_err_M)) (\<lambda>_. (\<lambda>_. undefined)))"
    then have A_sets: "A \<in> sets (PiM ({}::nat set) (\<lambda>_. real_err_M))" by simp
    have sp_empty: "space (PiM ({}::nat set) (\<lambda>_. real_err_M)) = {\<lambda>_. undefined}"
      by (simp add: space_PiM PiE_empty_domain)
    from A_sets sets.sets_into_space[OF A_sets] sp_empty
    have A_cases: "A = {} \<or> A = {\<lambda>_. undefined}" by auto
    have cm: "(\<lambda>_::outcome. (\<lambda>_::nat. undefined)) \<in> measurable (P_table \<Sigma>) (PiM ({}::nat set) (\<lambda>_. real_err_M))"
      by (rule measurable_const) (simp add: sp_empty)
    have ps_pi: "prob_space (PiM ({}::nat set) (\<lambda>_. real_err_M))"
      by (rule prob_space_PiM) simp
    have ps_d: "prob_space (distr (P_table \<Sigma>) (PiM ({}::nat set) (\<lambda>_. real_err_M)) (\<lambda>_. (\<lambda>_. undefined)))"
      by (rule prob_space.prob_space_distr[OF prob_space_P_table[OF wf] cm])
    have e1: "emeasure (distr (P_table \<Sigma>) (PiM ({}::nat set) (\<lambda>_. real_err_M)) (\<lambda>_. (\<lambda>_. undefined))) {\<lambda>_. undefined} = 1"
      using prob_space.emeasure_space_1[OF ps_d] sp_empty by simp
    have e2: "emeasure (PiM ({}::nat set) (\<lambda>_. real_err_M)) {\<lambda>_. undefined} = 1"
      using prob_space.emeasure_space_1[OF ps_pi] sp_empty by simp
    from A_cases e1 e2
    show "emeasure (distr (P_table \<Sigma>) (PiM ({}::nat set) (\<lambda>_. real_err_M)) (\<lambda>_. (\<lambda>_. undefined))) A =
          emeasure (PiM ({}::nat set) (\<lambda>_. real_err_M)) A"
      by auto
  qed simp
  finally show ?thesis using SReal by simp
next
  case (SRV X)
  let ?f = "\<lambda>r :: real_err. (\<lambda>_ :: nat. undefined)(0 := r)"
  have fm: "?f \<in> measurable real_err_M (PiM {0} (\<lambda>_. real_err_M))"
    by (rule measurable_PiM_single) (auto simp: measurable_ident split: if_splits)
  from wfa SRV have xm: "X \<in> measurable (P_table \<Sigma>) real_err_M"
    by (simp add: is_rv_measurable_P_table[OF wf])
  have comp_eq: "?f \<circ> X = val_rv_tuple (VScalar (SRV X))"
    by (intro HOL.ext) (auto simp: val_rv_tuple_def fun_upd_def)
  have "distr (out_law \<Sigma> (SRV X)) (PiM {0} (\<lambda>_. real_err_M)) ?f =
        distr (P_table \<Sigma>) (PiM {0} (\<lambda>_. real_err_M)) (?f \<circ> X)"
    using distr_distr[OF fm xm] by simp
  with comp_eq SRV show ?thesis by (simp add: val_rv_law_def)
qed

lemma PiM_singleton_distr:
  assumes err: "is_err_law \<mu>"
  shows "distr \<mu> (PiM {0} (\<lambda>_. real_err_M)) (\<lambda>r. (\<lambda>_::nat. undefined)(0 := r)) = PiM {0} (\<lambda>_. \<mu>)"
proof -
  let ?f = "\<lambda>r::real_err. (\<lambda>_::nat. undefined)(0 := r)"
  from err have ps: "prob_space \<mu>" and smu: "sets \<mu> = sets real_err_M"
    unfolding is_err_law_def by simp_all
  from sets_eq_imp_space_eq[OF smu] have spmu: "space \<mu> = space real_err_M" .
  have fm: "?f \<in> measurable \<mu> (PiM {0} (\<lambda>_. real_err_M))"
    by (rule measurable_PiM_single) (auto simp: measurable_def smu spmu split: if_splits)
  have sets_pi: "sets (PiM {0} (\<lambda>_. \<mu>)) = sets (PiM {0} (\<lambda>_. real_err_M))"
    by (rule sets_PiM_cong) (simp_all add: smu)
  interpret H: prob_space \<mu> by (rule ps)
  interpret P: product_prob_space "\<lambda>_::nat. \<mu>" "{0}" by unfold_locales
  show ?thesis
  proof (rule measure_eqI)
    fix A assume A: "A \<in> sets (distr \<mu> (PiM {0} (\<lambda>_. real_err_M)) ?f)"
    then have A_pi: "A \<in> sets (PiM {0} (\<lambda>_. real_err_M))" by simp
    from sets.sets_into_space[OF A_pi] have A_sub: "A \<subseteq> PiE {0} (\<lambda>_. space real_err_M)"
      by (simp add: space_PiM)
    let ?B = "?f -` A \<inter> space \<mu>"
    from measurable_sets[OF fm A_pi] have B_mu: "?B \<in> sets \<mu>" by simp
    have A_eq: "A = PiE {0::nat} (\<lambda>_. ?B)"
    proof (intro set_eqI iffI)
      fix y assume yA: "y \<in> A"
      with A_sub have yP: "y \<in> PiE {0::nat} (\<lambda>_. space real_err_M)" by blast
      hence y0: "y 0 \<in> space \<mu>" and y_id: "?f (y 0) = y"
        by (auto simp: spmu PiE_def extensional_def fun_upd_def fun_eq_iff)
      with yA yP show "y \<in> PiE {0::nat} (\<lambda>_. ?B)" by (auto simp: PiE_def)
    next
      fix y assume yB: "y \<in> PiE {0::nat} (\<lambda>_. ?B)"
      hence y0: "y 0 \<in> ?B" and y_id: "?f (y 0) = y"
        by (auto simp: PiE_def extensional_def fun_upd_def fun_eq_iff)
      with y0 show "y \<in> A" by auto
    qed
    have emb_eq: "prod_emb {0::nat} (\<lambda>_. \<mu>) {0::nat} (PiE {0::nat} (\<lambda>_. ?B)) = PiE {0::nat} (\<lambda>_. ?B)"
      using B_mu sets.sets_into_space
      by (auto simp: prod_emb_def space_PiM restrict_def PiE_iff extensional_def)
    have lhs: "emeasure (distr \<mu> (PiM {0::nat} (\<lambda>_. real_err_M)) ?f) A = emeasure \<mu> ?B"
      by (simp add: emeasure_distr[OF fm A_pi])
    have rhs0: "emeasure (PiM {0::nat} (\<lambda>_. \<mu>)) (prod_emb {0::nat} (\<lambda>_. \<mu>) {0::nat} (PiE {0::nat} (\<lambda>_. ?B))) = emeasure \<mu> ?B"
      using P.emeasure_PiM[of "{0::nat}" "\<lambda>_. ?B"] B_mu by simp
    with emb_eq A_eq have rhs: "emeasure (PiM {0::nat} (\<lambda>_. \<mu>)) A = emeasure \<mu> ?B" by simp
    show "emeasure (distr \<mu> (PiM {0} (\<lambda>_. real_err_M)) ?f) A = emeasure (PiM {0} (\<lambda>_. \<mu>)) A"
      using lhs rhs by simp
  qed (simp add: sets_pi)
qed

lemma replay_rv_obs_equiv_gen:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and wf1': "wf_table \<Sigma>1'" and ext1': "\<Sigma>1 \<sqsubseteq> \<Sigma>1'"
    and rvX: "is_rv X" and roX: "reads_only_rv (dom \<Sigma>2) X"
    and rvY: "is_rv Y" and roY: "reads_only_rv (dom \<Sigma>1' - dom \<Sigma>1) Y"
    and same_out: "out_law \<Sigma>1' (SRV Y) = out_law \<Sigma>2 (SRV X)"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "let s = fresh_inst \<Sigma>2; \<Sigma>2' = \<Sigma>2(s \<mapsto> out_law \<Sigma>2 (SRV X)) in
         (\<eta>1(\<zeta> \<mapsto> VScalar (SRV Y)), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (proj_inst s))), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VScalar (SRV Y))) \<Sigma>1' \<and>
         wf_state (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (proj_inst s)))) \<Sigma>2' \<and>
         \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
proof -
  from wf2 have wft2: "wf_table \<Sigma>2" unfolding wf_state_def by simp
  let ?s = "fresh_inst \<Sigma>2" and ?\<mu> = "out_law \<Sigma>2 (SRV X)"
  let ?\<Sigma>2' = "\<Sigma>2(?s \<mapsto> ?\<mu>)"
  from rvX have wfa: "wf_scalar (SRV X)" by simp
  from rvY have wfb: "wf_scalar (SRV Y)" by simp
  from is_err_law_out_law[OF wft2 wfa] have err: "is_err_law ?\<mu>" .
  from E1_new_inst[OF wft2 err refl refl]
  have wf2': "wf_table ?\<Sigma>2'" and ext2': "\<Sigma>2 \<sqsubseteq> ?\<Sigma>2'"
    and rv_s: "is_rv (proj_inst ?s)" by simp_all
  from wft2 fresh_inst_notin_dom have fs: "?s \<notin> dom \<Sigma>2" unfolding wf_table_def by simp
  have ro_s0: "reads_only_scalar {?s} (SRV (proj_inst ?s))"
    by (auto simp: reads_only_rv_def proj_inst_def dest: fun_cong[where x="?s"])
  have s_sub: "{?s} \<subseteq> dom ?\<Sigma>2' - dom \<Sigma>2" using fs by auto
  from F1_enlarge_scalar[OF ro_s0 s_sub]
  have ro_s: "reads_only_scalar (dom ?\<Sigma>2' - dom \<Sigma>2) (SRV (proj_inst ?s))" .
  have vrl: "val_rv_law \<Sigma>1' (VScalar (SRV Y)) = val_rv_law ?\<Sigma>2' (VScalar (SRV (proj_inst ?s)))"
    using val_rv_law_scalar_eq[OF wf1' wfb] PiM_singleton_distr[OF err]
          val_rv_law_proj_inst[OF wft2 fs err] same_out by simp
  have shv: "shape_val (VScalar (SRV Y)) = shape_val (VScalar (SRV (proj_inst ?s)))" by simp
  from roY have ok1: "wf_val (VScalar (SRV Y)) \<and> reads_only_val (dom \<Sigma>1' - dom \<Sigma>1) (VScalar (SRV Y))"
    using rvY by simp
  from rv_s ro_s have ok2: "wf_val (VScalar (SRV (proj_inst ?s))) \<and> reads_only_val (dom ?\<Sigma>2' - dom \<Sigma>2) (VScalar (SRV (proj_inst ?s)))"
    by simp
  from obs_equiv_new_instances[OF wf1 wf2 eq nmem wf1' wf2' ext1' ext2' shv] ok1 ok2 vrl ext2'
  show ?thesis by (simp add: Let_def)
qed

lemmas history_replay_scalar_law_gen = replay_rv_obs_equiv_gen

lemma replay_rv_obs_equiv_law:
  assumes wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and rvX: "is_rv X" and roX: "reads_only_rv (dom \<Sigma>) X"
    and rvY: "is_rv Y" and roY: "reads_only_rv (dom \<Sigma>' - dom \<Sigma>) Y"
    and same_out: "out_law \<Sigma>' (SRV Y) = out_law \<Sigma> (SRV X)"
  shows "let s = fresh_inst \<Sigma>; \<Sigma>'' = \<Sigma>(s \<mapsto> out_law \<Sigma> (SRV X)) in
         (\<eta>(x \<mapsto> VScalar (SRV Y)), \<Sigma>') \<approx> (\<eta>(x \<mapsto> VScalar (SRV (proj_inst s))), \<Sigma>'') \<and>
         wf_state (\<eta>(x \<mapsto> VScalar (SRV Y))) \<Sigma>' \<and>
         wf_state (\<eta>(x \<mapsto> VScalar (SRV (proj_inst s)))) \<Sigma>'' \<and>
         \<Sigma> \<sqsubseteq> \<Sigma>''"
proof -
  let ?\<eta>0 = "\<eta>(x := None)"
  have eq_self: "(\<eta>, \<Sigma>) \<approx> (\<eta>, \<Sigma>)" by (simp add: obs_equiv_def)
  from obs_equiv_forgetting[OF wf wf eq_self, of x]
  have wf0: "wf_state ?\<eta>0 \<Sigma>" by simp
  have eq0: "(?\<eta>0, \<Sigma>) \<approx> (?\<eta>0, \<Sigma>)" by (simp add: obs_equiv_def)
  have nm0: "x \<notin> dom ?\<eta>0" by simp
  have upd1: "?\<eta>0(x \<mapsto> VScalar (SRV Y)) = \<eta>(x \<mapsto> VScalar (SRV Y))"
    and upd2: "?\<eta>0(x \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>)))) =
               \<eta>(x \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>))))"
    by (intro HOL.ext; auto simp: fun_upd_def)+
  from replay_rv_obs_equiv_gen[OF wf0 wf0 eq0 wf' ext rvX roX rvY roY same_out nm0]
  show ?thesis by (simp add: Let_def upd1 upd2)
qed

lemmas history_replay_scalar_law = replay_rv_obs_equiv_law

lemma replay_rv_obs_equiv:
  assumes wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and rvX: "is_rv X" and fin: "finite T" and Tsub: "T \<subseteq> dom \<Sigma>" and roX: "reads_only_rv T X"
    and inj: "inj_on \<pi> T" and disj: "\<pi> ` T \<subseteq> dom \<Sigma>' - dom \<Sigma>"
    and same_law: "\<forall>t \<in> T. \<Sigma>' (\<pi> t) = \<Sigma> t"
  shows "let s = fresh_inst \<Sigma>; \<Sigma>'' = \<Sigma>(s \<mapsto> out_law \<Sigma> (SRV X)) in
         (\<eta>(x \<mapsto> VScalar (SRV (replay_rv \<pi> X))), \<Sigma>') \<approx> (\<eta>(x \<mapsto> VScalar (SRV (proj_inst s))), \<Sigma>'') \<and>
         wf_state (\<eta>(x \<mapsto> VScalar (SRV (replay_rv \<pi> X)))) \<Sigma>' \<and>
         wf_state (\<eta>(x \<mapsto> VScalar (SRV (proj_inst s)))) \<Sigma>'' \<and>
         \<Sigma> \<sqsubseteq> \<Sigma>''"
proof -
  from wf have wft: "wf_table \<Sigma>" unfolding wf_state_def by simp
  from F1_enlarge_rv[OF roX Tsub] have ro_dom: "reads_only_rv (dom \<Sigma>) X" .
  from replay_rv_wf[OF rvX fin roX]
       replay_rv_marginal[OF wft wf' fin rvX roX inj same_law]
  have rvY: "is_rv (replay_rv \<pi> X)"
    and roY_T: "reads_only_rv (\<pi> ` T) (replay_rv \<pi> X)"
    and same_out: "out_law \<Sigma>' (SRV (replay_rv \<pi> X)) = out_law \<Sigma> (SRV X)" by blast+
  from F1_enlarge_rv[OF roY_T disj]
  have roY: "reads_only_rv (dom \<Sigma>' - dom \<Sigma>) (replay_rv \<pi> X)" .
  from replay_rv_obs_equiv_law[OF wf wf' ext rvX ro_dom rvY roY same_out]
  show ?thesis .
qed

lemmas history_replay_scalar = replay_rv_obs_equiv

lemma replay_scalar_obs_equiv_gen:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and wf1': "wf_table \<Sigma>1'" and ext1': "\<Sigma>1 \<sqsubseteq> \<Sigma>1'"
    and wfa: "wf_scalar a" and roa: "reads_only_scalar (dom \<Sigma>2) a"
    and wfb: "wf_scalar b" and rob: "reads_only_scalar (dom \<Sigma>1' - dom \<Sigma>1) b"
    and shab: "shape_scalar b = shape_scalar a"
    and same_out: "out_law \<Sigma>1' b = out_law \<Sigma>2 a"
    and rep: "fresh_scalar_inst \<Sigma>2 a = (a', \<Sigma>2')"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "(\<eta>1(\<zeta> \<mapsto> VScalar b), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VScalar a'), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VScalar b)) \<Sigma>1' \<and>
         wf_state (\<eta>2(\<zeta> \<mapsto> VScalar a')) \<Sigma>2' \<and>
         \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
proof (cases a)
  case (SReal r)
  with shab rep have b_eq: "b = SReal r" and a'_eq: "a' = SReal r" and s2': "\<Sigma>2' = \<Sigma>2"
    by (cases b; simp)+
  from obs_equiv_new_instances[OF wf1 wf2 eq nmem wf1' _ ext1', of \<Sigma>2 "VScalar b" "VScalar a'"]
       wf2 val_rv_law_scalar_eq[OF wf1', of b] val_rv_law_scalar_eq[OF _, of \<Sigma>2 a'] b_eq a'_eq s2'
  show ?thesis unfolding wf_state_def by simp
next
  case (SRV X)
  with shab obtain Y where b_eq: "b = SRV Y" by (cases b) simp_all
  from SRV rep have a'_eq: "a' = SRV (proj_inst (fresh_inst \<Sigma>2))"
    and s2': "\<Sigma>2' = \<Sigma>2(fresh_inst \<Sigma>2 \<mapsto> out_law \<Sigma>2 (SRV X))" by (simp_all add: Let_def)
  from SRV wfa roa have rvX: "is_rv X" and roX: "reads_only_rv (dom \<Sigma>2) X" by simp_all
  from b_eq wfb rob have rvY: "is_rv Y" and roY: "reads_only_rv (dom \<Sigma>1' - dom \<Sigma>1) Y" by simp_all
  from same_out SRV b_eq have same': "out_law \<Sigma>1' (SRV Y) = out_law \<Sigma>2 (SRV X)" by simp
  from replay_rv_obs_equiv_gen[OF wf1 wf2 eq wf1' ext1' rvX roX rvY roY same' nmem]
       b_eq a'_eq s2'
  show ?thesis by (simp add: Let_def)
qed

lemmas history_replay_scalar_val_law_gen = replay_scalar_obs_equiv_gen

theorem replay_scalar_prog_equiv:
  assumes wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and rvX: "is_rv X" and fin: "finite T" and Tsub: "T \<subseteq> dom \<Sigma>" and roX: "reads_only_rv T X"
    and inj: "inj_on \<pi> T" and disj: "\<pi> ` T \<subseteq> dom \<Sigma>' - dom \<Sigma>"
    and same_law: "\<forall>t \<in> T. \<Sigma>' (\<pi> t) = \<Sigma> t"
  shows "let s = fresh_inst \<Sigma> in
         denote_p (\<eta>(x \<mapsto> VScalar (SRV (replay_rv \<pi> X)))) \<Sigma>' p =
         denote_p (\<eta>(x \<mapsto> VScalar (SRV (proj_inst s)))) (\<Sigma>(s \<mapsto> out_law \<Sigma> (SRV X))) p"
    and "let s = fresh_inst \<Sigma> in
         eval_p (\<eta>(x \<mapsto> VScalar (SRV (replay_rv \<pi> X)))) \<Sigma>' p \<mu> \<longleftrightarrow>
         eval_p (\<eta>(x \<mapsto> VScalar (SRV (proj_inst s)))) (\<Sigma>(s \<mapsto> out_law \<Sigma> (SRV X))) p \<mu>"
proof -
  from replay_rv_obs_equiv[OF wf wf' ext rvX fin Tsub roX inj disj same_law, of x]
  have eq: "(\<eta>(x \<mapsto> VScalar (SRV (replay_rv \<pi> X))), \<Sigma>') \<approx>
            (\<eta>(x \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>)))), \<Sigma>(fresh_inst \<Sigma> \<mapsto> out_law \<Sigma> (SRV X)))"
    and w1: "wf_state (\<eta>(x \<mapsto> VScalar (SRV (replay_rv \<pi> X)))) \<Sigma>'"
    and w2: "wf_state (\<eta>(x \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>))))) (\<Sigma>(fresh_inst \<Sigma> \<mapsto> out_law \<Sigma> (SRV X)))"
    by (auto simp: Let_def)
  from A4_prog_abstraction[OF w1 w2 eq, of p]
  show "let s = fresh_inst \<Sigma> in
        denote_p (\<eta>(x \<mapsto> VScalar (SRV (replay_rv \<pi> X)))) \<Sigma>' p =
        denote_p (\<eta>(x \<mapsto> VScalar (SRV (proj_inst s)))) (\<Sigma>(s \<mapsto> out_law \<Sigma> (SRV X))) p"
    by (simp add: Let_def)
  then show "let s = fresh_inst \<Sigma> in
             eval_p (\<eta>(x \<mapsto> VScalar (SRV (replay_rv \<pi> X)))) \<Sigma>' p \<mu> \<longleftrightarrow>
             eval_p (\<eta>(x \<mapsto> VScalar (SRV (proj_inst s)))) (\<Sigma>(s \<mapsto> out_law \<Sigma> (SRV X))) p \<mu>"
    using A1_adequacy_p by (simp add: Let_def)
qed

lemmas history_replay_prog_equiv = replay_scalar_prog_equiv

section \<open>History Replay for \<open>E_Dist_Indep\<close>\<close>

text \<open>
  Soundness of replaying the independent re-preparation step (\<open>EDistIndep\<close>)
  by combining \<open>A3_dist_indep_step\<close> with scalar history replay.
\<close>

theorem replay_dist_indep_step:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 z = Some (VScalar (SRV X1))" and h2: "\<eta>2 z = Some (VScalar (SRV X2))"
    and wf2': "wf_table \<Sigma>2'" and ext2': "\<Sigma>2 \<sqsubseteq> \<Sigma>2'"
    and fin: "finite T" and Tsub: "T \<subseteq> dom \<Sigma>2" and roX2: "reads_only_rv T X2"
    and inj: "inj_on \<pi> T" and disj: "\<pi> ` T \<subseteq> dom \<Sigma>2' - dom \<Sigma>2"
    and same_law: "\<forall>t \<in> T. \<Sigma>2' (\<pi> t) = \<Sigma>2 t"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "let s1 = fresh_inst \<Sigma>1; \<Sigma>1' = \<Sigma>1(s1 \<mapsto> out_law \<Sigma>1 (SRV X1)) in
         (\<eta>1(\<zeta> \<mapsto> VScalar (SRV (proj_inst s1))), \<Sigma>1') \<approx>
         (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (replay_rv \<pi> X2))), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VScalar (SRV (proj_inst s1)))) \<Sigma>1' \<and>
         wf_state (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (replay_rv \<pi> X2)))) \<Sigma>2' \<and>
         \<Sigma>1 \<sqsubseteq> \<Sigma>1'"
proof -
  let ?s1 = "fresh_inst \<Sigma>1" and ?\<Sigma>1' = "\<Sigma>1(fresh_inst \<Sigma>1 \<mapsto> out_law \<Sigma>1 (SRV X1))"
  let ?s2 = "fresh_inst \<Sigma>2" and ?\<Sigma>2'' = "\<Sigma>2(fresh_inst \<Sigma>2 \<mapsto> out_law \<Sigma>2 (SRV X2))"
  from A3_dist_indep_step[OF wf1 wf2 eq h1 h2 nmem refl refl refl refl]
  have eq12: "(\<eta>1(\<zeta> \<mapsto> VScalar (SRV (proj_inst ?s1))), ?\<Sigma>1') \<approx>
              (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (proj_inst ?s2))), ?\<Sigma>2'')"
    and wf1': "wf_state (\<eta>1(\<zeta> \<mapsto> VScalar (SRV (proj_inst ?s1)))) ?\<Sigma>1'"
    and ext1: "\<Sigma>1 \<sqsubseteq> ?\<Sigma>1'" by blast+
  from wf2 h2 have rvX2: "is_rv X2" unfolding wf_state_def by fastforce
  from replay_rv_obs_equiv[OF wf2 wf2' ext2' rvX2 fin Tsub roX2 inj disj same_law, of \<zeta>]
  have eq23: "(\<eta>2(\<zeta> \<mapsto> VScalar (SRV (replay_rv \<pi> X2))), \<Sigma>2') \<approx>
              (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (proj_inst ?s2))), ?\<Sigma>2'')"
    and wf2'': "wf_state (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (replay_rv \<pi> X2)))) \<Sigma>2'"
    by (auto simp: Let_def)
  from eq12 eq23 have eq13: "(\<eta>1(\<zeta> \<mapsto> VScalar (SRV (proj_inst ?s1))), ?\<Sigma>1') \<approx>
                             (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (replay_rv \<pi> X2))), \<Sigma>2')"
    by (simp add: obs_equiv_def)
  with wf1' wf2'' ext1 show ?thesis by (simp add: Let_def)
qed

lemmas history_replay_dist_indep_step = replay_dist_indep_step

theorem replay_dist_indep:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and de1: "denote_e \<eta>1 \<Sigma>1 e = Some (VScalar (SRV X1), \<Sigma>1a)"
    and de2: "denote_e \<eta>2 \<Sigma>2 e = Some (VScalar (SRV X2), \<Sigma>2a)"
    and wf2': "wf_table \<Sigma>2'" and ext2': "\<Sigma>2a \<sqsubseteq> \<Sigma>2'"
    and fin: "finite T" and Tsub: "T \<subseteq> dom \<Sigma>2a" and roX2: "reads_only_rv T X2"
    and inj: "inj_on \<pi> T" and disj: "\<pi> ` T \<subseteq> dom \<Sigma>2' - dom \<Sigma>2a"
    and same_law: "\<forall>t \<in> T. \<Sigma>2' (\<pi> t) = \<Sigma>2a t"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "let s1 = fresh_inst \<Sigma>1a; \<Sigma>1' = \<Sigma>1a(s1 \<mapsto> out_law \<Sigma>1a (SRV X1));
             v1 = VScalar (SRV (proj_inst s1)) in
         denote_e \<eta>1 \<Sigma>1 (EDistIndep e) = Some (v1, \<Sigma>1') \<and>
         eval_e \<eta>1 \<Sigma>1 (EDistIndep e) v1 \<Sigma>1' \<and>
         (\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (replay_rv \<pi> X2))), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1' \<and>
         wf_state (\<eta>2(\<zeta> \<mapsto> VScalar (SRV (replay_rv \<pi> X2)))) \<Sigma>2' \<and>
         \<Sigma>1 \<sqsubseteq> \<Sigma>1'"
proof -
  from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
  from eq have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
  from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>0 where
    z0n: "\<zeta>0 \<notin> dom \<eta>1" and z0ne: "\<zeta>0 \<noteq> \<zeta>" by auto
  from A3_expr_abstraction(2)[OF wf1 wf2 eq de1 de2 z0n]
  have eq0: "(\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1)), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>0 \<mapsto> VScalar (SRV X2)), \<Sigma>2a)"
    and wfa1: "wf_state (\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1))) \<Sigma>1a"
    and wfa2: "wf_state (\<eta>2(\<zeta>0 \<mapsto> VScalar (SRV X2))) \<Sigma>2a"
    and ext1a: "\<Sigma>1 \<sqsubseteq> \<Sigma>1a" by blast+
  from nmem z0ne have zn1: "\<zeta> \<notin> dom (\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1)))" by simp
  have h1: "(\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1))) \<zeta>0 = Some (VScalar (SRV X1))" by simp
  have h2: "(\<eta>2(\<zeta>0 \<mapsto> VScalar (SRV X2))) \<zeta>0 = Some (VScalar (SRV X2))" by simp
  let ?s1 = "fresh_inst \<Sigma>1a" and ?\<Sigma>1' = "\<Sigma>1a(fresh_inst \<Sigma>1a \<mapsto> out_law \<Sigma>1a (SRV X1))"
  let ?v1 = "VScalar (SRV (proj_inst ?s1))"
  from replay_dist_indep_step[OF wfa1 wfa2 eq0 h1 h2 wf2' ext2' fin Tsub roX2 inj disj same_law zn1, unfolded Let_def]
  have eq1: "(\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1), \<zeta> \<mapsto> ?v1), ?\<Sigma>1') \<approx>
             (\<eta>2(\<zeta>0 \<mapsto> VScalar (SRV X2), \<zeta> \<mapsto> VScalar (SRV (replay_rv \<pi> X2))), \<Sigma>2')"
    and wfb1: "wf_state (\<eta>1(\<zeta>0 \<mapsto> VScalar (SRV X1), \<zeta> \<mapsto> ?v1)) ?\<Sigma>1'"
    and wfb2: "wf_state (\<eta>2(\<zeta>0 \<mapsto> VScalar (SRV X2), \<zeta> \<mapsto> VScalar (SRV (replay_rv \<pi> X2)))) \<Sigma>2'"
    and ext1b: "\<Sigma>1a \<sqsubseteq> ?\<Sigma>1'" by blast+
  from shape_env_eq_dom[OF sh_eq] z0n have z0n2: "\<zeta>0 \<notin> dom \<eta>2" by simp
  from obs_equiv_forget_fresh_upd[OF wfb1 wfb2 eq1 z0n z0n2 z0ne]
       table_ext_trans[OF ext1a ext1b] de1 A1_adequacy_e[of \<eta>1 \<Sigma>1 "EDistIndep e" ?v1 ?\<Sigma>1']
  show ?thesis by (simp add: Let_def)
qed

lemmas history_replay_dist_indep = replay_dist_indep

end
