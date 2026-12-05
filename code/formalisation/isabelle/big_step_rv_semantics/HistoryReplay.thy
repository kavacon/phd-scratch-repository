theory HistoryReplay
  imports Adequacy
begin

section \<open>History Replay for Scalar Re-preparation\<close>

definition replay_rv :: "(nat \<Rightarrow> nat) \<Rightarrow> (outcome \<Rightarrow> real_err) \<Rightarrow> outcome \<Rightarrow> real_err" where
  "replay_rv \<pi> X \<omega> = X (\<lambda>t. \<omega> (\<pi> t))"

fun replay_scalar :: "(nat \<Rightarrow> nat) \<Rightarrow> scalar_val \<Rightarrow> scalar_val" where
  "replay_scalar _ (SReal r) = SReal r"
| "replay_scalar \<pi> (SRV X) = SRV (replay_rv \<pi> X)"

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
         (case a of SReal _ \<Rightarrow> PiM {} (\<lambda>_. real_err_M) | SRV X \<Rightarrow> distr (out_law \<Sigma> (SRV X)) (PiM {0} (\<lambda>_. real_err_M)) (\<lambda>r. (\<lambda>_. undefined)(0 := r)))"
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

lemma history_replay_scalar_law_gen:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and wf1': "wf_table \<Sigma>1'" and ext1': "\<Sigma>1 \<sqsubseteq> \<Sigma>1'"
    and wfa: "wf_scalar a" and roa: "reads_only_scalar (dom \<Sigma>2) a"
    and wfb: "wf_scalar b" and rob: "reads_only_scalar (dom \<Sigma>1' - dom \<Sigma>1) b"
    and shab: "shape_scalar b = shape_scalar a"
    and same_out: "out_law \<Sigma>1' b = out_law \<Sigma>2 a"
    and rep: "reprep_scalar \<Sigma>2 a = (a', \<Sigma>2')"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "(\<eta>1(\<zeta> \<mapsto> VScalar b), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VScalar a'), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VScalar b)) \<Sigma>1' \<and>
         wf_state (\<eta>2(\<zeta> \<mapsto> VScalar a')) \<Sigma>2' \<and>
         \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
proof -
  from wf2 have wft2: "wf_table \<Sigma>2" unfolding wf_state_def by simp
  from E1_reprep_scalar[OF wft2 wfa roa rep]
  have wf2': "wf_table \<Sigma>2'" and ext2': "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" and wfa': "wf_scalar a'" by auto
  show ?thesis
  proof (cases a)
    case (SReal r)
    with shab rep have b_eq: "b = SReal r" and a'_eq: "a' = SReal r" and s2': "\<Sigma>2' = \<Sigma>2"
      by (cases b; simp)+
    from A2_new_instances[OF wf1 wf2 eq nmem wf1' wf2' ext1' ext2', of "VScalar b" "VScalar a'"]
         val_rv_law_scalar_eq[OF wf1', of b] val_rv_law_scalar_eq[OF wf2', of a'] b_eq a'_eq
    show ?thesis using ext2' by simp
  next
    case (SRV X)
    with shab obtain Y where b_eq: "b = SRV Y" by (cases b) simp_all
    let ?s = "fresh_inst \<Sigma>2" and ?\<mu> = "out_law \<Sigma>2 (SRV X)"
    from rep SRV have a'_eq: "a' = SRV (proj_inst ?s)" and s2': "\<Sigma>2' = \<Sigma>2(?s \<mapsto> ?\<mu>)" by (simp_all add: Let_def)
    from wft2 fresh_inst_notin_dom have fs: "?s \<notin> dom \<Sigma>2" unfolding wf_table_def by simp
    from is_err_law_out_law[OF wft2 wfa] SRV have err: "is_err_law ?\<mu>" by simp
    have ro_s0: "reads_only_scalar {?s} a'"
      by (auto simp: a'_eq reads_only_rv_def proj_inst_def dest: fun_cong[where x="?s"])
    have s_sub: "{?s} \<subseteq> dom \<Sigma>2' - dom \<Sigma>2" using s2' fs by auto
    from F1_enlarge_scalar[OF ro_s0 s_sub] have ro_s: "reads_only_scalar (dom \<Sigma>2' - dom \<Sigma>2) a'" .
    from same_out SRV b_eq have out_Y: "out_law \<Sigma>1' (SRV Y) = ?\<mu>" by simp
    have vrl: "val_rv_law \<Sigma>1' (VScalar b) = val_rv_law \<Sigma>2' (VScalar a')"
      using val_rv_law_scalar_eq[OF wf1' wfb] PiM_singleton_distr[OF err]
            val_rv_law_proj_inst[OF wft2 fs err] b_eq out_Y s2' a'_eq by simp
    have shv: "shape_val (VScalar b) = shape_val (VScalar a')"
      using b_eq a'_eq by simp
    from wfb rob have ok1: "wf_val (VScalar b) \<and> reads_only_val (dom \<Sigma>1' - dom \<Sigma>1) (VScalar b)" by simp
    from wfa' ro_s have ok2: "wf_val (VScalar a') \<and> reads_only_val (dom \<Sigma>2' - dom \<Sigma>2) (VScalar a')" by simp
    from A2_new_instances[OF wf1 wf2 eq nmem wf1' wf2' ext1' ext2', of "VScalar b" "VScalar a'"]
         shv ok1 ok2 vrl ext2'
    show ?thesis by simp
  qed
qed

lemma history_replay_scalar_law:
  assumes wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and wfa: "wf_scalar a" and roa: "reads_only_scalar (dom \<Sigma>) a"
    and wfb: "wf_scalar b" and rob: "reads_only_scalar (dom \<Sigma>' - dom \<Sigma>) b"
    and shab: "shape_scalar b = shape_scalar a"
    and same_out: "out_law \<Sigma>' b = out_law \<Sigma> a"
    and rep: "reprep_scalar \<Sigma> a = (a', \<Sigma>'')"
  shows "(\<eta>(x \<mapsto> VScalar b), \<Sigma>') \<approx> (\<eta>(x \<mapsto> VScalar a'), \<Sigma>'') \<and>
         wf_state (\<eta>(x \<mapsto> VScalar b)) \<Sigma>' \<and>
         wf_state (\<eta>(x \<mapsto> VScalar a')) \<Sigma>'' \<and>
         \<Sigma> \<sqsubseteq> \<Sigma>''"
proof -
  let ?\<eta>0 = "\<eta>(x := None)"
  have eq_self: "(\<eta>, \<Sigma>) \<approx> (\<eta>, \<Sigma>)" by (simp add: obs_equiv_def)
  from A2_forgetting[OF wf wf eq_self, of x]
  have wf0: "wf_state ?\<eta>0 \<Sigma>" by simp
  have eq0: "(?\<eta>0, \<Sigma>) \<approx> (?\<eta>0, \<Sigma>)" by (simp add: obs_equiv_def)
  have nm0: "x \<notin> dom ?\<eta>0" by simp
  have u1: "?\<eta>0(x \<mapsto> VScalar b) = \<eta>(x \<mapsto> VScalar b)" and u2: "?\<eta>0(x \<mapsto> VScalar a') = \<eta>(x \<mapsto> VScalar a')"
    by (intro HOL.ext; auto simp: fun_upd_def)+
  from history_replay_scalar_law_gen[OF wf0 wf0 eq0 wf' ext wfa roa wfb rob shab same_out rep nm0]
  show ?thesis unfolding u1 u2 .
qed

lemma history_replay_scalar:
  assumes wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and wfa: "wf_scalar a" and fin: "finite T" and Tsub: "T \<subseteq> dom \<Sigma>" and roa: "reads_only_scalar T a"
    and inj: "inj_on \<pi> T" and disj: "\<pi> ` T \<subseteq> dom \<Sigma>' - dom \<Sigma>"
    and same_law: "\<forall>t \<in> T. \<Sigma>' (\<pi> t) = \<Sigma> t"
    and rep: "reprep_scalar \<Sigma> a = (a', \<Sigma>'')"
  shows "(\<eta>(x \<mapsto> VScalar (replay_scalar \<pi> a)), \<Sigma>') \<approx> (\<eta>(x \<mapsto> VScalar a'), \<Sigma>'') \<and>
         wf_state (\<eta>(x \<mapsto> VScalar (replay_scalar \<pi> a))) \<Sigma>' \<and>
         wf_state (\<eta>(x \<mapsto> VScalar a')) \<Sigma>'' \<and>
         \<Sigma> \<sqsubseteq> \<Sigma>''"
proof -
  from wf have wft: "wf_table \<Sigma>" unfolding wf_state_def by simp
  from F1_enlarge_scalar[OF roa Tsub] have ro_dom: "reads_only_scalar (dom \<Sigma>) a" .
  have props: "wf_scalar (replay_scalar \<pi> a) \<and>
               reads_only_scalar (\<pi> ` T) (replay_scalar \<pi> a) \<and>
               out_law \<Sigma>' (replay_scalar \<pi> a) = out_law \<Sigma> a \<and>
               shape_scalar (replay_scalar \<pi> a) = shape_scalar a"
  proof (cases a)
    case (SReal r)
    then show ?thesis by simp
  next
    case (SRV X)
    with wfa roa have rv: "is_rv X" and roX: "reads_only_rv T X" by simp_all
    from replay_rv_wf[OF rv fin roX]
         replay_rv_marginal[OF wft wf' fin rv roX inj same_law] SRV
    show ?thesis by simp
  qed
  then have wfb: "wf_scalar (replay_scalar \<pi> a)"
    and rob_T: "reads_only_scalar (\<pi> ` T) (replay_scalar \<pi> a)"
    and same_out: "out_law \<Sigma>' (replay_scalar \<pi> a) = out_law \<Sigma> a"
    and shab: "shape_scalar (replay_scalar \<pi> a) = shape_scalar a" by blast+
  from F1_enlarge_scalar[OF rob_T disj] have rob: "reads_only_scalar (dom \<Sigma>' - dom \<Sigma>) (replay_scalar \<pi> a)" .
  from history_replay_scalar_law[OF wf wf' ext wfa ro_dom wfb rob shab same_out rep]
  show ?thesis .
qed

theorem history_replay_prog_equiv:
  assumes wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and wfa: "wf_scalar a" and fin: "finite T" and Tsub: "T \<subseteq> dom \<Sigma>" and roa: "reads_only_scalar T a"
    and inj: "inj_on \<pi> T" and disj: "\<pi> ` T \<subseteq> dom \<Sigma>' - dom \<Sigma>"
    and same_law: "\<forall>t \<in> T. \<Sigma>' (\<pi> t) = \<Sigma> t"
    and rep: "reprep_scalar \<Sigma> a = (a', \<Sigma>'')"
  shows "denote_p (\<eta>(x \<mapsto> VScalar (replay_scalar \<pi> a))) \<Sigma>' p =
         denote_p (\<eta>(x \<mapsto> VScalar a')) \<Sigma>'' p"
    and "eval_p (\<eta>(x \<mapsto> VScalar (replay_scalar \<pi> a))) \<Sigma>' p \<mu> \<longleftrightarrow>
         eval_p (\<eta>(x \<mapsto> VScalar a')) \<Sigma>'' p \<mu>"
proof -
  from history_replay_scalar[OF wf wf' ext wfa fin Tsub roa inj disj same_law rep]
  have eq: "(\<eta>(x \<mapsto> VScalar (replay_scalar \<pi> a)), \<Sigma>') \<approx> (\<eta>(x \<mapsto> VScalar a'), \<Sigma>'')"
    and w1: "wf_state (\<eta>(x \<mapsto> VScalar (replay_scalar \<pi> a))) \<Sigma>'"
    and w2: "wf_state (\<eta>(x \<mapsto> VScalar a')) \<Sigma>''" by blast+
  from A4_prog_abstraction[OF w1 w2 eq, of p]
  show "denote_p (\<eta>(x \<mapsto> VScalar (replay_scalar \<pi> a))) \<Sigma>' p =
        denote_p (\<eta>(x \<mapsto> VScalar a')) \<Sigma>'' p" .
  then show "eval_p (\<eta>(x \<mapsto> VScalar (replay_scalar \<pi> a))) \<Sigma>' p \<mu> \<longleftrightarrow>
             eval_p (\<eta>(x \<mapsto> VScalar a')) \<Sigma>'' p \<mu>"
    using A1_adequacy_p by simp
qed

section \<open>History Replay for Vector Re-preparation (\<open>reprep_vec\<close>)\<close>

definition restrict_table :: "law_table \<Rightarrow> nat set \<Rightarrow> law_table" where
  "restrict_table \<Sigma> S s = (if s \<in> S then \<Sigma> s else None)"

lemma restrict_table_dom[simp]:
  "dom (restrict_table \<Sigma> S) = dom \<Sigma> \<inter> S"
  by (auto simp: restrict_table_def dom_def)

lemma wf_table_restrict:
  assumes "wf_table \<Sigma>"
  shows "wf_table (restrict_table \<Sigma> S)"
proof -
  from assms have fin: "finite (dom \<Sigma>)" and laws: "\<forall>s \<mu>. \<Sigma> s = Some \<mu> \<longrightarrow> is_err_law \<mu>"
    unfolding wf_table_def by simp_all
  have sub: "dom (restrict_table \<Sigma> S) \<subseteq> dom \<Sigma>" by auto
  from finite_subset[OF sub fin] laws
  show ?thesis by (auto simp: wf_table_def restrict_table_def split: if_splits)
qed

lemma restrict_table_ext_super:
  "\<Sigma>1 \<sqsubseteq> \<Sigma>2 \<Longrightarrow> dom \<Sigma>1 \<subseteq> S \<Longrightarrow> \<Sigma>1 \<sqsubseteq> restrict_table \<Sigma>2 S"
  by (auto simp: table_ext_def map_le_def restrict_table_def)

lemma restrict_table_sub:
  "restrict_table \<Sigma> S \<sqsubseteq> \<Sigma>"
  by (auto simp: table_ext_def map_le_def restrict_table_def)

lemma ext_out_law_scalar:
  assumes "wf_table \<Sigma>" "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'" "wf_scalar a" "reads_only_scalar (dom \<Sigma>) a"
  shows "out_law \<Sigma>' a = out_law \<Sigma> a"
proof (cases a)
  case (SReal r) thus ?thesis by simp
next
  case (SRV X)
  with assms(4,5) have rv: "is_rv X" and ro: "reads_only_rv (dom \<Sigma>) X" by simp_all
  from F2_ext_out_law[OF assms(1-3) rv ro] SRV show ?thesis by simp
qed

lemma reprep_vec_obs_equiv_gen:
  "cs \<noteq> [] \<Longrightarrow>
   wf_state \<eta>1 \<Sigma>1 \<Longrightarrow> wf_state \<eta>2 \<Sigma>2 \<Longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<Longrightarrow>
   wf_table \<Sigma>1' \<Longrightarrow> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<Longrightarrow>
   length cs' = length cs \<Longrightarrow> length Bs = length cs \<Longrightarrow>
   (\<forall>i < length cs. wf_scalar (cs ! i) \<and> reads_only_scalar (dom \<Sigma>2) (cs ! i)) \<Longrightarrow>
   (\<forall>i < length cs. wf_scalar (cs' ! i) \<and> reads_only_scalar (Bs ! i) (cs' ! i) \<and>
                    Bs ! i \<subseteq> dom \<Sigma>1' - dom \<Sigma>1 \<and>
                    shape_scalar (cs' ! i) = shape_scalar (cs ! i) \<and>
                    out_law \<Sigma>1' (cs' ! i) = out_law \<Sigma>2 (cs ! i)) \<Longrightarrow>
   (\<forall>i j. i < length cs \<longrightarrow> j < length cs \<longrightarrow> i \<noteq> j \<longrightarrow> Bs ! i \<inter> Bs ! j = {}) \<Longrightarrow>
   reprep_vec \<Sigma>2 cs = (cs_rep, \<Sigma>2') \<Longrightarrow>
   \<zeta> \<notin> dom \<eta>1 \<Longrightarrow>
   (\<eta>1(\<zeta> \<mapsto> VVec cs'), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec cs_rep), \<Sigma>2') \<and>
   wf_state (\<eta>1(\<zeta> \<mapsto> VVec cs')) \<Sigma>1' \<and>
   wf_state (\<eta>2(\<zeta> \<mapsto> VVec cs_rep)) \<Sigma>2' \<and>
   \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
proof (induction cs arbitrary: \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 \<Sigma>1' cs' Bs cs_rep \<Sigma>2' \<zeta>)
  case Nil
  then show ?case by simp
next
  case (Cons c cst)
  from Cons.prems(7) obtain c' cst' where cs'_eq: "cs' = c' # cst'" by (cases cs') auto
  from Cons.prems(8) obtain B Bt where Bs_eq: "Bs = B # Bt" by (cases Bs) auto
  obtain c_rep \<Sigma>2a where r1: "reprep_scalar \<Sigma>2 c = (c_rep, \<Sigma>2a)" by (cases "reprep_scalar \<Sigma>2 c") auto
  obtain cst_rep \<Sigma>2b where r2: "reprep_vec \<Sigma>2a cst = (cst_rep, \<Sigma>2b)" by (cases "reprep_vec \<Sigma>2a cst") auto
  from Cons.prems(12) r1 r2 have rep_eq: "cs_rep = c_rep # cst_rep" and s2b: "\<Sigma>2' = \<Sigma>2b" by simp_all
  from Cons.prems(9)[rule_format, of 0]
  have wfc: "wf_scalar c" and roc: "reads_only_scalar (dom \<Sigma>2) c" by simp_all
  from Cons.prems(10)[rule_format, of 0] cs'_eq Bs_eq
  have wfc': "wf_scalar c'" and roc'_B: "reads_only_scalar B c'"
    and B_sub: "B \<subseteq> dom \<Sigma>1' - dom \<Sigma>1" and shc: "shape_scalar c' = shape_scalar c"
    and out_c: "out_law \<Sigma>1' c' = out_law \<Sigma>2 c" by simp_all
  from Cons.prems(2) have wf1t: "wf_table \<Sigma>1" and fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp_all
  from Cons.prems(3) have wf2t: "wf_table \<Sigma>2" unfolding wf_state_def by simp
  from Cons.prems(4) have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
  show ?case
  proof (cases "cst = []")
    case True
    with Cons.prems(7,8) cs'_eq Bs_eq r2 s2b rep_eq
    have cst'e: "cst' = []" and cstre: "cst_rep = []" and s2ae: "\<Sigma>2' = \<Sigma>2a" by auto
    from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>0 where
      z0n: "\<zeta>0 \<notin> dom \<eta>1" and z0ne: "\<zeta>0 \<noteq> \<zeta>" by auto
    from F1_enlarge_scalar[OF roc'_B B_sub] have roc': "reads_only_scalar (dom \<Sigma>1' - dom \<Sigma>1) c'" .
    from history_replay_scalar_law_gen[OF Cons.prems(2,3,4,5,6) wfc roc wfc' roc' shc out_c r1 z0n]
    have eq1: "(\<eta>1(\<zeta>0 \<mapsto> VScalar c'), \<Sigma>1') \<approx> (\<eta>2(\<zeta>0 \<mapsto> VScalar c_rep), \<Sigma>2a)"
      and wfa1: "wf_state (\<eta>1(\<zeta>0 \<mapsto> VScalar c')) \<Sigma>1'"
      and wfa2: "wf_state (\<eta>2(\<zeta>0 \<mapsto> VScalar c_rep)) \<Sigma>2a"
      and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" by blast+
    from Cons.prems(13) z0ne have zn1: "\<zeta> \<notin> dom (\<eta>1(\<zeta>0 \<mapsto> VScalar c'))" by simp
    have h1: "(\<eta>1(\<zeta>0 \<mapsto> VScalar c')) \<zeta>0 = Some (VScalar c')" by simp
    have h2: "(\<eta>2(\<zeta>0 \<mapsto> VScalar c_rep)) \<zeta>0 = Some (VScalar c_rep)" by simp
    from A2_singleton_vec[OF wfa1 wfa2 eq1 h1 h2 zn1]
    have eq2: "(\<eta>1(\<zeta>0 \<mapsto> VScalar c', \<zeta> \<mapsto> VVec [c']), \<Sigma>1') \<approx> (\<eta>2(\<zeta>0 \<mapsto> VScalar c_rep, \<zeta> \<mapsto> VVec [c_rep]), \<Sigma>2a)"
      and wfb1: "wf_state (\<eta>1(\<zeta>0 \<mapsto> VScalar c', \<zeta> \<mapsto> VVec [c'])) \<Sigma>1'"
      and wfb2: "wf_state (\<eta>2(\<zeta>0 \<mapsto> VScalar c_rep, \<zeta> \<mapsto> VVec [c_rep])) \<Sigma>2a" by blast+
    from sh_eq_dom[OF sh_eq] z0n have z0n1: "\<eta>1 \<zeta>0 = None" and z0n2: "\<eta>2 \<zeta>0 = None" by (auto simp: domIff)
    have u1: "((\<eta>1(\<zeta>0 \<mapsto> VScalar c', \<zeta> \<mapsto> VVec [c']))(\<zeta>0 := None)) = \<eta>1(\<zeta> \<mapsto> VVec [c'])"
      using z0n1 z0ne by (intro HOL.ext) (auto simp: fun_upd_def)
    have u2: "((\<eta>2(\<zeta>0 \<mapsto> VScalar c_rep, \<zeta> \<mapsto> VVec [c_rep]))(\<zeta>0 := None)) = \<eta>2(\<zeta> \<mapsto> VVec [c_rep])"
      using z0n2 z0ne by (intro HOL.ext) (auto simp: fun_upd_def)
    have cs's: "cs' = [c']" and reps: "cs_rep = [c_rep]" using cs'_eq cst'e rep_eq cstre by simp_all
    from A2_forgetting[OF wfb1 wfb2 eq2, of \<zeta>0, unfolded u1 u2] ext2a
    have res: "(\<eta>1(\<zeta> \<mapsto> VVec [c']), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec [c_rep]), \<Sigma>2a) \<and>
               wf_state (\<eta>1(\<zeta> \<mapsto> VVec [c'])) \<Sigma>1' \<and>
               wf_state (\<eta>2(\<zeta> \<mapsto> VVec [c_rep])) \<Sigma>2a \<and>
               \<Sigma>2 \<sqsubseteq> \<Sigma>2a" by blast
    from res[folded cs's reps s2ae] show ?thesis .
  next
    case False
    let ?\<Sigma>1a = "restrict_table \<Sigma>1' (dom \<Sigma>1 \<union> B)"
    have wf1a: "wf_table ?\<Sigma>1a" by (rule wf_table_restrict[OF Cons.prems(5)])
    have ext1a: "\<Sigma>1 \<sqsubseteq> ?\<Sigma>1a" by (rule restrict_table_ext_super[OF Cons.prems(6)]) blast
    have ext1b: "?\<Sigma>1a \<sqsubseteq> \<Sigma>1'" by (rule restrict_table_sub)
    have B_sub_a: "B \<subseteq> dom ?\<Sigma>1a - dom \<Sigma>1" using B_sub by auto
    have B_sub_da: "B \<subseteq> dom ?\<Sigma>1a" using B_sub_a by blast
    from F1_enlarge_scalar[OF roc'_B B_sub_a] have roc'_a: "reads_only_scalar (dom ?\<Sigma>1a - dom \<Sigma>1) c'" .
    from F1_enlarge_scalar[OF roc'_B B_sub_da] have roc'_da: "reads_only_scalar (dom ?\<Sigma>1a) c'" .
    have out_ca: "out_law ?\<Sigma>1a c' = out_law \<Sigma>2 c"
      using ext_out_law_scalar[OF wf1a Cons.prems(5) ext1b wfc' roc'_da] out_c by simp
    from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>1 where
      z1n: "\<zeta>1 \<notin> dom \<eta>1" and z1z: "\<zeta>1 \<noteq> \<zeta>" by auto
    from ex_fresh_vname[of "{\<zeta>, \<zeta>1} \<union> dom \<eta>1"] fin1 obtain \<zeta>2 where
      z2n: "\<zeta>2 \<notin> dom \<eta>1" and z2z: "\<zeta>2 \<noteq> \<zeta>" and z21: "\<zeta>2 \<noteq> \<zeta>1" by auto
    from history_replay_scalar_law_gen[OF Cons.prems(2,3,4) wf1a ext1a wfc roc wfc' roc'_a shc out_ca r1 z1n]
    have eq1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c'), ?\<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep), \<Sigma>2a)"
      and wf1_1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c')) ?\<Sigma>1a"
      and wf2_1: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep)) \<Sigma>2a"
      and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" by blast+
    from wf2_1 have wf2at: "wf_table \<Sigma>2a" unfolding wf_state_def by simp
    from Cons.prems(7,8) cs'_eq Bs_eq have lcst: "length cst' = length cst" and lBt: "length Bt = length cst" by simp_all
    have ih_a: "\<forall>j < length cst. wf_scalar (cst ! j) \<and> reads_only_scalar (dom \<Sigma>2a) (cst ! j)"
    proof (intro allI impI)
      fix j assume j: "j < length cst"
      from Cons.prems(9)[rule_format, of "Suc j"] j
      have wf_j: "wf_scalar (cst ! j)" and ro_j: "reads_only_scalar (dom \<Sigma>2) (cst ! j)" by simp_all
      from F1_enlarge_scalar[OF ro_j table_ext_dom[OF ext2a]] wf_j
      show "wf_scalar (cst ! j) \<and> reads_only_scalar (dom \<Sigma>2a) (cst ! j)" by simp
    qed
    have ih_b: "\<forall>j < length cst. wf_scalar (cst' ! j) \<and> reads_only_scalar (Bt ! j) (cst' ! j) \<and>
                                 Bt ! j \<subseteq> dom \<Sigma>1' - dom ?\<Sigma>1a \<and>
                                 shape_scalar (cst' ! j) = shape_scalar (cst ! j) \<and>
                                 out_law \<Sigma>1' (cst' ! j) = out_law \<Sigma>2a (cst ! j)"
    proof (intro allI impI)
      fix j assume j: "j < length cst"
      from Cons.prems(10)[rule_format, of "Suc j"] j cs'_eq Bs_eq
      have wfj': "wf_scalar (cst' ! j)" and roj': "reads_only_scalar (Bt ! j) (cst' ! j)"
        and sub_j: "Bt ! j \<subseteq> dom \<Sigma>1' - dom \<Sigma>1" and sh_j: "shape_scalar (cst' ! j) = shape_scalar (cst ! j)"
        and out_j: "out_law \<Sigma>1' (cst' ! j) = out_law \<Sigma>2 (cst ! j)" by simp_all
      from Cons.prems(11)[rule_format, of "Suc j" 0] Bs_eq j have disj_j: "Bt ! j \<inter> B = {}" by simp
      have sub_ja: "Bt ! j \<subseteq> dom \<Sigma>1' - dom ?\<Sigma>1a" using sub_j disj_j by auto
      from Cons.prems(9)[rule_format, of "Suc j"] j
      have wfj: "wf_scalar (cst ! j)" and roj: "reads_only_scalar (dom \<Sigma>2) (cst ! j)" by simp_all
      from ext_out_law_scalar[OF wf2t wf2at ext2a wfj roj] out_j
      have out_ja: "out_law \<Sigma>1' (cst' ! j) = out_law \<Sigma>2a (cst ! j)" by simp
      from wfj' roj' sub_ja sh_j out_ja
      show "wf_scalar (cst' ! j) \<and> reads_only_scalar (Bt ! j) (cst' ! j) \<and>
            Bt ! j \<subseteq> dom \<Sigma>1' - dom ?\<Sigma>1a \<and>
            shape_scalar (cst' ! j) = shape_scalar (cst ! j) \<and>
            out_law \<Sigma>1' (cst' ! j) = out_law \<Sigma>2a (cst ! j)" by blast
    qed
    have ih_disj: "\<forall>i j. i < length cst \<longrightarrow> j < length cst \<longrightarrow> i \<noteq> j \<longrightarrow> Bt ! i \<inter> Bt ! j = {}"
    proof (intro allI impI)
      fix i j assume "i < length cst" "j < length cst" "i \<noteq> j"
      with Cons.prems(11)[rule_format, of "Suc i" "Suc j"] Bs_eq
      show "Bt ! i \<inter> Bt ! j = {}" by simp
    qed
    from z2n z21 have z2n1: "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar c'))" by simp
    from Cons.IH[OF False wf1_1 wf2_1 eq1 Cons.prems(5) ext1b lcst lBt ih_a ih_b ih_disj r2 z2n1]
    have eq2: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst'), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep), \<Sigma>2b)"
      and wf1_2: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst')) \<Sigma>1'"
      and wf2_2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep)) \<Sigma>2b"
      and ext2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2b" by blast+
    from Cons.prems(13) z1z z2z have zn2: "\<zeta> \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst'))" by simp
    have ha1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst')) \<zeta>1 = Some (VScalar c')" using z21 by auto
    have ha2: "(\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep)) \<zeta>1 = Some (VScalar c_rep)" using z21 by auto
    have hv1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst')) \<zeta>2 = Some (VVec cst')" by simp
    have hv2: "(\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep)) \<zeta>2 = Some (VVec cst_rep)" by simp
    from A2_cons_vec[OF wf1_2 wf2_2 eq2 ha1 ha2 hv1 hv2 zn2]
    have eq3: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst', \<zeta> \<mapsto> VVec (c' # cst')), \<Sigma>1') \<approx>
               (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep, \<zeta> \<mapsto> VVec (c_rep # cst_rep)), \<Sigma>2b)"
      and wf1_3: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst', \<zeta> \<mapsto> VVec (c' # cst'))) \<Sigma>1'"
      and wf2_3: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep, \<zeta> \<mapsto> VVec (c_rep # cst_rep))) \<Sigma>2b" by blast+
    from A2_forgetting[OF wf1_3 wf2_3 eq3, of \<zeta>2]
    have eq4: "((\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst', \<zeta> \<mapsto> VVec (c' # cst')))(\<zeta>2 := None), \<Sigma>1') \<approx>
               ((\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep, \<zeta> \<mapsto> VVec (c_rep # cst_rep)))(\<zeta>2 := None), \<Sigma>2b)"
      and wf1_4: "wf_state ((\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst', \<zeta> \<mapsto> VVec (c' # cst')))(\<zeta>2 := None)) \<Sigma>1'"
      and wf2_4: "wf_state ((\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep, \<zeta> \<mapsto> VVec (c_rep # cst_rep)))(\<zeta>2 := None)) \<Sigma>2b" by blast+
    from sh_eq_dom[OF sh_eq] z1n z2n
    have z1n1: "\<eta>1 \<zeta>1 = None" and z2n1: "\<eta>1 \<zeta>2 = None" and z1n2: "\<eta>2 \<zeta>1 = None" and z2n2: "\<eta>2 \<zeta>2 = None"
      by (auto simp: domIff)
    have u1f: "(((\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst', \<zeta> \<mapsto> VVec (c' # cst')))(\<zeta>2 := None))(\<zeta>1 := None)) =
               \<eta>1(\<zeta> \<mapsto> VVec (c' # cst'))"
      using z1n1 z2n1 z1z z2z z21 by (intro HOL.ext) (auto simp: fun_upd_def)
    have u2f: "(((\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep, \<zeta> \<mapsto> VVec (c_rep # cst_rep)))(\<zeta>2 := None))(\<zeta>1 := None)) =
               \<eta>2(\<zeta> \<mapsto> VVec (c_rep # cst_rep))"
      using z1n2 z2n2 z1z z2z z21 by (intro HOL.ext) (auto simp: fun_upd_def)
    from A2_forgetting[OF wf1_4 wf2_4 eq4, of \<zeta>1, unfolded u1f u2f]
         table_ext_trans[OF ext2a ext2b]
    have res: "(\<eta>1(\<zeta> \<mapsto> VVec (c' # cst')), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec (c_rep # cst_rep)), \<Sigma>2b) \<and>
               wf_state (\<eta>1(\<zeta> \<mapsto> VVec (c' # cst'))) \<Sigma>1' \<and>
               wf_state (\<eta>2(\<zeta> \<mapsto> VVec (c_rep # cst_rep))) \<Sigma>2b \<and>
               \<Sigma>2 \<sqsubseteq> \<Sigma>2b" by blast
    from res[folded cs'_eq rep_eq s2b] show ?thesis .
  qed
qed

lemma reprep_vec_obs_equiv:
  assumes ne: "cs \<noteq> []" and wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and len1: "length cs' = length cs" and len2: "length Bs = length cs"
    and ok_cs: "\<forall>i < length cs. wf_scalar (cs ! i) \<and> reads_only_scalar (dom \<Sigma>) (cs ! i)"
    and ok_cs': "\<forall>i < length cs. wf_scalar (cs' ! i) \<and> reads_only_scalar (Bs ! i) (cs' ! i) \<and>
                                  Bs ! i \<subseteq> dom \<Sigma>' - dom \<Sigma> \<and>
                                  shape_scalar (cs' ! i) = shape_scalar (cs ! i) \<and>
                                  out_law \<Sigma>' (cs' ! i) = out_law \<Sigma> (cs ! i)"
    and disj: "\<forall>i j. i < length cs \<longrightarrow> j < length cs \<longrightarrow> i \<noteq> j \<longrightarrow> Bs ! i \<inter> Bs ! j = {}"
    and rep: "reprep_vec \<Sigma> cs = (cs_rep, \<Sigma>'')"
  shows "(\<eta>(x \<mapsto> VVec cs'), \<Sigma>') \<approx> (\<eta>(x \<mapsto> VVec cs_rep), \<Sigma>'') \<and>
         wf_state (\<eta>(x \<mapsto> VVec cs')) \<Sigma>' \<and>
         wf_state (\<eta>(x \<mapsto> VVec cs_rep)) \<Sigma>'' \<and>
         \<Sigma> \<sqsubseteq> \<Sigma>''"
proof -
  let ?\<eta>0 = "\<eta>(x := None)"
  have eq_self: "(\<eta>, \<Sigma>) \<approx> (\<eta>, \<Sigma>)" by (simp add: obs_equiv_def)
  from A2_forgetting[OF wf wf eq_self, of x] have wf0: "wf_state ?\<eta>0 \<Sigma>" by simp
  have eq0: "(?\<eta>0, \<Sigma>) \<approx> (?\<eta>0, \<Sigma>)" by (simp add: obs_equiv_def)
  have nm0: "x \<notin> dom ?\<eta>0" by simp
  have u1: "?\<eta>0(x \<mapsto> VVec cs') = \<eta>(x \<mapsto> VVec cs')" and u2: "?\<eta>0(x \<mapsto> VVec cs_rep) = \<eta>(x \<mapsto> VVec cs_rep)"
    by (intro HOL.ext; auto simp: fun_upd_def)+
  from reprep_vec_obs_equiv_gen[OF ne wf0 wf0 eq0 wf' ext len1 len2 ok_cs ok_cs' disj rep nm0]
  show ?thesis unfolding u1 u2 .
qed

lemma history_replay_vec:
  assumes ne: "cs \<noteq> []" and wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and lenT: "length Ts = length cs" and lenP: "length \<pi>s = length cs"
    and elem_ok: "\<forall>i < length cs. wf_scalar (cs ! i) \<and> finite (Ts ! i) \<and> Ts ! i \<subseteq> dom \<Sigma> \<and>
                                   reads_only_scalar (Ts ! i) (cs ! i) \<and> inj_on (\<pi>s ! i) (Ts ! i) \<and>
                                   (\<pi>s ! i) ` (Ts ! i) \<subseteq> dom \<Sigma>' - dom \<Sigma> \<and>
                                   (\<forall>t \<in> Ts ! i. \<Sigma>' ((\<pi>s ! i) t) = \<Sigma> t)"
    and disj: "\<forall>i j. i < length cs \<longrightarrow> j < length cs \<longrightarrow> i \<noteq> j \<longrightarrow>
                     (\<pi>s ! i) ` (Ts ! i) \<inter> (\<pi>s ! j) ` (Ts ! j) = {}"
    and rep: "reprep_vec \<Sigma> cs = (cs_rep, \<Sigma>'')"
  shows "(\<eta>(x \<mapsto> VVec (map (\<lambda>i. replay_scalar (\<pi>s ! i) (cs ! i)) [0..<length cs])), \<Sigma>') \<approx>
         (\<eta>(x \<mapsto> VVec cs_rep), \<Sigma>'') \<and>
         wf_state (\<eta>(x \<mapsto> VVec (map (\<lambda>i. replay_scalar (\<pi>s ! i) (cs ! i)) [0..<length cs]))) \<Sigma>' \<and>
         wf_state (\<eta>(x \<mapsto> VVec cs_rep)) \<Sigma>'' \<and>
         \<Sigma> \<sqsubseteq> \<Sigma>''"
proof -
  let ?cs' = "map (\<lambda>i. replay_scalar (\<pi>s ! i) (cs ! i)) [0..<length cs]"
  let ?Bs = "map (\<lambda>i. (\<pi>s ! i) ` (Ts ! i)) [0..<length cs]"
  from wf have wft: "wf_table \<Sigma>" unfolding wf_state_def by simp
  have ok_cs: "\<forall>i < length cs. wf_scalar (cs ! i) \<and> reads_only_scalar (dom \<Sigma>) (cs ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length cs"
    with elem_ok have "wf_scalar (cs ! i)" "reads_only_scalar (Ts ! i) (cs ! i)" "Ts ! i \<subseteq> dom \<Sigma>" by blast+
    then show "wf_scalar (cs ! i) \<and> reads_only_scalar (dom \<Sigma>) (cs ! i)"
      by (auto intro: F1_enlarge_scalar)
  qed
  have ok_cs': "\<forall>i < length cs. wf_scalar (?cs' ! i) \<and> reads_only_scalar (?Bs ! i) (?cs' ! i) \<and>
                                ?Bs ! i \<subseteq> dom \<Sigma>' - dom \<Sigma> \<and>
                                shape_scalar (?cs' ! i) = shape_scalar (cs ! i) \<and>
                                out_law \<Sigma>' (?cs' ! i) = out_law \<Sigma> (cs ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length cs"
    with elem_ok have wfi: "wf_scalar (cs ! i)" and fini: "finite (Ts ! i)"
      and roi: "reads_only_scalar (Ts ! i) (cs ! i)" and inji: "inj_on (\<pi>s ! i) (Ts ! i)"
      and disji: "(\<pi>s ! i) ` (Ts ! i) \<subseteq> dom \<Sigma>' - dom \<Sigma>"
      and samei: "\<forall>t \<in> Ts ! i. \<Sigma>' ((\<pi>s ! i) t) = \<Sigma> t" by blast+
    have "wf_scalar (replay_scalar (\<pi>s ! i) (cs ! i)) \<and>
          reads_only_scalar ((\<pi>s ! i) ` (Ts ! i)) (replay_scalar (\<pi>s ! i) (cs ! i)) \<and>
          shape_scalar (replay_scalar (\<pi>s ! i) (cs ! i)) = shape_scalar (cs ! i) \<and>
          out_law \<Sigma>' (replay_scalar (\<pi>s ! i) (cs ! i)) = out_law \<Sigma> (cs ! i)"
    proof (cases "cs ! i")
      case (SReal r) thus ?thesis by simp
    next
      case (SRV X)
      with wfi roi have rv: "is_rv X" and roX: "reads_only_rv (Ts ! i) X" by simp_all
      from replay_rv_wf[OF rv fini roX] replay_rv_marginal[OF wft wf' fini rv roX inji samei] SRV
      show ?thesis by simp
    qed
    with i disji show "wf_scalar (?cs' ! i) \<and> reads_only_scalar (?Bs ! i) (?cs' ! i) \<and>
                       ?Bs ! i \<subseteq> dom \<Sigma>' - dom \<Sigma> \<and>
                       shape_scalar (?cs' ! i) = shape_scalar (cs ! i) \<and>
                       out_law \<Sigma>' (?cs' ! i) = out_law \<Sigma> (cs ! i)" by simp
  qed
  have disj': "\<forall>i j. i < length cs \<longrightarrow> j < length cs \<longrightarrow> i \<noteq> j \<longrightarrow> ?Bs ! i \<inter> ?Bs ! j = {}"
    using disj lenT by simp
  have l1: "length ?cs' = length cs" and l2: "length ?Bs = length cs" by simp_all
  from reprep_vec_obs_equiv[OF ne wf wf' ext l1 l2 ok_cs ok_cs' disj' rep]
  show ?thesis .
qed

theorem history_replay_vec_prog_equiv:
  assumes ne: "cs \<noteq> []" and wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and lenT: "length Ts = length cs" and lenP: "length \<pi>s = length cs"
    and elem_ok: "\<forall>i < length cs. wf_scalar (cs ! i) \<and> finite (Ts ! i) \<and> Ts ! i \<subseteq> dom \<Sigma> \<and>
                                   reads_only_scalar (Ts ! i) (cs ! i) \<and> inj_on (\<pi>s ! i) (Ts ! i) \<and>
                                   (\<pi>s ! i) ` (Ts ! i) \<subseteq> dom \<Sigma>' - dom \<Sigma> \<and>
                                   (\<forall>t \<in> Ts ! i. \<Sigma>' ((\<pi>s ! i) t) = \<Sigma> t)"
    and disj: "\<forall>i j. i < length cs \<longrightarrow> j < length cs \<longrightarrow> i \<noteq> j \<longrightarrow>
                     (\<pi>s ! i) ` (Ts ! i) \<inter> (\<pi>s ! j) ` (Ts ! j) = {}"
    and rep: "reprep_vec \<Sigma> cs = (cs_rep, \<Sigma>'')"
  shows "denote_p (\<eta>(x \<mapsto> VVec (map (\<lambda>i. replay_scalar (\<pi>s ! i) (cs ! i)) [0..<length cs]))) \<Sigma>' p =
         denote_p (\<eta>(x \<mapsto> VVec cs_rep)) \<Sigma>'' p"
    and "eval_p (\<eta>(x \<mapsto> VVec (map (\<lambda>i. replay_scalar (\<pi>s ! i) (cs ! i)) [0..<length cs]))) \<Sigma>' p \<mu> \<longleftrightarrow>
         eval_p (\<eta>(x \<mapsto> VVec cs_rep)) \<Sigma>'' p \<mu>"
proof -
  from history_replay_vec[OF ne wf wf' ext lenT lenP elem_ok disj rep]
  have eq: "(\<eta>(x \<mapsto> VVec (map (\<lambda>i. replay_scalar (\<pi>s ! i) (cs ! i)) [0..<length cs])), \<Sigma>') \<approx>
            (\<eta>(x \<mapsto> VVec cs_rep), \<Sigma>'')"
    and w1: "wf_state (\<eta>(x \<mapsto> VVec (map (\<lambda>i. replay_scalar (\<pi>s ! i) (cs ! i)) [0..<length cs]))) \<Sigma>'"
    and w2: "wf_state (\<eta>(x \<mapsto> VVec cs_rep)) \<Sigma>''" by blast+
  from A4_prog_abstraction[OF w1 w2 eq, of p]
  show "denote_p (\<eta>(x \<mapsto> VVec (map (\<lambda>i. replay_scalar (\<pi>s ! i) (cs ! i)) [0..<length cs]))) \<Sigma>' p =
        denote_p (\<eta>(x \<mapsto> VVec cs_rep)) \<Sigma>'' p" .
  then show "eval_p (\<eta>(x \<mapsto> VVec (map (\<lambda>i. replay_scalar (\<pi>s ! i) (cs ! i)) [0..<length cs]))) \<Sigma>' p \<mu> \<longleftrightarrow>
             eval_p (\<eta>(x \<mapsto> VVec cs_rep)) \<Sigma>'' p \<mu>"
    using A1_adequacy_p by simp
qed

end
