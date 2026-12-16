theory VectorHistoryReplay
  imports HistoryReplay
begin

text \<open>
  Componentwise history replay for vector re-preparation.

  This theory defines componentwise fresh instance allocation for scalar lists
  (\<open>fresh_vec_insts\<close>) and law-table restriction (\<open>restrict_table\<close>), then proves
  that replaying each vector entry along disjoint renamed table slices
  preserves observational equivalence (\<open>replay_vec_obs_equiv*\<close>) and program
  denotation (\<open>replay_vec_prog_equiv\<close>).
\<close>

section \<open>Fresh Vector Instances and Table Restriction\<close>

text \<open>
  Iterated fresh-instance allocation across vector components and domain
  restriction of law tables for isolating per-component replay slices.
\<close>

fun fresh_vec_insts :: "law_table \<Rightarrow> scalar_val list \<Rightarrow> scalar_val list \<times> law_table" where
  "fresh_vec_insts \<Sigma> [] = ([], \<Sigma>)"
| "fresh_vec_insts \<Sigma> (c # cs) =
    (let (c', \<Sigma>1) = fresh_scalar_inst \<Sigma> c;
         (cs', \<Sigma>2) = fresh_vec_insts \<Sigma>1 cs
     in (c' # cs', \<Sigma>2))"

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

section \<open>Componentwise Vector History Replay\<close>

text \<open>
  Observational equivalence and program equivalence for vectors whose
  components read disjoint fresh slices \<open>Bs ! i\<close> of an extended table \<open>\<Sigma>1'\<close>.
\<close>

lemma replay_vec_obs_equiv_gen:
  assumes ne: "cs \<noteq> []"
    and wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and wf1': "wf_table \<Sigma>1'" and ext1': "\<Sigma>1 \<sqsubseteq> \<Sigma>1'"
    and len_cs': "length cs' = length cs" and len_Bs: "length Bs = length cs"
    and ok_cs: "\<forall>i < length cs. wf_scalar (cs ! i) \<and> reads_only_scalar (dom \<Sigma>2) (cs ! i)"
    and ok_cs': "\<forall>i < length cs. wf_scalar (cs' ! i) \<and> reads_only_scalar (Bs ! i) (cs' ! i) \<and>
                                  Bs ! i \<subseteq> dom \<Sigma>1' - dom \<Sigma>1 \<and>
                                  shape_scalar (cs' ! i) = shape_scalar (cs ! i) \<and>
                                  out_law \<Sigma>1' (cs' ! i) = out_law \<Sigma>2 (cs ! i)"
    and disj_Bs: "\<forall>i j. i < length cs \<longrightarrow> j < length cs \<longrightarrow> i \<noteq> j \<longrightarrow> Bs ! i \<inter> Bs ! j = {}"
    and rep: "fresh_vec_insts \<Sigma>2 cs = (cs_rep, \<Sigma>2')"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "(\<eta>1(\<zeta> \<mapsto> VVec cs'), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec cs_rep), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VVec cs')) \<Sigma>1' \<and>
         wf_state (\<eta>2(\<zeta> \<mapsto> VVec cs_rep)) \<Sigma>2' \<and>
         \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
  using assms
proof (induction cs arbitrary: \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 \<Sigma>1' cs' Bs cs_rep \<Sigma>2' \<zeta>)
  case Nil
  then show ?case by simp
next
  case (Cons c cst)
  note wf1_c = Cons.prems(2)
  note wf2_c = Cons.prems(3)
  note eq_c = Cons.prems(4)
  note wf1'_c = Cons.prems(5)
  note ext1'_c = Cons.prems(6)
  note len_cs'_c = Cons.prems(7)
  note len_Bs_c = Cons.prems(8)
  note ok_cs_c = Cons.prems(9)
  note ok_cs'_c = Cons.prems(10)
  note disj_Bs_c = Cons.prems(11)
  note rep_c = Cons.prems(12)
  note nmem_c = Cons.prems(13)

  from len_cs'_c obtain c' cst' where cs'_eq: "cs' = c' # cst'" by (cases cs') auto
  from len_Bs_c obtain B Bt where Bs_eq: "Bs = B # Bt" by (cases Bs) auto
  obtain c_rep \<Sigma>2a where r1: "fresh_scalar_inst \<Sigma>2 c = (c_rep, \<Sigma>2a)"
    by (cases "fresh_scalar_inst \<Sigma>2 c") auto
  obtain cst_rep \<Sigma>2b where r2: "fresh_vec_insts \<Sigma>2a cst = (cst_rep, \<Sigma>2b)"
    by (cases "fresh_vec_insts \<Sigma>2a cst") auto
  from rep_c r1 r2 have rep_eq: "cs_rep = c_rep # cst_rep" and s2b: "\<Sigma>2' = \<Sigma>2b" by simp_all
  from ok_cs_c[rule_format, of 0]
  have wfc: "wf_scalar c" and roc: "reads_only_scalar (dom \<Sigma>2) c" by simp_all
  from ok_cs'_c[rule_format, of 0] cs'_eq Bs_eq
  have wfc': "wf_scalar c'" and roc'_B: "reads_only_scalar B c'"
    and B_sub: "B \<subseteq> dom \<Sigma>1' - dom \<Sigma>1" and shc: "shape_scalar c' = shape_scalar c"
    and out_c: "out_law \<Sigma>1' c' = out_law \<Sigma>2 c" by simp_all
  from wf1_c have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
  from wf2_c have wf2t: "wf_table \<Sigma>2" unfolding wf_state_def by simp
  from eq_c have sh_eq: "shape_env \<eta>1 = shape_env \<eta>2" by (simp add: obs_equiv_def obs_def)
  show ?case
  proof (cases "cst = []")
    case True
    with len_cs'_c len_Bs_c cs'_eq Bs_eq r2 s2b rep_eq
    have cst'e: "cst' = []" and cstre: "cst_rep = []" and s2ae: "\<Sigma>2' = \<Sigma>2a" by auto
    from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>0 where
      z0n: "\<zeta>0 \<notin> dom \<eta>1" and z0ne: "\<zeta>0 \<noteq> \<zeta>" by auto
    from F1_enlarge_scalar[OF roc'_B B_sub] have roc': "reads_only_scalar (dom \<Sigma>1' - dom \<Sigma>1) c'" .
    from replay_scalar_obs_equiv_gen[OF wf1_c wf2_c eq_c wf1'_c ext1'_c wfc roc wfc' roc' shc out_c r1 z0n]
    have eq1: "(\<eta>1(\<zeta>0 \<mapsto> VScalar c'), \<Sigma>1') \<approx> (\<eta>2(\<zeta>0 \<mapsto> VScalar c_rep), \<Sigma>2a)"
      and wfa1: "wf_state (\<eta>1(\<zeta>0 \<mapsto> VScalar c')) \<Sigma>1'"
      and wfa2: "wf_state (\<eta>2(\<zeta>0 \<mapsto> VScalar c_rep)) \<Sigma>2a"
      and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" by blast+
    from nmem_c z0ne have zn1: "\<zeta> \<notin> dom (\<eta>1(\<zeta>0 \<mapsto> VScalar c'))" by simp
    have h1: "(\<eta>1(\<zeta>0 \<mapsto> VScalar c')) \<zeta>0 = Some (VScalar c')" by simp
    have h2: "(\<eta>2(\<zeta>0 \<mapsto> VScalar c_rep)) \<zeta>0 = Some (VScalar c_rep)" by simp
    from obs_equiv_singleton_vec[OF wfa1 wfa2 eq1 h1 h2 zn1]
    have eq2: "(\<eta>1(\<zeta>0 \<mapsto> VScalar c', \<zeta> \<mapsto> VVec [c']), \<Sigma>1') \<approx>
               (\<eta>2(\<zeta>0 \<mapsto> VScalar c_rep, \<zeta> \<mapsto> VVec [c_rep]), \<Sigma>2a)"
      and wfb1: "wf_state (\<eta>1(\<zeta>0 \<mapsto> VScalar c', \<zeta> \<mapsto> VVec [c'])) \<Sigma>1'"
      and wfb2: "wf_state (\<eta>2(\<zeta>0 \<mapsto> VScalar c_rep, \<zeta> \<mapsto> VVec [c_rep])) \<Sigma>2a" by blast+
    from shape_env_eq_dom[OF sh_eq] z0n have z0n2: "\<zeta>0 \<notin> dom \<eta>2" by simp
    have cs's: "cs' = [c']" and reps: "cs_rep = [c_rep]" using cs'_eq cst'e rep_eq cstre by simp_all
    from obs_equiv_forget_fresh_upd[OF wfb1 wfb2 eq2 z0n z0n2 z0ne] ext2a
    have res: "(\<eta>1(\<zeta> \<mapsto> VVec [c']), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec [c_rep]), \<Sigma>2a) \<and>
               wf_state (\<eta>1(\<zeta> \<mapsto> VVec [c'])) \<Sigma>1' \<and>
               wf_state (\<eta>2(\<zeta> \<mapsto> VVec [c_rep])) \<Sigma>2a \<and>
               \<Sigma>2 \<sqsubseteq> \<Sigma>2a" by blast
    from res[folded cs's reps s2ae] show ?thesis .
  next
    case False
    let ?\<Sigma>1a = "restrict_table \<Sigma>1' (dom \<Sigma>1 \<union> B)"
    have wf1a: "wf_table ?\<Sigma>1a" by (rule wf_table_restrict[OF wf1'_c])
    have ext1a: "\<Sigma>1 \<sqsubseteq> ?\<Sigma>1a" by (rule restrict_table_ext_super[OF ext1'_c]) blast
    have ext1b: "?\<Sigma>1a \<sqsubseteq> \<Sigma>1'" by (rule restrict_table_sub)
    have B_sub_a: "B \<subseteq> dom ?\<Sigma>1a - dom \<Sigma>1" using B_sub by auto
    have B_sub_da: "B \<subseteq> dom ?\<Sigma>1a" using B_sub_a by blast
    from F1_enlarge_scalar[OF roc'_B B_sub_a] have roc'_a: "reads_only_scalar (dom ?\<Sigma>1a - dom \<Sigma>1) c'" .
    from F1_enlarge_scalar[OF roc'_B B_sub_da] have roc'_da: "reads_only_scalar (dom ?\<Sigma>1a) c'" .
    have out_ca: "out_law ?\<Sigma>1a c' = out_law \<Sigma>2 c"
      using ext_out_law_scalar[OF wf1a wf1'_c ext1b wfc' roc'_da] out_c by simp
    from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>1 where
      z1n: "\<zeta>1 \<notin> dom \<eta>1" and z1z: "\<zeta>1 \<noteq> \<zeta>" by auto
    from ex_fresh_vname[of "{\<zeta>, \<zeta>1} \<union> dom \<eta>1"] fin1 obtain \<zeta>2 where
      z2n: "\<zeta>2 \<notin> dom \<eta>1" and z2z: "\<zeta>2 \<noteq> \<zeta>" and z21: "\<zeta>2 \<noteq> \<zeta>1" by auto
    from replay_scalar_obs_equiv_gen[OF wf1_c wf2_c eq_c wf1a ext1a wfc roc wfc' roc'_a shc out_ca r1 z1n]
    have eq1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c'), ?\<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep), \<Sigma>2a)"
      and wf1_head: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c')) ?\<Sigma>1a"
      and wf2_head: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep)) \<Sigma>2a"
      and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" by blast+
    from wf2_head have wf2at: "wf_table \<Sigma>2a" unfolding wf_state_def by simp
    from len_cs'_c len_Bs_c cs'_eq Bs_eq have lcst: "length cst' = length cst" and lBt: "length Bt = length cst"
      by simp_all
    have ok_tail_src: "\<forall>j < length cst. wf_scalar (cst ! j) \<and> reads_only_scalar (dom \<Sigma>2a) (cst ! j)"
    proof (intro allI impI)
      fix j assume j: "j < length cst"
      from ok_cs_c[rule_format, of "Suc j"] j
      have wf_j: "wf_scalar (cst ! j)" and ro_j: "reads_only_scalar (dom \<Sigma>2) (cst ! j)" by simp_all
      from F1_enlarge_scalar[OF ro_j table_ext_dom[OF ext2a]] wf_j
      show "wf_scalar (cst ! j) \<and> reads_only_scalar (dom \<Sigma>2a) (cst ! j)" by simp
    qed
    have ok_tail_rep:
      "\<forall>j < length cst. wf_scalar (cst' ! j) \<and> reads_only_scalar (Bt ! j) (cst' ! j) \<and>
                         Bt ! j \<subseteq> dom \<Sigma>1' - dom ?\<Sigma>1a \<and>
                         shape_scalar (cst' ! j) = shape_scalar (cst ! j) \<and>
                         out_law \<Sigma>1' (cst' ! j) = out_law \<Sigma>2a (cst ! j)"
    proof (intro allI impI)
      fix j assume j: "j < length cst"
      from ok_cs'_c[rule_format, of "Suc j"] j cs'_eq Bs_eq
      have wfj': "wf_scalar (cst' ! j)" and roj': "reads_only_scalar (Bt ! j) (cst' ! j)"
        and sub_j: "Bt ! j \<subseteq> dom \<Sigma>1' - dom \<Sigma>1" and sh_j: "shape_scalar (cst' ! j) = shape_scalar (cst ! j)"
        and out_j: "out_law \<Sigma>1' (cst' ! j) = out_law \<Sigma>2 (cst ! j)" by simp_all
      from disj_Bs_c[rule_format, of "Suc j" 0] Bs_eq j have disj_j: "Bt ! j \<inter> B = {}" by simp
      have sub_ja: "Bt ! j \<subseteq> dom \<Sigma>1' - dom ?\<Sigma>1a" using sub_j disj_j by auto
      from ok_cs_c[rule_format, of "Suc j"] j
      have wfj: "wf_scalar (cst ! j)" and roj: "reads_only_scalar (dom \<Sigma>2) (cst ! j)" by simp_all
      from ext_out_law_scalar[OF wf2t wf2at ext2a wfj roj] out_j
      have out_ja: "out_law \<Sigma>1' (cst' ! j) = out_law \<Sigma>2a (cst ! j)" by simp
      from wfj' roj' sub_ja sh_j out_ja
      show "wf_scalar (cst' ! j) \<and> reads_only_scalar (Bt ! j) (cst' ! j) \<and>
            Bt ! j \<subseteq> dom \<Sigma>1' - dom ?\<Sigma>1a \<and>
            shape_scalar (cst' ! j) = shape_scalar (cst ! j) \<and>
            out_law \<Sigma>1' (cst' ! j) = out_law \<Sigma>2a (cst ! j)" by blast
    qed
    have disj_tail: "\<forall>i j. i < length cst \<longrightarrow> j < length cst \<longrightarrow> i \<noteq> j \<longrightarrow> Bt ! i \<inter> Bt ! j = {}"
    proof (intro allI impI)
      fix i j assume "i < length cst" "j < length cst" "i \<noteq> j"
      with disj_Bs_c[rule_format, of "Suc i" "Suc j"] Bs_eq
      show "Bt ! i \<inter> Bt ! j = {}" by simp
    qed
    from z2n z21 have z2n1: "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar c'))" by simp
    from Cons.IH[OF False wf1_head wf2_head eq1 wf1'_c ext1b lcst lBt ok_tail_src ok_tail_rep disj_tail r2 z2n1]
    have eq2: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst'), \<Sigma>1') \<approx>
               (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep), \<Sigma>2b)"
      and wf1_tail: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst')) \<Sigma>1'"
      and wf2_tail: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep)) \<Sigma>2b"
      and ext2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2b" by blast+
    from nmem_c z1z z2z have zn2: "\<zeta> \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst'))" by simp
    have ha1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst')) \<zeta>1 = Some (VScalar c')" using z21 by auto
    have ha2: "(\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep)) \<zeta>1 = Some (VScalar c_rep)" using z21 by auto
    have hv1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst')) \<zeta>2 = Some (VVec cst')" by simp
    have hv2: "(\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep)) \<zeta>2 = Some (VVec cst_rep)" by simp
    from obs_equiv_cons_vec[OF wf1_tail wf2_tail eq2 ha1 ha2 hv1 hv2 zn2]
    have eq3: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst', \<zeta> \<mapsto> VVec (c' # cst')), \<Sigma>1') \<approx>
               (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep, \<zeta> \<mapsto> VVec (c_rep # cst_rep)), \<Sigma>2b)"
      and wf1_cons: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta>2 \<mapsto> VVec cst', \<zeta> \<mapsto> VVec (c' # cst'))) \<Sigma>1'"
      and wf2_cons: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta>2 \<mapsto> VVec cst_rep, \<zeta> \<mapsto> VVec (c_rep # cst_rep))) \<Sigma>2b"
      by blast+
    from shape_env_eq_dom[OF sh_eq] z1n z2n
    have z1n2: "\<zeta>1 \<notin> dom \<eta>2" and z2n2: "\<zeta>2 \<notin> dom \<eta>2" by auto
    have z2n1': "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar c'))"
      and z2n2': "\<zeta>2 \<notin> dom (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep))"
      using z2n z2n2 z21 by simp_all
    from obs_equiv_forget_fresh_upd[OF wf1_cons wf2_cons eq3 z2n1' z2n2' z2z]
    have eq4: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta> \<mapsto> VVec (c' # cst')), \<Sigma>1') \<approx>
               (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta> \<mapsto> VVec (c_rep # cst_rep)), \<Sigma>2b)"
      and wf1_drop2: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c', \<zeta> \<mapsto> VVec (c' # cst'))) \<Sigma>1'"
      and wf2_drop2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c_rep, \<zeta> \<mapsto> VVec (c_rep # cst_rep))) \<Sigma>2b" by blast+
    from obs_equiv_forget_fresh_upd[OF wf1_drop2 wf2_drop2 eq4 z1n z1n2 z1z]
         table_ext_trans[OF ext2a ext2b]
    have res: "(\<eta>1(\<zeta> \<mapsto> VVec (c' # cst')), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec (c_rep # cst_rep)), \<Sigma>2b) \<and>
               wf_state (\<eta>1(\<zeta> \<mapsto> VVec (c' # cst'))) \<Sigma>1' \<and>
               wf_state (\<eta>2(\<zeta> \<mapsto> VVec (c_rep # cst_rep))) \<Sigma>2b \<and>
               \<Sigma>2 \<sqsubseteq> \<Sigma>2b" by blast
    from res[folded cs'_eq rep_eq s2b] show ?thesis .
  qed
qed

lemmas history_replay_vec_obs_equiv_gen = replay_vec_obs_equiv_gen

lemma replay_vec_obs_equiv_by_law:
  assumes ne: "cs \<noteq> []" and wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and len1: "length cs' = length cs" and len2: "length Bs = length cs"
    and ok_cs: "\<forall>i < length cs. wf_scalar (cs ! i) \<and> reads_only_scalar (dom \<Sigma>) (cs ! i)"
    and ok_cs': "\<forall>i < length cs. wf_scalar (cs' ! i) \<and> reads_only_scalar (Bs ! i) (cs' ! i) \<and>
                                  Bs ! i \<subseteq> dom \<Sigma>' - dom \<Sigma> \<and>
                                  shape_scalar (cs' ! i) = shape_scalar (cs ! i) \<and>
                                  out_law \<Sigma>' (cs' ! i) = out_law \<Sigma> (cs ! i)"
    and disj: "\<forall>i j. i < length cs \<longrightarrow> j < length cs \<longrightarrow> i \<noteq> j \<longrightarrow> Bs ! i \<inter> Bs ! j = {}"
    and rep: "fresh_vec_insts \<Sigma> cs = (cs_rep, \<Sigma>'')"
  shows "(\<eta>(x \<mapsto> VVec cs'), \<Sigma>') \<approx> (\<eta>(x \<mapsto> VVec cs_rep), \<Sigma>'') \<and>
         wf_state (\<eta>(x \<mapsto> VVec cs')) \<Sigma>' \<and>
         wf_state (\<eta>(x \<mapsto> VVec cs_rep)) \<Sigma>'' \<and>
         \<Sigma> \<sqsubseteq> \<Sigma>''"
proof -
  let ?\<eta>0 = "\<eta>(x := None)"
  have eq_self: "(\<eta>, \<Sigma>) \<approx> (\<eta>, \<Sigma>)" by (simp add: obs_equiv_def)
  from obs_equiv_forgetting[OF wf wf eq_self, of x] have wf0: "wf_state ?\<eta>0 \<Sigma>" by simp
  have eq0: "(?\<eta>0, \<Sigma>) \<approx> (?\<eta>0, \<Sigma>)" by (simp add: obs_equiv_def)
  have nm0: "x \<notin> dom ?\<eta>0" by simp
  have upd1: "?\<eta>0(x \<mapsto> VVec cs') = \<eta>(x \<mapsto> VVec cs')"
    and upd2: "?\<eta>0(x \<mapsto> VVec cs_rep) = \<eta>(x \<mapsto> VVec cs_rep)"
    by (intro HOL.ext; auto simp: fun_upd_def)+
  from replay_vec_obs_equiv_gen[OF ne wf0 wf0 eq0 wf' ext len1 len2 ok_cs ok_cs' disj rep nm0]
  show ?thesis unfolding upd1 upd2 .
qed

lemmas history_replay_vec_obs_equiv = replay_vec_obs_equiv_by_law

lemma replay_vec_obs_equiv:
  assumes ne: "cs \<noteq> []" and wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and lenT: "length Ts = length cs" and lenP: "length \<pi>s = length cs"
    and elem_ok: "\<forall>i < length cs. wf_scalar (cs ! i) \<and> finite (Ts ! i) \<and> Ts ! i \<subseteq> dom \<Sigma> \<and>
                                   reads_only_scalar (Ts ! i) (cs ! i) \<and> inj_on (\<pi>s ! i) (Ts ! i) \<and>
                                   (\<pi>s ! i) ` (Ts ! i) \<subseteq> dom \<Sigma>' - dom \<Sigma> \<and>
                                   (\<forall>t \<in> Ts ! i. \<Sigma>' ((\<pi>s ! i) t) = \<Sigma> t)"
    and disj: "\<forall>i j. i < length cs \<longrightarrow> j < length cs \<longrightarrow> i \<noteq> j \<longrightarrow>
                     (\<pi>s ! i) ` (Ts ! i) \<inter> (\<pi>s ! j) ` (Ts ! j) = {}"
    and rep: "fresh_vec_insts \<Sigma> cs = (cs_rep, \<Sigma>'')"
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
  from replay_vec_obs_equiv_by_law[OF ne wf wf' ext l1 l2 ok_cs ok_cs' disj' rep]
  show ?thesis .
qed

lemmas history_replay_vec = replay_vec_obs_equiv

theorem replay_vec_prog_equiv:
  assumes ne: "cs \<noteq> []" and wf: "wf_state \<eta> \<Sigma>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and lenT: "length Ts = length cs" and lenP: "length \<pi>s = length cs"
    and elem_ok: "\<forall>i < length cs. wf_scalar (cs ! i) \<and> finite (Ts ! i) \<and> Ts ! i \<subseteq> dom \<Sigma> \<and>
                                   reads_only_scalar (Ts ! i) (cs ! i) \<and> inj_on (\<pi>s ! i) (Ts ! i) \<and>
                                   (\<pi>s ! i) ` (Ts ! i) \<subseteq> dom \<Sigma>' - dom \<Sigma> \<and>
                                   (\<forall>t \<in> Ts ! i. \<Sigma>' ((\<pi>s ! i) t) = \<Sigma> t)"
    and disj: "\<forall>i j. i < length cs \<longrightarrow> j < length cs \<longrightarrow> i \<noteq> j \<longrightarrow>
                     (\<pi>s ! i) ` (Ts ! i) \<inter> (\<pi>s ! j) ` (Ts ! j) = {}"
    and rep: "fresh_vec_insts \<Sigma> cs = (cs_rep, \<Sigma>'')"
  shows "denote_p (\<eta>(x \<mapsto> VVec (map (\<lambda>i. replay_scalar (\<pi>s ! i) (cs ! i)) [0..<length cs]))) \<Sigma>' p =
         denote_p (\<eta>(x \<mapsto> VVec cs_rep)) \<Sigma>'' p"
    and "eval_p (\<eta>(x \<mapsto> VVec (map (\<lambda>i. replay_scalar (\<pi>s ! i) (cs ! i)) [0..<length cs]))) \<Sigma>' p \<mu> \<longleftrightarrow>
         eval_p (\<eta>(x \<mapsto> VVec cs_rep)) \<Sigma>'' p \<mu>"
proof -
  from replay_vec_obs_equiv[OF ne wf wf' ext lenT lenP elem_ok disj rep]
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

lemmas history_replay_vec_prog_equiv = replay_vec_prog_equiv

end
