theory Preservation
  imports Evaluation
begin

section \<open>T1: Canonical Forms\<close>

lemma T1_real:
  assumes "val_has_type \<Sigma> v (TScalar TReal)"
  shows "\<exists>r. v = VScalar (SReal r)"
  using assms
proof (cases v)
  case (VScalar a)
  with assms show ?thesis by (cases a) auto
qed simp

lemma T1_dist:
  assumes "val_has_type \<Sigma> v (TScalar TDist)"
  shows "\<exists>X. v = VScalar (SRV X) \<and> is_rv X \<and> reads_only_rv (dom \<Sigma>) X"
  using assms
proof (cases v)
  case (VScalar a)
  with assms show ?thesis by (cases a) auto
qed simp

lemma T1_vec:
  assumes "val_has_type \<Sigma> v (TVec \<alpha>s)"
  shows "\<exists>vs. v = VVec vs \<and> vs \<noteq> [] \<and> list_all2 (scalar_has_type \<Sigma>) vs \<alpha>s"
  using assms by (cases v) auto

lemma T1_scalar_iff:
  assumes "val_has_type \<Sigma> v \<tau>"
  shows "is_scalar_ty \<tau> \<longleftrightarrow> is_scalar_val v"
  using assms by (cases v; cases \<tau>) auto

lemma T1_real_unique:
  assumes "val_has_type \<Sigma> (VScalar (SReal r)) \<tau>"
  shows "\<tau> = TScalar TReal"
  using assms
proof (cases \<tau>)
  case (TScalar \<alpha>)
  with assms show ?thesis by (cases \<alpha>) auto
qed simp

lemma T1_rv_unique:
  assumes "val_has_type \<Sigma> (VScalar (SRV X)) \<tau>"
  shows "\<tau> = TScalar TDist"
  using assms
proof (cases \<tau>)
  case (TScalar \<alpha>)
  with assms show ?thesis by (cases \<alpha>) auto
qed simp

section \<open>T2: Weakening\<close>

lemma T2_scalar:
  assumes "\<Sigma> \<sqsubseteq> \<Sigma>'" "scalar_has_type \<Sigma> a \<alpha>"
  shows "scalar_has_type \<Sigma>' a \<alpha>"
  using assms F1_enlarge_rv[OF _ table_ext_dom[OF assms(1)]]
  by (cases a; cases \<alpha>) auto

lemma T2_val:
  assumes "\<Sigma> \<sqsubseteq> \<Sigma>'" "val_has_type \<Sigma> v \<tau>"
  shows "val_has_type \<Sigma>' v \<tau>"
  using assms
proof (cases v; cases \<tau>)
  case (VScalar a)
  case (TScalar \<alpha>)
  with VScalar assms T2_scalar show ?thesis by simp
next
  case (VVec vs)
  case (TVec \<alpha>s)
  with VVec assms have ne: "vs \<noteq> []" and h: "list_all2 (scalar_has_type \<Sigma>) vs \<alpha>s" by simp_all
  have "list_all2 (scalar_has_type \<Sigma>') vs \<alpha>s"
    by (rule list_all2_mono[OF h]) (rule T2_scalar[OF assms(1)])
  with VVec TVec ne show ?thesis by simp
qed simp_all

lemma T2_agrees:
  assumes "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'" "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "state_agrees \<eta> \<Sigma>' \<Gamma>"
  using assms T2_val[OF assms(2)] unfolding state_agrees_def by blast

lemma T2_out_law:
  assumes "wf_table \<Sigma>" "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'"
    "val_has_type \<Sigma> (VScalar a) (TScalar \<alpha>)"
  shows "out_law \<Sigma>' a = out_law \<Sigma> a"
  using assms(4)
proof (cases a; cases \<alpha>)
  case (SReal r)
  case TReal
  with SReal show ?thesis by simp
next
  case (SRV X)
  case TDist
  with SRV assms(4) have "is_rv X" "reads_only_rv (dom \<Sigma>) X" by simp_all
  from F2_ext_out_law[OF assms(1-3) this] SRV show ?thesis by simp
qed simp_all

section \<open>T3: Operation Typing\<close>

lemma wf_scalar_ex_finite_reads_only:
  assumes "wf_scalar a"
  shows "\<exists>T. finite T \<and> reads_only_scalar T a"
  using assms
proof (cases a)
  case (SReal r)
  then show ?thesis by (intro exI[of _ "{}"]) simp
next
  case (SRV X)
  with assms obtain T g where "finite T" and "\<forall>\<omega>. X \<omega> = g (restrict \<omega> T)"
    by (auto simp: is_rv_def)
  then have "reads_only_rv T X" unfolding reads_only_rv_def by auto
  with \<open>finite T\<close> SRV show ?thesis by auto
qed

lemma wf_scalar_list_ex_finite_reads_only:
  assumes "\<forall>a \<in> set vs. wf_scalar a"
  shows "\<exists>T. finite T \<and> (\<forall>a \<in> set vs. reads_only_scalar T a)"
  using assms
proof (induction vs)
  case Nil
  then show ?case by (intro exI[of _ "{}"]) simp
next
  case (Cons a vs)
  from Cons.prems have wf_a: "wf_scalar a" and wf_vs: "\<forall>b \<in> set vs. wf_scalar b" by auto
  from wf_scalar_ex_finite_reads_only[OF wf_a] obtain T1 where
    "finite T1" "reads_only_scalar T1 a" by auto
  from Cons.IH[OF wf_vs] obtain T2 where
    "finite T2" "\<forall>b \<in> set vs. reads_only_scalar T2 b" by auto
  have "finite (T1 \<union> T2)" using \<open>finite T1\<close> \<open>finite T2\<close> by simp
  moreover have "reads_only_scalar (T1 \<union> T2) a"
    by (rule F1_enlarge_scalar[OF \<open>reads_only_scalar T1 a\<close>]) simp
  moreover have "\<forall>b \<in> set vs. reads_only_scalar (T1 \<union> T2) b"
  proof
    fix b assume "b \<in> set vs"
    with \<open>\<forall>b \<in> set vs. reads_only_scalar T2 b\<close> have "reads_only_scalar T2 b" by blast
    then show "reads_only_scalar (T1 \<union> T2) b"
      by (rule F1_enlarge_scalar) simp
  qed
  ultimately show ?case by auto
qed

lemma reads_only_scalar_at_val:
  assumes "reads_only_scalar T a" "restrict \<omega> T = restrict \<omega>' T"
  shows "at_val a \<omega> = at_val a \<omega>'"
  using assms
proof (cases a)
  case (SReal r)
  then show ?thesis by simp
next
  case (SRV X)
  with assms(1) have "reads_only_rv T X" by simp
  then have "X \<omega> = X \<omega>'" using assms(2) unfolding reads_only_rv_def by blast
  with SRV show ?thesis by simp
qed

lemma scalar_has_type_imp_wf:
  assumes "scalar_has_type \<Sigma> a \<alpha>"
  shows "wf_scalar a \<and> reads_only_scalar (dom \<Sigma>) a"
  using assms by (cases a; cases \<alpha>) simp_all

lemma scalar_has_type_is_sreal:
  assumes "scalar_has_type \<Sigma> a \<alpha>"
  shows "is_sreal a \<longleftrightarrow> \<alpha> = TReal"
  using assms by (cases a; cases \<alpha>) simp_all

lemma foldl_scalar_join_eq_TReal:
  "foldl scalar_join init xs = TReal \<longleftrightarrow> init = TReal \<and> (\<forall>x \<in> set xs. x = TReal)"
proof (induction xs arbitrary: init)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have "scalar_join init x = TReal \<longleftrightarrow> init = TReal \<and> x = TReal"
    by (cases init; cases x) simp_all
  with Cons.IH[of "scalar_join init x"] show ?case by auto
qed

lemma T3_op_scalar:
  assumes "scalar_has_type \<Sigma> a \<alpha>" "scalar_has_type \<Sigma> b \<beta>"
  shows "scalar_has_type \<Sigma> (op_scalar a bop b) (scalar_join \<alpha> \<beta>)"
proof -
  from scalar_has_type_imp_wf[OF assms(1)]
  have wf_a: "wf_scalar a" and ro_a: "reads_only_scalar (dom \<Sigma>) a" by auto
  from scalar_has_type_imp_wf[OF assms(2)]
  have wf_b: "wf_scalar b" and ro_b: "reads_only_scalar (dom \<Sigma>) b" by auto
  from wf_scalar_ex_finite_reads_only[OF wf_a] obtain T1 where
    fin1: "finite T1" and ro1: "reads_only_scalar T1 a" by auto
  from wf_scalar_ex_finite_reads_only[OF wf_b] obtain T2 where
    fin2: "finite T2" and ro2: "reads_only_scalar T2 b" by auto
  from F3_op_RV[OF fin1 fin2 wf_a wf_b ro1 ro2, of bop]
  have wf_op: "wf_scalar (op_scalar a bop b)" by simp
  have ro_op: "reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. strict_op bop (at_val a \<omega>) (at_val b \<omega>))"
    unfolding reads_only_rv_def
  proof (intro allI impI)
    fix \<omega> \<omega>' :: outcome assume eq: "restrict \<omega> (dom \<Sigma>) = restrict \<omega>' (dom \<Sigma>)"
    show "strict_op bop (at_val a \<omega>) (at_val b \<omega>) = strict_op bop (at_val a \<omega>') (at_val b \<omega>')"
      using reads_only_scalar_at_val[OF ro_a eq] reads_only_scalar_at_val[OF ro_b eq] by simp
  qed
  from assms wf_op ro_op show ?thesis
    by (cases a; cases b; cases \<alpha>; cases \<beta>) simp_all
qed

lemma T3_op_typing:
  assumes "val_has_type \<Sigma> a \<tau>1" "val_has_type \<Sigma> b \<tau>2"
    "T_op bop \<tau>1 \<tau>2 = Some \<tau>" "op_val a bop b = Some v"
  shows "val_has_type \<Sigma> v \<tau>"
  using assms
proof (cases "(a, bop, b)" rule: op_val.cases)
  case (1 sa bop' sb)
  with assms(1,2) obtain \<alpha> \<beta> where t1: "\<tau>1 = TScalar \<alpha>" and t2: "\<tau>2 = TScalar \<beta>"
    and ha: "scalar_has_type \<Sigma> sa \<alpha>" and hb: "scalar_has_type \<Sigma> sb \<beta>"
    by (cases \<tau>1; cases \<tau>2) simp_all
  from 1 t1 t2 assms(3,4) have "\<tau> = TScalar (scalar_join \<alpha> \<beta>)"
    and "v = VScalar (op_scalar sa bop' sb)" by simp_all
  with T3_op_scalar[OF ha hb, of bop'] show ?thesis by simp
next
  case (2 vs ws)
  with assms(1,2) obtain \<alpha>s \<beta>s where t1: "\<tau>1 = TVec \<alpha>s" and t2: "\<tau>2 = TVec \<beta>s"
    and ne: "vs \<noteq> []" and la: "list_all2 (scalar_has_type \<Sigma>) vs \<alpha>s"
    and lb: "list_all2 (scalar_has_type \<Sigma>) ws \<beta>s"
    by (cases \<tau>1; cases \<tau>2) auto
  from 2 t1 t2 assms(3,4) la lb ne
  have len: "length vs = length ws"
    and \<tau>_eq: "\<tau> = TVec (map2 scalar_join \<alpha>s \<beta>s)"
    and v_eq: "v = VVec (map2 (\<lambda>x y. op_scalar x Add y) vs ws)"
    by (auto split: if_splits dest: list_all2_lengthD)
  have "list_all2 (scalar_has_type \<Sigma>) (map2 (\<lambda>x y. op_scalar x Add y) vs ws) (map2 scalar_join \<alpha>s \<beta>s)"
    using la lb len T3_op_scalar by (auto simp: list_all2_conv_all_nth)
  with ne len \<tau>_eq v_eq show ?thesis by auto
next
  case (3 vs ws)
  with assms(1,2) obtain \<alpha>s \<beta>s where t1: "\<tau>1 = TVec \<alpha>s" and t2: "\<tau>2 = TVec \<beta>s"
    and ne: "vs \<noteq> []" and la: "list_all2 (scalar_has_type \<Sigma>) vs \<alpha>s"
    and lb: "list_all2 (scalar_has_type \<Sigma>) ws \<beta>s"
    by (cases \<tau>1; cases \<tau>2) auto
  from 3 t1 t2 assms(3,4) la lb ne
  have len: "length vs = length ws"
    and \<tau>_eq: "\<tau> = TVec (map2 scalar_join \<alpha>s \<beta>s)"
    and v_eq: "v = VVec (map2 (\<lambda>x y. op_scalar x Sub y) vs ws)"
    by (auto split: if_splits dest: list_all2_lengthD)
  have "list_all2 (scalar_has_type \<Sigma>) (map2 (\<lambda>x y. op_scalar x Sub y) vs ws) (map2 scalar_join \<alpha>s \<beta>s)"
    using la lb len T3_op_scalar by (auto simp: list_all2_conv_all_nth)
  with ne len \<tau>_eq v_eq show ?thesis by auto
next
  case (4 vs c)
  with assms(1,2) obtain \<alpha>s \<beta> where t1: "\<tau>1 = TVec \<alpha>s" and t2: "\<tau>2 = TScalar \<beta>"
    and ne: "vs \<noteq> []" and la: "list_all2 (scalar_has_type \<Sigma>) vs \<alpha>s"
    and hb: "scalar_has_type \<Sigma> c \<beta>"
    by (cases \<tau>1; cases \<tau>2) auto
  from 4 t1 t2 assms(3,4) la ne
  have \<tau>_eq: "\<tau> = TVec (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s)"
    and v_eq: "v = VVec (map (\<lambda>x. op_scalar x Mul c) vs)"
    by (auto split: if_splits dest: list_all2_lengthD)
  have "list_all2 (scalar_has_type \<Sigma>) (map (\<lambda>x. op_scalar x Mul c) vs) (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s)"
    using la hb T3_op_scalar by (auto simp: list_all2_conv_all_nth)
  with ne \<tau>_eq v_eq show ?thesis by auto
next
  case (5 c vs)
  with assms(1,2) obtain \<beta> \<alpha>s where t1: "\<tau>1 = TScalar \<beta>" and t2: "\<tau>2 = TVec \<alpha>s"
    and ne: "vs \<noteq> []" and hb: "scalar_has_type \<Sigma> c \<beta>"
    and la: "list_all2 (scalar_has_type \<Sigma>) vs \<alpha>s"
    by (cases \<tau>1; cases \<tau>2) auto
  from 5 t1 t2 assms(3,4) la ne
  have \<tau>_eq: "\<tau> = TVec (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s)"
    and v_eq: "v = VVec (map (\<lambda>x. op_scalar x Mul c) vs)"
    by (auto split: if_splits dest: list_all2_lengthD)
  have "list_all2 (scalar_has_type \<Sigma>) (map (\<lambda>x. op_scalar x Mul c) vs) (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s)"
    using la hb T3_op_scalar by (auto simp: list_all2_conv_all_nth)
  with ne \<tau>_eq v_eq show ?thesis by auto
next
  case (6 vs c)
  with assms(1,2) obtain \<alpha>s \<beta> where t1: "\<tau>1 = TVec \<alpha>s" and t2: "\<tau>2 = TScalar \<beta>"
    and ne: "vs \<noteq> []" and la: "list_all2 (scalar_has_type \<Sigma>) vs \<alpha>s"
    and hb: "scalar_has_type \<Sigma> c \<beta>"
    by (cases \<tau>1; cases \<tau>2) auto
  from 6 t1 t2 assms(3,4) la ne
  have \<tau>_eq: "\<tau> = TVec (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s)"
    and v_eq: "v = VVec (map (\<lambda>x. op_scalar x Div c) vs)"
    by (auto split: if_splits dest: list_all2_lengthD)
  have "list_all2 (scalar_has_type \<Sigma>) (map (\<lambda>x. op_scalar x Div c) vs) (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s)"
    using la hb T3_op_scalar by (auto simp: list_all2_conv_all_nth)
  with ne \<tau>_eq v_eq show ?thesis by auto
next
  case (7 vs ws)
  with assms(1,2) obtain \<alpha>s \<beta>s where t1: "\<tau>1 = TVec \<alpha>s" and t2: "\<tau>2 = TVec \<beta>s"
    and ne: "vs \<noteq> []" and la: "list_all2 (scalar_has_type \<Sigma>) vs \<alpha>s"
    and lb: "list_all2 (scalar_has_type \<Sigma>) ws \<beta>s"
    by (cases \<tau>1; cases \<tau>2) auto
  from 7 t1 t2 assms(3,4) la lb ne
  have len: "length vs = length ws"
    and len_a: "length vs = length \<alpha>s" and len_b: "length ws = length \<beta>s"
    and \<tau>_eq: "\<tau> = TScalar (foldl scalar_join TReal (map2 scalar_join \<alpha>s \<beta>s))"
    and op_eq: "op_val (VVec vs) Mul (VVec ws) = Some v"
    by (auto split: if_splits dest: list_all2_lengthD)
  have all_real_iff:
    "((\<forall>x \<in> set vs. is_sreal x) \<and> (\<forall>y \<in> set ws. is_sreal y)) \<longleftrightarrow>
     foldl scalar_join TReal (map2 scalar_join \<alpha>s \<beta>s) = TReal"
  proof -
    have "(\<forall>x \<in> set vs. is_sreal x) \<longleftrightarrow> (\<forall>i < length vs. \<alpha>s ! i = TReal)"
      using la by (metis in_set_conv_nth list_all2_conv_all_nth scalar_has_type_is_sreal)
    moreover have "(\<forall>y \<in> set ws. is_sreal y) \<longleftrightarrow> (\<forall>i < length vs. \<beta>s ! i = TReal)"
      using lb len by (metis in_set_conv_nth list_all2_conv_all_nth scalar_has_type_is_sreal)
    moreover have "(\<forall>z \<in> set (map2 scalar_join \<alpha>s \<beta>s). z = TReal) \<longleftrightarrow>
                   (\<forall>i < length vs. \<alpha>s ! i = TReal \<and> \<beta>s ! i = TReal)"
    proof -
      have sj: "\<And>x y. scalar_join x y = TReal \<longleftrightarrow> x = TReal \<and> y = TReal"
        by (case_tac x; case_tac y) simp_all
      show ?thesis
      proof
        assume h: "\<forall>z \<in> set (map2 scalar_join \<alpha>s \<beta>s). z = TReal"
        show "\<forall>i < length vs. \<alpha>s ! i = TReal \<and> \<beta>s ! i = TReal"
        proof (intro allI impI)
          fix i assume i: "i < length vs"
          have "map2 scalar_join \<alpha>s \<beta>s ! i \<in> set (map2 scalar_join \<alpha>s \<beta>s)"
            by (rule nth_mem) (use i len len_a len_b in simp)
          with h have "map2 scalar_join \<alpha>s \<beta>s ! i = TReal" by blast
          then have "scalar_join (\<alpha>s ! i) (\<beta>s ! i) = TReal"
            using i len len_a len_b by simp
          with sj show "\<alpha>s ! i = TReal \<and> \<beta>s ! i = TReal" by blast
        qed
      next
        assume h: "\<forall>i < length vs. \<alpha>s ! i = TReal \<and> \<beta>s ! i = TReal"
        show "\<forall>z \<in> set (map2 scalar_join \<alpha>s \<beta>s). z = TReal"
          using h sj len len_a len_b by (auto simp: in_set_conv_nth)
      qed
    qed
    ultimately show ?thesis by (auto simp: foldl_scalar_join_eq_TReal)
  qed
  show ?thesis
  proof (cases "(\<forall>x \<in> set vs. is_sreal x) \<and> (\<forall>y \<in> set ws. is_sreal y)")
    case True
    with all_real_iff \<tau>_eq have "\<tau> = TScalar TReal" by simp
    moreover from True op_eq ne len obtain r where "v = VScalar (SReal r)" by auto
    ultimately show ?thesis by simp
  next
    case False
    with all_real_iff have "foldl scalar_join TReal (map2 scalar_join \<alpha>s \<beta>s) \<noteq> TReal" by simp
    then have "foldl scalar_join TReal (map2 scalar_join \<alpha>s \<beta>s) = TDist"
      by (cases "foldl scalar_join TReal (map2 scalar_join \<alpha>s \<beta>s)") simp_all
    with \<tau>_eq have \<tau>_dist: "\<tau> = TScalar TDist" by simp
    define X where "X = (\<lambda>\<omega>. strict_sum (map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>) (at_val y \<omega>)) vs ws))"
    from False op_eq ne len have v_eq: "v = VScalar (SRV X)"
      by (auto simp: X_def split: if_splits)
    from val_has_type_imp_wf[OF assms(1)] 7
    have wf_vs: "\<forall>x \<in> set vs. wf_scalar x" and ro_vs: "\<forall>x \<in> set vs. reads_only_scalar (dom \<Sigma>) x"
      by auto
    from val_has_type_imp_wf[OF assms(2)] 7
    have wf_ws: "\<forall>y \<in> set ws. wf_scalar y" and ro_ws: "\<forall>y \<in> set ws. reads_only_scalar (dom \<Sigma>) y"
      by auto
    from wf_scalar_list_ex_finite_reads_only[OF wf_vs] obtain T1 where
      fin1: "finite T1" and ro1: "\<forall>x \<in> set vs. reads_only_scalar T1 x" by auto
    from wf_scalar_list_ex_finite_reads_only[OF wf_ws] obtain T2 where
      fin2: "finite T2" and ro2: "\<forall>y \<in> set ws. reads_only_scalar T2 y" by auto
    from F3_op_Dot[OF fin1 fin2 ne len, of "SRV X"] wf_vs ro1 wf_ws ro2 op_eq v_eq
    have rv_X: "is_rv X" by simp
    have ro_X: "reads_only_rv (dom \<Sigma>) X"
      unfolding reads_only_rv_def
    proof (intro allI impI)
      fix \<omega> \<omega>' :: outcome assume eq: "restrict \<omega> (dom \<Sigma>) = restrict \<omega>' (dom \<Sigma>)"
      have "map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>) (at_val y \<omega>)) vs ws =
            map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>') (at_val y \<omega>')) vs ws"
      proof (rule nth_equalityI)
        show "length (map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>) (at_val y \<omega>)) vs ws) =
              length (map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>') (at_val y \<omega>')) vs ws)"
          by simp
      next
        fix i assume i: "i < length (map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>) (at_val y \<omega>)) vs ws)"
        then have iv: "i < length vs" and iw: "i < length ws" by auto
        from iv ro_vs have "reads_only_scalar (dom \<Sigma>) (vs ! i)" by auto
        from reads_only_scalar_at_val[OF this eq] have e1: "at_val (vs ! i) \<omega> = at_val (vs ! i) \<omega>'" .
        from iw ro_ws have "reads_only_scalar (dom \<Sigma>) (ws ! i)" by auto
        from reads_only_scalar_at_val[OF this eq] have e2: "at_val (ws ! i) \<omega> = at_val (ws ! i) \<omega>'" .
        from iv iw e1 e2 show "map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>) (at_val y \<omega>)) vs ws ! i =
                              map2 (\<lambda>x y. strict_op Mul (at_val x \<omega>') (at_val y \<omega>')) vs ws ! i"
          by simp
      qed
      then show "X \<omega> = X \<omega>'" unfolding X_def by (rule arg_cong)
    qed
    with \<tau>_dist v_eq rv_X show ?thesis by simp
  qed
qed simp_all

section \<open>T4: Re-preparation Keeps Types\<close>

lemma T4_reprep:
  assumes "wf_table \<Sigma>" "val_has_type \<Sigma> (VScalar (SRV X)) (TScalar TDist)"
    "s = fresh_inst \<Sigma>" "\<Sigma>' = \<Sigma>(s \<mapsto> out_law \<Sigma> (SRV X))"
  shows "wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and> val_has_type \<Sigma>' (VScalar (SRV (proj_inst s))) (TScalar TDist)"
proof -
  from assms(2) have wf_X: "wf_scalar (SRV X)" by simp
  from is_err_law_out_law[OF assms(1) wf_X] have err: "is_err_law (out_law \<Sigma> (SRV X))" .
  from E1_new_inst[OF assms(1) err assms(3,4)] show ?thesis by simp
qed

lemma T4_reprep_scalar:
  assumes "wf_table \<Sigma>" "val_has_type \<Sigma> (VScalar a) (TScalar \<alpha>)"
    "reprep_scalar \<Sigma> a = (a', \<Sigma>')"
  shows "wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and> val_has_type \<Sigma>' (VScalar a') (TScalar \<alpha>)"
  using assms(2,3)
proof (cases a; cases \<alpha>)
  case (SReal r)
  case TReal
  with SReal assms show ?thesis by auto
next
  case (SRV X)
  case TDist
  with SRV assms T4_reprep[OF assms(1), of X "fresh_inst \<Sigma>" \<Sigma>'] show ?thesis
    by (auto simp: Let_def)
qed simp_all

lemma T4_commit_assign_scalar:
  assumes "wf_table \<Sigma>" "scalar_has_type \<Sigma> a \<alpha>"
    "commit_assign_scalar e \<Sigma> a = (a', \<Sigma>')"
  shows "wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and> scalar_has_type \<Sigma>' a' \<alpha>"
  using assms T4_reprep_scalar[OF assms(1), of a \<alpha> a' \<Sigma>']
  unfolding commit_assign_scalar_def by (auto split: if_splits)

lemma T4_reprep_vec:
  assumes "reprep_vec \<Sigma> cs = (cs', \<Sigma>')" "wf_table \<Sigma>"
    "list_all2 (scalar_has_type \<Sigma>) cs \<alpha>s"
  shows "wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and> list_all2 (scalar_has_type \<Sigma>') cs' \<alpha>s"
  using assms
proof (induction cs arbitrary: \<Sigma> cs' \<Sigma>' \<alpha>s)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  from Cons.prems(3) obtain \<alpha> \<alpha>s' where \<alpha>s_eq: "\<alpha>s = \<alpha> # \<alpha>s'"
    and hc: "scalar_has_type \<Sigma> c \<alpha>" and hcs: "list_all2 (scalar_has_type \<Sigma>) cs \<alpha>s'"
    by (cases \<alpha>s) auto
  obtain c' \<Sigma>1 where r1: "reprep_scalar \<Sigma> c = (c', \<Sigma>1)" by (cases "reprep_scalar \<Sigma> c") auto
  obtain cs1 \<Sigma>2 where r2: "reprep_vec \<Sigma>1 cs = (cs1, \<Sigma>2)" by (cases "reprep_vec \<Sigma>1 cs") auto
  from Cons.prems(1) r1 r2 have cs'_eq: "cs' = c' # cs1" and \<Sigma>'_eq: "\<Sigma>' = \<Sigma>2" by simp_all
  from T4_reprep_scalar[OF Cons.prems(2) _ r1, of \<alpha>] hc
  have wf1: "wf_table \<Sigma>1" and ext1: "\<Sigma> \<sqsubseteq> \<Sigma>1" and hc': "scalar_has_type \<Sigma>1 c' \<alpha>" by auto
  have hcs1: "list_all2 (scalar_has_type \<Sigma>1) cs \<alpha>s'"
    by (rule list_all2_mono[OF hcs]) (rule T2_scalar[OF ext1])
  from Cons.IH[OF r2 wf1 hcs1]
  have wf2: "wf_table \<Sigma>2" and ext2: "\<Sigma>1 \<sqsubseteq> \<Sigma>2"
    and hcs2: "list_all2 (scalar_has_type \<Sigma>2) cs1 \<alpha>s'" by auto
  from T2_scalar[OF ext2 hc'] have hc'': "scalar_has_type \<Sigma>2 c' \<alpha>" .
  from table_ext_trans[OF ext1 ext2] wf2 hc'' hcs2 \<alpha>s_eq cs'_eq \<Sigma>'_eq
  show ?case by simp
qed

section \<open>T5: Expression Preservation\<close>

lemma T5_expr_pres_mutual:
  shows "eval_e \<eta> \<Sigma> e v \<Sigma>' \<Longrightarrow> has_type_e \<Gamma> e \<tau> \<Longrightarrow> state_agrees \<eta> \<Sigma> \<Gamma> \<Longrightarrow>
           \<Sigma> \<sqsubseteq> \<Sigma>' \<and> val_has_type \<Sigma>' v \<tau> \<and> state_agrees \<eta> \<Sigma>' \<Gamma>"
    and "eval_e_list \<eta>2 \<Sigma>2 es as \<Sigma>2' \<Longrightarrow> list_all2 (\<lambda>e \<alpha>. has_type_e \<Gamma> e (TScalar \<alpha>)) es \<alpha>s \<Longrightarrow>
           state_agrees \<eta>2 \<Sigma>2 \<Gamma> \<Longrightarrow>
           \<Sigma>2 \<sqsubseteq> \<Sigma>2' \<and> list_all2 (scalar_has_type \<Sigma>2') as \<alpha>s \<and> state_agrees \<eta>2 \<Sigma>2' \<Gamma>"
proof (induction arbitrary: \<tau> and \<alpha>s rule: eval_e_eval_e_list.inducts)
  case (E_Real \<eta> \<Sigma> n)
  from E_Real.prems(1) have "\<tau> = TScalar TReal" by (cases rule: has_type_e.cases) auto
  with E_Real.prems(2) show ?case by simp
next
  case (E_Var \<eta> x v \<Sigma>)
  from E_Var.prems(1) have "\<Gamma> x = Some \<tau>" by (cases rule: has_type_e.cases) auto
  with E_Var.prems(2) E_Var.hyps have "val_has_type \<Sigma> v \<tau>" unfolding state_agrees_def by fastforce
  with E_Var.prems(2) show ?case by simp
next
  case (E_Dist \<nu> s \<Sigma> \<eta>)
  from E_Dist.prems(1) have \<tau>_eq: "\<tau> = TScalar TDist" by (cases rule: has_type_e.cases) auto
  from E_Dist.prems(2) have wf: "wf_table \<Sigma>" unfolding state_agrees_def by simp
  from is_err_law_embed_real_law[OF E_Dist.hyps(1)] have err: "is_err_law (embed_real_law \<nu>)" .
  from E1_new_inst[OF wf err E_Dist.hyps(2) refl]
  have wf': "wf_table (\<Sigma>(s \<mapsto> embed_real_law \<nu>))"
    and ext: "\<Sigma> \<sqsubseteq> \<Sigma>(s \<mapsto> embed_real_law \<nu>)"
    and rv: "is_rv (proj_inst s)"
    and ro: "reads_only_rv (dom (\<Sigma>(s \<mapsto> embed_real_law \<nu>))) (proj_inst s)" by auto
  from T2_agrees[OF wf' ext E_Dist.prems(2)] ext rv ro \<tau>_eq show ?case
    by (simp add: fun_upd_def[symmetric])
next
  case (E_Op \<eta> \<Sigma> e1 v1 \<Sigma>1 e2 v2 \<Sigma>2 bop v)
  from E_Op.prems(1) obtain \<tau>1 \<tau>2 where
    ht1: "has_type_e \<Gamma> e1 \<tau>1" and ht2: "has_type_e \<Gamma> e2 \<tau>2" and top: "T_op bop \<tau>1 \<tau>2 = Some \<tau>"
    by (cases rule: has_type_e.cases) auto
  from E_Op.IH(1)[OF ht1 E_Op.prems(2)]
  have ext1: "\<Sigma> \<sqsubseteq> \<Sigma>1" and vt1: "val_has_type \<Sigma>1 v1 \<tau>1" and ag1: "state_agrees \<eta> \<Sigma>1 \<Gamma>" by auto
  from E_Op.IH(2)[OF ht2 ag1]
  have ext2: "\<Sigma>1 \<sqsubseteq> \<Sigma>2" and vt2: "val_has_type \<Sigma>2 v2 \<tau>2" and ag2: "state_agrees \<eta> \<Sigma>2 \<Gamma>" by auto
  from T2_val[OF ext2 vt1] have vt1': "val_has_type \<Sigma>2 v1 \<tau>1" .
  from T3_op_typing[OF vt1' vt2 top E_Op.hyps(3)] have vt: "val_has_type \<Sigma>2 v \<tau>" .
  from table_ext_trans[OF ext1 ext2] vt ag2 show ?case by simp
next
  case (E_Vector es \<eta> \<Sigma> as \<Sigma>')
  from E_Vector.prems(1) obtain \<alpha>s where \<tau>_eq: "\<tau> = TVec \<alpha>s"
    and hts: "list_all2 (\<lambda>e \<alpha>. has_type_e \<Gamma> e (TScalar \<alpha>)) es \<alpha>s"
    by (cases rule: has_type_e.cases) auto
  from E_Vector.IH[OF hts E_Vector.prems(2)]
  have ext: "\<Sigma> \<sqsubseteq> \<Sigma>'" and las: "list_all2 (scalar_has_type \<Sigma>') as \<alpha>s"
    and ag': "state_agrees \<eta> \<Sigma>' \<Gamma>" by auto
  from list_all2_lengthD[OF hts] list_all2_lengthD[OF las] E_Vector.hyps(1)
  have "as \<noteq> []" by auto
  with ext las ag' \<tau>_eq show ?case by simp
next
  case (E_List_Nil \<eta> \<Sigma>)
  then show ?case by simp
next
  case (E_List_Cons \<eta> \<Sigma> e a \<Sigma>1 es as \<Sigma>')
  from E_List_Cons.prems(1) obtain \<alpha> \<alpha>s' where \<alpha>s_eq: "\<alpha>s = \<alpha> # \<alpha>s'"
    and hte: "has_type_e \<Gamma> e (TScalar \<alpha>)"
    and htes: "list_all2 (\<lambda>e \<alpha>. has_type_e \<Gamma> e (TScalar \<alpha>)) es \<alpha>s'"
    by (cases \<alpha>s) auto
  from E_List_Cons.IH(1)[OF hte E_List_Cons.prems(2)]
  have ext1: "\<Sigma> \<sqsubseteq> \<Sigma>1" and vta: "scalar_has_type \<Sigma>1 a \<alpha>" and ag1: "state_agrees \<eta> \<Sigma>1 \<Gamma>" by auto
  from E_List_Cons.IH(2)[OF htes ag1]
  have ext2: "\<Sigma>1 \<sqsubseteq> \<Sigma>'" and las: "list_all2 (scalar_has_type \<Sigma>') as \<alpha>s'"
    and ag': "state_agrees \<eta> \<Sigma>' \<Gamma>" by auto
  from T2_scalar[OF ext2 vta] have vta': "scalar_has_type \<Sigma>' a \<alpha>" .
  from table_ext_trans[OF ext1 ext2] vta' las ag' \<alpha>s_eq show ?case by simp
qed

lemma T5_expr_pres:
  assumes "has_type_e \<Gamma> e \<tau>" "state_agrees \<eta> \<Sigma> \<Gamma>" "eval_e \<eta> \<Sigma> e v \<Sigma>'"
  shows "\<Sigma> \<sqsubseteq> \<Sigma>' \<and> val_has_type \<Sigma>' v \<tau> \<and> state_agrees \<eta> \<Sigma>' \<Gamma>"
  using T5_expr_pres_mutual(1)[OF assms(3,1,2)] .

section \<open>T6: Statement Preservation\<close>

lemma state_agrees_upd:
  assumes "state_agrees \<eta> \<Sigma> \<Gamma>" "val_has_type \<Sigma> v \<tau>"
  shows "state_agrees (\<eta>(x \<mapsto> v)) \<Sigma> (\<Gamma>(x \<mapsto> \<tau>))"
  using assms unfolding state_agrees_def by auto

lemma T6_eval_vec_assign:
  assumes "eval_vec_assign \<eta> \<Sigma> es as \<Sigma>'"
    "list_all2 (\<lambda>e \<alpha>. has_type_e \<Gamma> e (TScalar \<alpha>)) es \<alpha>s"
    "state_agrees \<eta> \<Sigma> \<Gamma>"
  shows "\<Sigma> \<sqsubseteq> \<Sigma>' \<and> list_all2 (scalar_has_type \<Sigma>') as \<alpha>s \<and> state_agrees \<eta> \<Sigma>' \<Gamma>"
  using assms
proof (induction arbitrary: \<alpha>s rule: eval_vec_assign.induct)
  case (EVA_Nil \<eta> \<Sigma>)
  then show ?case by simp
next
  case (EVA_Cons \<eta> \<Sigma> e a \<Sigma>1 a' \<Sigma>2 es as \<Sigma>')
  from EVA_Cons.prems(1) obtain \<alpha> \<alpha>s' where \<alpha>s_eq: "\<alpha>s = \<alpha> # \<alpha>s'"
    and hte: "has_type_e \<Gamma> e (TScalar \<alpha>)"
    and htes: "list_all2 (\<lambda>e \<alpha>. has_type_e \<Gamma> e (TScalar \<alpha>)) es \<alpha>s'"
    by (cases \<alpha>s) auto
  from T5_expr_pres[OF hte EVA_Cons.prems(2) EVA_Cons.hyps(1)]
  have ext1: "\<Sigma> \<sqsubseteq> \<Sigma>1" and vta: "scalar_has_type \<Sigma>1 a \<alpha>" and ag1: "state_agrees \<eta> \<Sigma>1 \<Gamma>" by auto
  from ag1 have wf1: "wf_table \<Sigma>1" unfolding state_agrees_def by simp
  from T4_commit_assign_scalar[OF wf1 vta EVA_Cons.hyps(2)]
  have wf2: "wf_table \<Sigma>2" and ext2: "\<Sigma>1 \<sqsubseteq> \<Sigma>2" and vta': "scalar_has_type \<Sigma>2 a' \<alpha>" by auto
  from T2_agrees[OF wf2 ext2 ag1] have ag2: "state_agrees \<eta> \<Sigma>2 \<Gamma>" .
  from EVA_Cons.IH[OF htes ag2]
  have ext3: "\<Sigma>2 \<sqsubseteq> \<Sigma>'" and las: "list_all2 (scalar_has_type \<Sigma>') as \<alpha>s'"
    and ag': "state_agrees \<eta> \<Sigma>' \<Gamma>" by auto
  from T2_scalar[OF ext3 vta'] have vta'': "scalar_has_type \<Sigma>' a' \<alpha>" .
  from table_ext_trans[OF table_ext_trans[OF ext1 ext2] ext3] vta'' las ag' \<alpha>s_eq
  show ?case by simp
qed

lemma T6_stmt_pres:
  assumes "has_type_s \<Gamma> s \<Gamma>'" "state_agrees \<eta> \<Sigma> \<Gamma>" "eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>'"
  shows "\<Sigma> \<sqsubseteq> \<Sigma>' \<and> state_agrees \<eta>' \<Sigma>' \<Gamma>'"
  using assms(3,1,2)
proof (cases rule: eval_s.cases)
  case (S_Assign_Keep e v x)
  from assms(1) S_Assign_Keep(1) have "has_type_s \<Gamma> (SAssign x e) \<Gamma>'" by simp
  then obtain \<tau> where hte: "has_type_e \<Gamma> e \<tau>" and \<Gamma>'_eq: "\<Gamma>' = \<Gamma>(x \<mapsto> \<tau>)"
    by (cases rule: has_type_s.cases) auto
  from T5_expr_pres[OF hte assms(2) S_Assign_Keep(3)]
  have ext: "\<Sigma> \<sqsubseteq> \<Sigma>'" and vtv: "val_has_type \<Sigma>' v \<tau>" and ag': "state_agrees \<eta> \<Sigma>' \<Gamma>" by auto
  from state_agrees_upd[OF ag' vtv] ext S_Assign_Keep(2) \<Gamma>'_eq show ?thesis by simp
next
  case (S_Assign_Computed_Scalar e X \<Sigma>1 s' x)
  from assms(1) S_Assign_Computed_Scalar(1) have "has_type_s \<Gamma> (SAssign x e) \<Gamma>'" by simp
  then obtain \<tau> where hte: "has_type_e \<Gamma> e \<tau>" and \<Gamma>'_eq: "\<Gamma>' = \<Gamma>(x \<mapsto> \<tau>)"
    by (cases rule: has_type_s.cases) auto
  from T5_expr_pres[OF hte assms(2) S_Assign_Computed_Scalar(6)]
  have ext1: "\<Sigma> \<sqsubseteq> \<Sigma>1" and vtX: "val_has_type \<Sigma>1 (VScalar (SRV X)) \<tau>"
    and ag1: "state_agrees \<eta> \<Sigma>1 \<Gamma>" by auto
  from T1_rv_unique[OF vtX] have \<tau>_eq: "\<tau> = TScalar TDist" .
  from ag1 have wf1: "wf_table \<Sigma>1" unfolding state_agrees_def by simp
  from T4_reprep[OF wf1 _ S_Assign_Computed_Scalar(7) S_Assign_Computed_Scalar(3)] vtX \<tau>_eq
  have wf': "wf_table \<Sigma>'" and ext2: "\<Sigma>1 \<sqsubseteq> \<Sigma>'"
    and vts: "val_has_type \<Sigma>' (VScalar (SRV (proj_inst s'))) (TScalar TDist)" by auto
  from T2_agrees[OF wf' ext2 ag1] have ag': "state_agrees \<eta> \<Sigma>' \<Gamma>" .
  from state_agrees_upd[OF ag' vts] table_ext_trans[OF ext1 ext2]
    S_Assign_Computed_Scalar(2) \<Gamma>'_eq \<tau>_eq
  show ?thesis by simp
next
  case (S_Assign_Vector es as x)
  from assms(1) S_Assign_Vector(1) have "has_type_s \<Gamma> (SAssign x (EVec es)) \<Gamma>'" by simp
  then obtain \<tau> where hte: "has_type_e \<Gamma> (EVec es) \<tau>" and \<Gamma>'_eq: "\<Gamma>' = \<Gamma>(x \<mapsto> \<tau>)"
    by (cases rule: has_type_s.cases) auto
  from hte obtain \<alpha>s where \<tau>_eq: "\<tau> = TVec \<alpha>s"
    and htes: "list_all2 (\<lambda>e \<alpha>. has_type_e \<Gamma> e (TScalar \<alpha>)) es \<alpha>s"
    by (cases rule: has_type_e.cases) auto
  from T6_eval_vec_assign[OF S_Assign_Vector(4) htes assms(2)]
  have ext: "\<Sigma> \<sqsubseteq> \<Sigma>'" and las: "list_all2 (scalar_has_type \<Sigma>') as \<alpha>s"
    and ag': "state_agrees \<eta> \<Sigma>' \<Gamma>" by auto
  from list_all2_lengthD[OF htes] list_all2_lengthD[OF las] S_Assign_Vector(3)
  have "as \<noteq> []" by auto
  then have vt: "val_has_type \<Sigma>' (VVec as) (TVec \<alpha>s)" using las by simp
  from state_agrees_upd[OF ag' vt] ext S_Assign_Vector(2) \<Gamma>'_eq \<tau>_eq show ?thesis by simp
next
  case (S_Assign_Computed_Vector e1 w \<Sigma>1 e2 u \<Sigma>0 bop cs cs' x)
  from assms(1) S_Assign_Computed_Vector(1)
  have "has_type_s \<Gamma> (SAssign x (EOp bop e1 e2)) \<Gamma>'" by simp
  then obtain \<tau> where hte: "has_type_e \<Gamma> (EOp bop e1 e2) \<tau>" and \<Gamma>'_eq: "\<Gamma>' = \<Gamma>(x \<mapsto> \<tau>)"
    by (cases rule: has_type_s.cases) auto
  from hte obtain \<tau>1 \<tau>2 where
    ht1: "has_type_e \<Gamma> e1 \<tau>1" and ht2: "has_type_e \<Gamma> e2 \<tau>2" and top: "T_op bop \<tau>1 \<tau>2 = Some \<tau>"
    by (cases rule: has_type_e.cases) auto
  from T5_expr_pres[OF ht1 assms(2) S_Assign_Computed_Vector(3)]
  have ext1: "\<Sigma> \<sqsubseteq> \<Sigma>1" and vtw: "val_has_type \<Sigma>1 w \<tau>1" and ag1: "state_agrees \<eta> \<Sigma>1 \<Gamma>" by auto
  from T5_expr_pres[OF ht2 ag1 S_Assign_Computed_Vector(4)]
  have ext2: "\<Sigma>1 \<sqsubseteq> \<Sigma>0" and vtu: "val_has_type \<Sigma>0 u \<tau>2" and ag0: "state_agrees \<eta> \<Sigma>0 \<Gamma>" by auto
  from T2_val[OF ext2 vtw] have vtw0: "val_has_type \<Sigma>0 w \<tau>1" .
  from vec_op_scalars_eq_op_val[OF S_Assign_Computed_Vector(5)]
  have op_eq: "op_val w bop u = Some (VVec cs)" .
  from T3_op_typing[OF vtw0 vtu top op_eq] have vtcs: "val_has_type \<Sigma>0 (VVec cs) \<tau>" .
  then obtain \<alpha>s where \<tau>_eq: "\<tau> = TVec \<alpha>s" and ne_cs: "cs \<noteq> []"
    and lcs: "list_all2 (scalar_has_type \<Sigma>0) cs \<alpha>s"
    by (cases \<tau>) auto
  from ag0 have wf0: "wf_table \<Sigma>0" unfolding state_agrees_def by simp
  from T4_reprep_vec[OF S_Assign_Computed_Vector(6) wf0 lcs]
  have wf': "wf_table \<Sigma>'" and ext3: "\<Sigma>0 \<sqsubseteq> \<Sigma>'"
    and lcs': "list_all2 (scalar_has_type \<Sigma>') cs' \<alpha>s" by auto
  from list_all2_lengthD[OF lcs] list_all2_lengthD[OF lcs'] ne_cs
  have "cs' \<noteq> []" by auto
  then have vtcs': "val_has_type \<Sigma>' (VVec cs') (TVec \<alpha>s)" using lcs' by simp
  from T2_agrees[OF wf' ext3 ag0] have ag': "state_agrees \<eta> \<Sigma>' \<Gamma>" .
  from state_agrees_upd[OF ag' vtcs']
    table_ext_trans[OF table_ext_trans[OF ext1 ext2] ext3]
    S_Assign_Computed_Vector(2) \<Gamma>'_eq \<tau>_eq
  show ?thesis by simp
next
  case (S_Update x a e b bop u)
  from assms(1) S_Update(1) have "has_type_s \<Gamma> (SUpdate x bop e) \<Gamma>'" by simp
  then obtain \<tau>x \<sigma> \<tau> where
    gx: "\<Gamma> x = Some \<tau>x" and hte: "has_type_e \<Gamma> e \<sigma>" and top: "T_op bop \<tau>x \<sigma> = Some \<tau>"
    and \<Gamma>'_eq: "\<Gamma>' = \<Gamma>(x \<mapsto> \<tau>)"
    by (cases rule: has_type_s.cases) auto
  from assms(2) gx S_Update(3) have vta: "val_has_type \<Sigma> a \<tau>x"
    unfolding state_agrees_def by fastforce
  from T5_expr_pres[OF hte assms(2) S_Update(4)]
  have ext: "\<Sigma> \<sqsubseteq> \<Sigma>'" and vtb: "val_has_type \<Sigma>' b \<sigma>" and ag': "state_agrees \<eta> \<Sigma>' \<Gamma>" by auto
  from T2_val[OF ext vta] have vta': "val_has_type \<Sigma>' a \<tau>x" .
  from T3_op_typing[OF vta' vtb top S_Update(5)] have vtu: "val_has_type \<Sigma>' u \<tau>" .
  from state_agrees_upd[OF ag' vtu] ext S_Update(2) \<Gamma>'_eq show ?thesis by simp
next
  case (S_Expr e v)
  from assms(1) S_Expr(1) have "has_type_s \<Gamma> (SExpr e) \<Gamma>'" by simp
  then obtain \<tau> where hte: "has_type_e \<Gamma> e \<tau>" and \<Gamma>'_eq: "\<Gamma>' = \<Gamma>"
    by (cases rule: has_type_s.cases) auto
  from T5_expr_pres[OF hte assms(2) S_Expr(3)] S_Expr(2) \<Gamma>'_eq show ?thesis by simp
qed

section \<open>T7: Output Law\<close>

lemma T7_output_law:
  assumes "wf_state \<eta> \<Sigma>" "eval_p \<eta> \<Sigma> p \<rho>"
  shows "is_err_law \<rho>"
  using assms(2,1)
proof (induction rule: eval_p.induct)
  case (P_Return \<eta> \<Sigma> e a \<Sigma>1)
  from E1_eval_e[OF P_Return.prems P_Return.hyps]
  have wf1: "wf_table \<Sigma>1" and wf_a: "wf_scalar a" by auto
  from is_err_law_out_law[OF wf1 wf_a] show ?case .
next
  case (P_Seq \<eta> \<Sigma> s \<eta>1 \<Sigma>1 p \<rho>)
  from E1_eval_s[OF P_Seq.prems P_Seq.hyps(1)] have "wf_state \<eta>1 \<Sigma>1" by simp
  from P_Seq.IH[OF this] show ?case .
qed

end
