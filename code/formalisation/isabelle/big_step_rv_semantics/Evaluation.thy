theory Evaluation
  imports BigStep Foundations
begin

section \<open>E1: Tables Grow and Values Stay Readable\<close>

lemma E1_op:
  assumes "finite T" "wf_val a" "wf_val b"
    "reads_only_val T a" "reads_only_val T b"
    "op_val a bop b = Some v"
  shows "wf_val v \<and> reads_only_val T v"
  using assms(2-6)
proof (cases "(a, bop, b)" rule: op_val.cases)
  case (1 sa bop' sb)
  then have "v = VScalar (op_scalar sa bop' sb)"
    and wf: "wf_scalar sa" "wf_scalar sb"
    and ro: "reads_only_scalar T sa" "reads_only_scalar T sb"
    using assms(2-6) by simp_all
  from F3_op_RV[OF assms(1) assms(1) wf ro, of bop'] \<open>v = VScalar (op_scalar sa bop' sb)\<close>
  show ?thesis by simp
next
  case (2 vs ws)
  then have ne: "vs \<noteq> []" and len: "length vs = length ws"
    and v_eq: "v = VVec (map2 (\<lambda>x y. op_scalar x Add y) vs ws)"
    and wf: "\<forall>x \<in> set vs. wf_scalar x" "\<forall>y \<in> set ws. wf_scalar y"
    and ro: "\<forall>x \<in> set vs. reads_only_scalar T x" "\<forall>y \<in> set ws. reads_only_scalar T y"
    using assms(2-6) by (auto split: if_splits)
  have "\<forall>z \<in> set (map2 (\<lambda>x y. op_scalar x Add y) vs ws). wf_scalar z \<and> reads_only_scalar T z"
  proof
    fix z assume "z \<in> set (map2 (\<lambda>x y. op_scalar x Add y) vs ws)"
    then obtain i where i: "i < length vs" "i < length ws"
      and z_eq: "z = op_scalar (vs ! i) Add (ws ! i)"
      by (auto simp: in_set_conv_nth)
    from i wf ro have "wf_scalar (vs ! i)" "wf_scalar (ws ! i)"
      "reads_only_scalar T (vs ! i)" "reads_only_scalar T (ws ! i)"
      by auto
    from F3_op_RV[OF assms(1) assms(1) this, of Add] z_eq
    show "wf_scalar z \<and> reads_only_scalar T z" by simp
  qed
  with ne len v_eq show ?thesis by auto
next
  case (3 vs ws)
  then have ne: "vs \<noteq> []" and len: "length vs = length ws"
    and v_eq: "v = VVec (map2 (\<lambda>x y. op_scalar x Sub y) vs ws)"
    and wf: "\<forall>x \<in> set vs. wf_scalar x" "\<forall>y \<in> set ws. wf_scalar y"
    and ro: "\<forall>x \<in> set vs. reads_only_scalar T x" "\<forall>y \<in> set ws. reads_only_scalar T y"
    using assms(2-6) by (auto split: if_splits)
  have "\<forall>z \<in> set (map2 (\<lambda>x y. op_scalar x Sub y) vs ws). wf_scalar z \<and> reads_only_scalar T z"
  proof
    fix z assume "z \<in> set (map2 (\<lambda>x y. op_scalar x Sub y) vs ws)"
    then obtain i where i: "i < length vs" "i < length ws"
      and z_eq: "z = op_scalar (vs ! i) Sub (ws ! i)"
      by (auto simp: in_set_conv_nth)
    from i wf ro have "wf_scalar (vs ! i)" "wf_scalar (ws ! i)"
      "reads_only_scalar T (vs ! i)" "reads_only_scalar T (ws ! i)"
      by auto
    from F3_op_RV[OF assms(1) assms(1) this, of Sub] z_eq
    show "wf_scalar z \<and> reads_only_scalar T z" by simp
  qed
  with ne len v_eq show ?thesis by auto
next
  case (4 vs c)
  then have ne: "vs \<noteq> []"
    and v_eq: "v = VVec (map (\<lambda>x. op_scalar x Mul c) vs)"
    and wf: "\<forall>x \<in> set vs. wf_scalar x" "wf_scalar c"
    and ro: "\<forall>x \<in> set vs. reads_only_scalar T x" "reads_only_scalar T c"
    using assms(2-6) by (auto split: if_splits)
  have "\<forall>x \<in> set vs. wf_scalar (op_scalar x Mul c) \<and> reads_only_scalar T (op_scalar x Mul c)"
    using wf ro F3_op_RV[OF assms(1) assms(1)] by auto
  with ne v_eq show ?thesis by auto
next
  case (5 c vs)
  then have ne: "vs \<noteq> []"
    and v_eq: "v = VVec (map (\<lambda>x. op_scalar x Mul c) vs)"
    and wf: "\<forall>x \<in> set vs. wf_scalar x" "wf_scalar c"
    and ro: "\<forall>x \<in> set vs. reads_only_scalar T x" "reads_only_scalar T c"
    using assms(2-6) by (auto split: if_splits)
  have "\<forall>x \<in> set vs. wf_scalar (op_scalar x Mul c) \<and> reads_only_scalar T (op_scalar x Mul c)"
    using wf ro F3_op_RV[OF assms(1) assms(1)] by auto
  with ne v_eq show ?thesis by auto
next
  case (6 vs c)
  then have ne: "vs \<noteq> []"
    and v_eq: "v = VVec (map (\<lambda>x. op_scalar x Div c) vs)"
    and wf: "\<forall>x \<in> set vs. wf_scalar x" "wf_scalar c"
    and ro: "\<forall>x \<in> set vs. reads_only_scalar T x" "reads_only_scalar T c"
    using assms(2-6) by (auto split: if_splits)
  have "\<forall>x \<in> set vs. wf_scalar (op_scalar x Div c) \<and> reads_only_scalar T (op_scalar x Div c)"
    using wf ro F3_op_RV[OF assms(1) assms(1)] by auto
  with ne v_eq show ?thesis by auto
next
  case (7 vs ws)
  then have ne: "vs \<noteq> []" and len: "length vs = length ws"
    and wf_vs: "\<forall>x \<in> set vs. wf_scalar x \<and> reads_only_scalar T x"
    and wf_ws: "\<forall>y \<in> set ws. wf_scalar y \<and> reads_only_scalar T y"
    and op_eq: "op_val (VVec vs) Mul (VVec ws) = Some v"
    using assms(2-6) by (auto split: if_splits)
  from op_eq ne len obtain r where v_eq: "v = VScalar r"
    by (auto split: if_splits)
  from F3_op_Dot[OF assms(1) assms(1) ne len wf_vs wf_ws] op_eq v_eq
  show ?thesis by simp
qed simp_all

lemma E1_new_inst:
  assumes "wf_table \<Sigma>" "is_err_law \<nu>" "s = fresh_inst \<Sigma>" "\<Sigma>' = \<Sigma>(s \<mapsto> \<nu>)"
  shows "wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and>
         is_rv (proj_inst s) \<and> reads_only_rv (dom \<Sigma>') (proj_inst s) \<and>
         (\<forall>v. reads_only_val (dom \<Sigma>) v \<longrightarrow> reads_only_val (dom \<Sigma>') v)"
proof -
  from assms(1) have fin: "finite (dom \<Sigma>)" unfolding wf_table_def by simp
  from fresh_inst_notin_dom[OF fin] assms(3) have not_in: "s \<notin> dom \<Sigma>" by simp
  from F4_ext_single[OF assms(1) not_in assms(2)] assms(4)
  have wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'" by auto
  from F4_proj_rv[of s] have rv: "is_rv (proj_inst s)" and ro_s: "reads_only_rv {s} (proj_inst s)"
    by auto
  have "{s} \<subseteq> dom \<Sigma>'" using assms(4) by simp
  from F1_enlarge_rv[OF ro_s this] have ro': "reads_only_rv (dom \<Sigma>') (proj_inst s)" .
  from table_ext_dom[OF ext] F1_enlarge
  have lift: "\<forall>v. reads_only_val (dom \<Sigma>) v \<longrightarrow> reads_only_val (dom \<Sigma>') v" by blast
  from wf' ext rv ro' lift show ?thesis by simp
qed

lemma wf_state_ext:
  assumes "wf_state \<eta> \<Sigma>" "wf_table \<Sigma>'" "\<Sigma> \<sqsubseteq> \<Sigma>'"
  shows "wf_state \<eta> \<Sigma>'"
  using assms table_ext_dom[OF assms(3)] F1_enlarge
  unfolding wf_state_def by blast

lemma wf_state_upd:
  assumes "wf_state \<eta> \<Sigma>" "wf_val v" "reads_only_val (dom \<Sigma>) v"
  shows "wf_state (\<eta>(x \<mapsto> v)) \<Sigma>"
  using assms unfolding wf_state_def by auto

lemma E1_eval_e_mutual:
  shows "eval_e \<eta> \<Sigma> e v \<Sigma>' \<Longrightarrow> wf_state \<eta> \<Sigma> \<Longrightarrow>
           wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and> wf_val v \<and> reads_only_val (dom \<Sigma>') v"
    and "eval_e_list \<eta>2 \<Sigma>2 es as \<Sigma>2' \<Longrightarrow> wf_state \<eta>2 \<Sigma>2 \<Longrightarrow>
           wf_table \<Sigma>2' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2' \<and> (\<forall>a \<in> set as. wf_scalar a \<and> reads_only_scalar (dom \<Sigma>2') a) \<and>
           length as = length es"
proof (induction rule: eval_e_eval_e_list.inducts)
  case (E_Real \<eta> \<Sigma> n)
  then show ?case unfolding wf_state_def by simp
next
  case (E_Var \<eta> x v \<Sigma>)
  then show ?case unfolding wf_state_def by simp
next
  case (E_Dist \<nu> s \<Sigma> \<eta>)
  from E_Dist.prems have wf: "wf_table \<Sigma>" unfolding wf_state_def by simp
  from is_err_law_embed_real_law[OF E_Dist.hyps(1)] have err: "is_err_law (embed_real_law \<nu>)" .
  from E1_new_inst[OF wf err E_Dist.hyps(2) refl] show ?case
    by (simp add: fun_upd_def[symmetric])
next
  case (E_Op \<eta> \<Sigma> e1 v1 \<Sigma>1 e2 v2 \<Sigma>2 bop v)
  from E_Op.IH(1)[OF E_Op.prems]
  have wf1: "wf_table \<Sigma>1" and ext1: "\<Sigma> \<sqsubseteq> \<Sigma>1"
    and wf_v1: "wf_val v1" and ro_v1: "reads_only_val (dom \<Sigma>1) v1" by auto
  from wf_state_ext[OF E_Op.prems wf1 ext1] have st1: "wf_state \<eta> \<Sigma>1" .
  from E_Op.IH(2)[OF st1]
  have wf2: "wf_table \<Sigma>2" and ext2: "\<Sigma>1 \<sqsubseteq> \<Sigma>2"
    and wf_v2: "wf_val v2" and ro_v2: "reads_only_val (dom \<Sigma>2) v2" by auto
  from table_ext_trans[OF ext1 ext2] have ext: "\<Sigma> \<sqsubseteq> \<Sigma>2" .
  from F1_enlarge[OF ro_v1 table_ext_dom[OF ext2]] have ro_v1': "reads_only_val (dom \<Sigma>2) v1" .
  from wf2 have fin2: "finite (dom \<Sigma>2)" unfolding wf_table_def by simp
  from E1_op[OF fin2 wf_v1 wf_v2 ro_v1' ro_v2 E_Op.hyps(3)]
  have "wf_val v \<and> reads_only_val (dom \<Sigma>2) v" .
  with wf2 ext show ?case by simp
next
  case (E_Vector es \<eta> \<Sigma> as \<Sigma>')
  from E_Vector.IH[OF E_Vector.prems] E_Vector.hyps(1)
  show ?case by auto
next
  case (E_Dist_Indep \<eta> \<Sigma> e X \<Sigma>1 s)
  from E_Dist_Indep.IH[OF E_Dist_Indep.prems]
  have wf1: "wf_table \<Sigma>1" and ext1: "\<Sigma> \<sqsubseteq> \<Sigma>1" and wf_X: "wf_scalar (SRV X)" by auto
  from is_err_law_out_law[OF wf1 wf_X] have err: "is_err_law (out_law \<Sigma>1 (SRV X))" .
  from E1_new_inst[OF wf1 err E_Dist_Indep.hyps(2) refl]
  have wf': "wf_table (\<Sigma>1(s \<mapsto> out_law \<Sigma>1 (SRV X)))"
    and ext2: "\<Sigma>1 \<sqsubseteq> \<Sigma>1(s \<mapsto> out_law \<Sigma>1 (SRV X))"
    and rv: "is_rv (proj_inst s)"
    and ro: "reads_only_rv (dom (\<Sigma>1(s \<mapsto> out_law \<Sigma>1 (SRV X)))) (proj_inst s)" by auto
  from table_ext_trans[OF ext1 ext2] wf' rv ro show ?case
    by (simp add: fun_upd_def[symmetric])
next
  case (E_List_Nil \<eta> \<Sigma>)
  then show ?case unfolding wf_state_def by simp
next
  case (E_List_Cons \<eta> \<Sigma> e a \<Sigma>1 es as \<Sigma>')
  from E_List_Cons.IH(1)[OF E_List_Cons.prems]
  have wf1: "wf_table \<Sigma>1" and ext1: "\<Sigma> \<sqsubseteq> \<Sigma>1"
    and wf_a: "wf_scalar a" and ro_a: "reads_only_scalar (dom \<Sigma>1) a" by auto
  from wf_state_ext[OF E_List_Cons.prems wf1 ext1] have st1: "wf_state \<eta> \<Sigma>1" .
  from E_List_Cons.IH(2)[OF st1]
  have wf': "wf_table \<Sigma>'" and ext2: "\<Sigma>1 \<sqsubseteq> \<Sigma>'"
    and all_as: "\<forall>b \<in> set as. wf_scalar b \<and> reads_only_scalar (dom \<Sigma>') b"
    and len: "length as = length es" by auto
  from F1_enlarge_scalar[OF ro_a table_ext_dom[OF ext2]] have ro_a': "reads_only_scalar (dom \<Sigma>') a" .
  from table_ext_trans[OF ext1 ext2] wf' wf_a ro_a' all_as len
  show ?case by simp
qed

lemma E1_eval_e:
  assumes "wf_state \<eta> \<Sigma>" "eval_e \<eta> \<Sigma> e v \<Sigma>'"
  shows "wf_table \<Sigma>' \<and> \<Sigma> \<sqsubseteq> \<Sigma>' \<and> wf_val v \<and> reads_only_val (dom \<Sigma>') v"
  using E1_eval_e_mutual(1)[OF assms(2) assms(1)] .

lemma E1_eval_s:
  assumes "wf_state \<eta> \<Sigma>" "eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>'"
  shows "\<Sigma> \<sqsubseteq> \<Sigma>' \<and> wf_state \<eta>' \<Sigma>'"
  using assms(2,1)
proof (cases rule: eval_s.cases)
  case (S_Assign e v x)
  from E1_eval_e[OF assms(1) S_Assign(3)]
  have wf1: "wf_table \<Sigma>'" and ext1: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and wf_v: "wf_val v" and ro_v: "reads_only_val (dom \<Sigma>') v" by auto
  from wf_state_upd[OF wf_state_ext[OF assms(1) wf1 ext1] wf_v ro_v] ext1 S_Assign(2)
  show ?thesis by simp
next
  case (S_Update x a e b bop u)
  from assms(1) S_Update(3) have wf_a: "wf_val a" and ro_a: "reads_only_val (dom \<Sigma>) a"
    unfolding wf_state_def by auto
  from E1_eval_e[OF assms(1) S_Update(4)]
  have wf1: "wf_table \<Sigma>'" and ext1: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and wf_b: "wf_val b" and ro_b: "reads_only_val (dom \<Sigma>') b" by auto
  from F1_enlarge[OF ro_a table_ext_dom[OF ext1]] have ro_a': "reads_only_val (dom \<Sigma>') a" .
  from wf1 have fin1: "finite (dom \<Sigma>')" unfolding wf_table_def by simp
  from E1_op[OF fin1 wf_a wf_b ro_a' ro_b S_Update(5)]
  have wf_u: "wf_val u" and ro_u: "reads_only_val (dom \<Sigma>') u" by auto
  from wf_state_upd[OF wf_state_ext[OF assms(1) wf1 ext1] wf_u ro_u] ext1 S_Update(2)
  show ?thesis by simp
next
  case (S_Expr e v)
  from E1_eval_e[OF assms(1) S_Expr(3)]
  have wf1: "wf_table \<Sigma>'" and ext1: "\<Sigma> \<sqsubseteq> \<Sigma>'" by auto
  from wf_state_ext[OF assms(1) wf1 ext1] ext1 S_Expr(2)
  show ?thesis by simp
qed

section \<open>E2: Evaluation Reads Only the Names It Mentions\<close>

lemma E2_eval_e_names_dir:
  shows "eval_e \<eta> \<Sigma> e v \<Sigma>' \<Longrightarrow> (\<forall>y \<in> expr_names e. \<eta> y = \<eta>' y) \<Longrightarrow> eval_e \<eta>' \<Sigma> e v \<Sigma>'"
    and "eval_e_list \<eta>2 \<Sigma>2 es as \<Sigma>2' \<Longrightarrow> (\<forall>e \<in> set es. \<forall>y \<in> expr_names e. \<eta>2 y = \<eta>' y) \<Longrightarrow>
           eval_e_list \<eta>' \<Sigma>2 es as \<Sigma>2'"
  by (induction rule: eval_e_eval_e_list.inducts) (auto simp del: out_law.simps intro: eval_e_eval_e_list.intros)

lemma E2_eval_e_names:
  assumes "\<forall>y \<in> expr_names e. \<eta> y = \<eta>' y"
  shows "eval_e \<eta> \<Sigma> e v \<Sigma>' \<longleftrightarrow> eval_e \<eta>' \<Sigma> e v \<Sigma>'"
  using assms E2_eval_e_names_dir(1)[of \<eta> \<Sigma> e v \<Sigma>' \<eta>']
    E2_eval_e_names_dir(1)[of \<eta>' \<Sigma> e v \<Sigma>' \<eta>]
  by auto

end
