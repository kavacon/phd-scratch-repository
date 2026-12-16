theory SymMatch
  imports SymTerm
begin

section \<open>Commutative Leaf-Instance Bijection Matching and Soundness\<close>

text \<open>
  Executable bijection-matching checker (\<open>match_leaf\<close>, \<open>match_pairs\<close>,
  \<open>match_sym_scalar\<close>) over symbolic RV DAGs supporting commutative
  addition and multiplication, together with marginal law-equivalence soundness
  (\<open>match_sym_scalar_sound\<close>) via \<open>HistoryReplay.replay_rv_marginal\<close>.
\<close>

definition is_comm_op :: "binop \<Rightarrow> bool" where
  "is_comm_op bop \<longleftrightarrow> (bop = Add \<or> bop = Mul)"

lemma strict_op_comm:
  "is_comm_op bop \<Longrightarrow> strict_op bop x y = strict_op bop y x"
  by (auto simp: is_comm_op_def strict_op_Add_comm strict_op_Mul_comm)

fun match_leaf :: "string list \<Rightarrow> string list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list option" where
  "match_leaf laws1 laws2 i j env =
     (if i < length laws1 \<and> j < length laws2 \<and> laws1 ! i = laws2 ! j then
        (case map_of env i of
           Some j' \<Rightarrow> if j' = j then Some env else None
         | None \<Rightarrow>
             if j \<in> set (map snd env) then None
             else Some ((i, j) # env))
      else None)"

definition sym_weight :: "sym_scalar \<Rightarrow> nat" where
  "sym_weight s = 2 * size s + 1"

lemma sym_weight_simps[simp]:
  "sym_weight (SymRat r) = 1"
  "sym_weight (SymLeaf i) = 1"
  "sym_weight (SymOp bop a b) = sym_weight a + sym_weight b + 1"
  by (simp_all add: sym_weight_def)

lemma sum_list_map2_weight_le[simp]:
  "sum_list (map2 (\<lambda>s1 _. sym_weight s1) xs ys) \<le> sum_list (map sym_weight xs)"
  by (induction xs ys rule: list_induct2') simp_all

lemma sum_list_sym_weight_dot_lt:
  "sum_list (map sym_weight xs) + sum_list (map sym_weight ys) < sym_weight (SymDot xs ys)"
proof -
  have wx: "sum_list (map sym_weight xs) \<le> 2 * size_list size xs"
    by (induction xs) (simp_all add: sym_weight_def)
  have wy: "sum_list (map sym_weight ys) \<le> 2 * size_list size ys"
    by (induction ys) (simp_all add: sym_weight_def)
  show ?thesis
    using wx wy by (simp add: sym_weight_def)
qed

lemma sum_list_map2_sym_weight_dot_lt[simp]:
  "sum_list (map2 (\<lambda>s1 _. sym_weight s1) xs1 xs2) +
   sum_list (map2 (\<lambda>s1 _. sym_weight s1) ys1 ys2) < sym_weight (SymDot xs1 ys1)"
  by (rule le_less_trans[OF add_mono[OF sum_list_map2_weight_le sum_list_map2_weight_le] sum_list_sym_weight_dot_lt])

function (sequential) match_pairs ::
  "string list \<Rightarrow> string list \<Rightarrow> (sym_scalar \<times> sym_scalar) list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> bool" where
  "match_pairs _ _ [] _ = True"
| "match_pairs laws1 laws2 ((SymRat r1, SymRat r2) # rest) env =
     (r1 = r2 \<and> match_pairs laws1 laws2 rest env)"
| "match_pairs laws1 laws2 ((SymLeaf i, SymLeaf j) # rest) env =
     (case match_leaf laws1 laws2 i j env of
        Some env' \<Rightarrow> match_pairs laws1 laws2 rest env'
      | None \<Rightarrow> False)"
| "match_pairs laws1 laws2 ((SymOp op1 a1 b1, SymOp op2 a2 b2) # rest) env =
     (op1 = op2 \<and>
      (match_pairs laws1 laws2 ((a1, a2) # (b1, b2) # rest) env \<or>
       (is_comm_op op1 \<and> match_pairs laws1 laws2 ((a1, b2) # (b1, a2) # rest) env)))"
| "match_pairs laws1 laws2 ((SymDot xs1 ys1, SymDot xs2 ys2) # rest) env =
     (length xs1 = length xs2 \<and> length ys1 = length ys2 \<and>
      match_pairs laws1 laws2 (zip xs1 xs2 @ zip ys1 ys2 @ rest) env)"
| "match_pairs _ _ (_ # _) _ = False"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure (\<lambda>(_, _, ps, _). sum_list (map (\<lambda>(s1, _). sym_weight s1) ps))")
     auto

definition match_sym_scalar :: "string list \<Rightarrow> string list \<Rightarrow> sym_scalar \<Rightarrow> sym_scalar \<Rightarrow> bool" where
  "match_sym_scalar laws1 laws2 s1 s2 \<longleftrightarrow> match_pairs laws1 laws2 [(s1, s2)] []"

definition wf_match_env :: "string list \<Rightarrow> string list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> bool" where
  "wf_match_env laws1 laws2 env \<longleftrightarrow>
     distinct (map fst env) \<and> distinct (map snd env) \<and>
     (\<forall>p \<in> set env. fst p < length laws1 \<and> snd p < length laws2 \<and> laws1 ! (fst p) = laws2 ! (snd p))"

lemma match_leaf_wf:
  assumes "wf_match_env laws1 laws2 env"
    and "match_leaf laws1 laws2 i j env = Some env'"
  shows "wf_match_env laws1 laws2 env' \<and> set env \<subseteq> set env' \<and> (i, j) \<in> set env'"
  using assms
  by (auto simp: wf_match_env_def domIff dest: map_of_SomeD split: if_splits option.splits)

definition match_rel :: "(nat \<times> nat) list \<Rightarrow> sym_scalar \<times> sym_scalar \<Rightarrow> bool" where
  "match_rel env_full p \<longleftrightarrow>
     sym_leaves (fst p) \<subseteq> fst ` set env_full \<and>
     (sym_has_leaf (snd p) \<longleftrightarrow> sym_has_leaf (fst p)) \<and>
     (\<forall>\<omega>. eval_sym_err (snd p) \<omega> =
          eval_sym_err (fst p) (\<lambda>t. \<omega> (case map_of env_full t of Some j \<Rightarrow> j | None \<Rightarrow> 0)))"

lemma bex_eq_of_nth_eq:
  assumes "length xs = length ys"
    and "\<And>k. k < length xs \<Longrightarrow> P (ys ! k) \<longleftrightarrow> P (xs ! k)"
  shows "(\<exists>y \<in> set ys. P y) \<longleftrightarrow> (\<exists>x \<in> set xs. P x)"
proof
  assume "\<exists>y \<in> set ys. P y"
  then obtain k where "k < length ys" "P (ys ! k)" by (metis in_set_conv_nth)
  with assms show "\<exists>x \<in> set xs. P x" by (intro bexI[of _ "xs ! k"]) (simp_all add: nth_mem)
next
  assume "\<exists>x \<in> set xs. P x"
  then obtain k where "k < length xs" "P (xs ! k)" by (metis in_set_conv_nth)
  with assms show "\<exists>y \<in> set ys. P y" by (intro bexI[of _ "ys ! k"]) (simp_all add: nth_mem)
qed

lemma match_pairs_sound:
  assumes "wf_match_env laws1 laws2 env"
    and "match_pairs laws1 laws2 ps env"
  shows "\<exists>env_full. wf_match_env laws1 laws2 env_full \<and>
           set env \<subseteq> set env_full \<and>
           (\<forall>p \<in> set ps. match_rel env_full p)"
  using assms
proof (induction laws1 laws2 ps env rule: match_pairs.induct)
  case (1 laws1 laws2 env)
  then show ?case by auto
next
  case (2 laws1 laws2 r1 r2 rest env)
  from "2.prems"(2) have r_eq: "r1 = r2" and m_rest: "match_pairs laws1 laws2 rest env" by simp_all
  from "2.IH"[OF "2.prems"(1) m_rest] obtain env_full where
    wff: "wf_match_env laws1 laws2 env_full" and
    subf: "set env \<subseteq> set env_full" and
    rest_ok: "\<forall>p \<in> set rest. match_rel env_full p"
    by blast
  have head_ok: "match_rel env_full (SymRat r1, SymRat r2)"
    using r_eq by (simp add: match_rel_def)
  from wff subf head_ok rest_ok show ?case
    by (intro exI[of _ env_full]) auto
next
  case (3 laws1 laws2 i j rest env)
  from "3.prems"(2) obtain env' where
    ml: "match_leaf laws1 laws2 i j env = Some env'" and
    m_rest: "match_pairs laws1 laws2 rest env'"
    by (auto split: option.splits)
  from match_leaf_wf[OF "3.prems"(1) ml]
  have wf': "wf_match_env laws1 laws2 env'" and sub': "set env \<subseteq> set env'" and ij: "(i, j) \<in> set env'"
    by blast+
  from "3.IH"[OF ml wf' m_rest] obtain env_full where
    wff: "wf_match_env laws1 laws2 env_full" and
    subf: "set env' \<subseteq> set env_full" and
    rest_ok: "\<forall>p \<in> set rest. match_rel env_full p"
    by blast
  from ij subf have ijf: "(i, j) \<in> set env_full" by blast
  from wff have df: "distinct (map fst env_full)" by (simp add: wf_match_env_def)
  from map_of_is_SomeI[OF df ijf] have m_i: "map_of env_full i = Some j" .
  have sub_env: "set env \<subseteq> set env_full" using sub' subf by blast
  have head_ok: "match_rel env_full (SymLeaf i, SymLeaf j)"
    using ijf m_i by (force simp: match_rel_def)
  from wff sub_env head_ok rest_ok show ?case
    by (intro exI[of _ env_full]) auto
next
  case (4 laws1 laws2 op1 a1 b1 op2 a2 b2 rest env)
  from "4.prems"(2) have op_eq: "op1 = op2"
    and branches: "match_pairs laws1 laws2 ((a1, a2) # (b1, b2) # rest) env \<or>
                   (is_comm_op op1 \<and> match_pairs laws1 laws2 ((a1, b2) # (b1, a2) # rest) env)"
    by auto
  from branches show ?case
  proof
    assume m1: "match_pairs laws1 laws2 ((a1, a2) # (b1, b2) # rest) env"
    from "4.IH"(1)[OF "4.prems"(1) m1] obtain env_full where
      wff: "wf_match_env laws1 laws2 env_full" and
      subf: "set env \<subseteq> set env_full" and
      all_ok: "\<forall>p \<in> set ((a1, a2) # (b1, b2) # rest). match_rel env_full p"
      by blast
    have ha: "match_rel env_full (a1, a2)" and hb: "match_rel env_full (b1, b2)"
      using all_ok by simp_all
    have head_ok: "match_rel env_full (SymOp op1 a1 b1, SymOp op2 a2 b2)"
      using ha hb op_eq by (auto simp: match_rel_def)
    from wff subf head_ok all_ok show ?thesis
      by (intro exI[of _ env_full]) auto
  next
    assume cm: "is_comm_op op1 \<and> match_pairs laws1 laws2 ((a1, b2) # (b1, a2) # rest) env"
    then have comm: "is_comm_op op1"
      and m2: "match_pairs laws1 laws2 ((a1, b2) # (b1, a2) # rest) env"
      by blast+
    from "4.IH"(2)[OF "4.prems"(1) m2] obtain env_full where
      wff: "wf_match_env laws1 laws2 env_full" and
      subf: "set env \<subseteq> set env_full" and
      all_ok: "\<forall>p \<in> set ((a1, b2) # (b1, a2) # rest). match_rel env_full p"
      by blast
    have ha: "match_rel env_full (a1, b2)" and hb: "match_rel env_full (b1, a2)"
      using all_ok by simp_all
    have head_ok: "match_rel env_full (SymOp op1 a1 b1, SymOp op2 a2 b2)"
      using ha hb op_eq strict_op_comm[OF comm]
      by (auto simp: match_rel_def disj_commute)
    from wff subf head_ok all_ok show ?thesis
      by (intro exI[of _ env_full]) auto
  qed
next
  case (5 laws1 laws2 xs1 ys1 xs2 ys2 rest env)
  from "5.prems"(2) have
    lx: "length xs1 = length xs2" and
    ly: "length ys1 = length ys2" and
    m_rest: "match_pairs laws1 laws2 (zip xs1 xs2 @ zip ys1 ys2 @ rest) env"
    by simp_all
  from "5.IH"[OF "5.prems"(1) m_rest] obtain env_full where
    wff: "wf_match_env laws1 laws2 env_full" and
    subf: "set env \<subseteq> set env_full" and
    all_ok: "\<forall>p \<in> set (zip xs1 xs2 @ zip ys1 ys2 @ rest). match_rel env_full p"
    by blast
  let ?\<sigma> = "\<lambda>t. (case map_of env_full t of Some j \<Rightarrow> j | None \<Rightarrow> 0)"
  have xs_k: "match_rel env_full (xs1 ! k, xs2 ! k)" if k: "k < length xs1" for k
  proof -
    from k lx have "(xs1 ! k, xs2 ! k) \<in> set (zip xs1 xs2)" by (auto simp: in_set_zip)
    with all_ok show ?thesis by auto
  qed
  have ys_k: "match_rel env_full (ys1 ! k, ys2 ! k)" if k: "k < length ys1" for k
  proof -
    from k ly have "(ys1 ! k, ys2 ! k) \<in> set (zip ys1 ys2)" by (auto simp: in_set_zip)
    with all_ok show ?thesis by auto
  qed
  have leaves_dot: "sym_leaves (SymDot xs1 ys1) \<subseteq> fst ` set env_full"
  proof (rule subsetI)
    fix t assume "t \<in> sym_leaves (SymDot xs1 ys1)"
    then obtain s where s_in: "s \<in> set xs1 \<or> s \<in> set ys1" and ts: "t \<in> sym_leaves s" by auto
    from s_in show "t \<in> fst ` set env_full"
    proof
      assume "s \<in> set xs1"
      then obtain i where "i < length xs1" "xs1 ! i = s" by (meson in_set_conv_nth)
      with xs_k ts show ?thesis by (auto simp: match_rel_def)
    next
      assume "s \<in> set ys1"
      then obtain i where "i < length ys1" "ys1 ! i = s" by (meson in_set_conv_nth)
      with ys_k ts show ?thesis by (auto simp: match_rel_def)
    qed
  qed
  have hl_dot: "sym_has_leaf (SymDot xs2 ys2) \<longleftrightarrow> sym_has_leaf (SymDot xs1 ys1)"
    using bex_eq_of_nth_eq[OF lx, of sym_has_leaf]
          bex_eq_of_nth_eq[OF ly, of sym_has_leaf]
          xs_k ys_k
    by (simp add: match_rel_def)
  have ev_dot: "eval_sym_err (SymDot xs2 ys2) \<omega> = eval_sym_err (SymDot xs1 ys1) (\<lambda>t. \<omega> (?\<sigma> t))"
    for \<omega>
  proof -
    have "map (\<lambda>a. eval_sym_err a \<omega>) xs2 = map (\<lambda>a. eval_sym_err a (\<lambda>t. \<omega> (?\<sigma> t))) xs1"
      using lx xs_k by (intro nth_equalityI) (simp_all add: match_rel_def)
    moreover have "map (\<lambda>b. eval_sym_err b \<omega>) ys2 = map (\<lambda>b. eval_sym_err b (\<lambda>t. \<omega> (?\<sigma> t))) ys1"
      using ly ys_k by (intro nth_equalityI) (simp_all add: match_rel_def)
    ultimately show ?thesis by simp
  qed
  have head_ok: "match_rel env_full (SymDot xs1 ys1, SymDot xs2 ys2)"
    using leaves_dot hl_dot ev_dot by (simp add: match_rel_def)
  from wff subf head_ok all_ok show ?case
    by (intro exI[of _ env_full]) auto
qed simp_all

theorem match_sym_scalar_sound:
  assumes wfl: "wf_law_env L"
    and sub1: "sym_leaves s1 \<subseteq> {..<length laws1}"
    and sub2: "sym_leaves s2 \<subseteq> {..<length laws2}"
    and m: "match_sym_scalar laws1 laws2 s1 s2"
  shows "out_law (table_of_laws L laws1) (sem_sym_scalar s1) =
         out_law (table_of_laws L laws2) (sem_sym_scalar s2)"
proof -
  have wf0: "wf_match_env laws1 laws2 []" by (simp add: wf_match_env_def)
  from match_pairs_sound[OF wf0 m[unfolded match_sym_scalar_def]] obtain env where
    wfe: "wf_match_env laws1 laws2 env" and
    mr: "match_rel env (s1, s2)"
    by auto
  from mr have
    sub_env: "sym_leaves s1 \<subseteq> fst ` set env" and
    hl_eq: "sym_has_leaf s2 \<longleftrightarrow> sym_has_leaf s1" and
    ev_eq: "\<And>\<omega>. eval_sym_err s2 \<omega> =
                 eval_sym_err s1 (\<lambda>t. \<omega> (case map_of env t of Some j \<Rightarrow> j | None \<Rightarrow> 0))"
    by (simp_all add: match_rel_def)
  let ?\<pi> = "\<lambda>i. case map_of env i of Some j \<Rightarrow> j | None \<Rightarrow> 0"
  show ?thesis
  proof (cases "sym_has_leaf s1")
    case False
    with hl_eq have nl2: "\<not> sym_has_leaf s2" by simp
    from ev_eq[of "\<lambda>_. None"] False nl2
    show ?thesis by (simp add: sem_sym_scalar_def)
  next
    case True
    with hl_eq have hl2: "sym_has_leaf s2" by simp
    have wft1: "wf_table (table_of_laws L laws1)" and wft2: "wf_table (table_of_laws L laws2)"
      using wfl by simp_all
    from wf_eval_sym_err[of s1]
    have rv: "is_rv (eval_sym_err s1)" and ro: "reads_only_rv (sym_leaves s1) (eval_sym_err s1)"
      by simp_all
    from wfe have df: "distinct (map fst env)" and ds: "distinct (map snd env)"
      and ok_env: "\<forall>p \<in> set env. fst p < length laws1 \<and> snd p < length laws2 \<and> laws1 ! (fst p) = laws2 ! (snd p)"
      by (simp_all add: wf_match_env_def)
    have env_lookup: "?\<pi> t = j \<and> t < length laws1 \<and> j < length laws2 \<and> laws1 ! t = laws2 ! j"
      if "(t, j) \<in> set env" for t j
    proof -
      from map_of_is_SomeI[OF df that] that ok_env show ?thesis by force
    qed
    have inj: "inj_on ?\<pi> (sym_leaves s1)"
    proof (rule inj_onI)
      fix x y assume hx: "x \<in> sym_leaves s1" and hy: "y \<in> sym_leaves s1" and eqp: "?\<pi> x = ?\<pi> y"
      from hx sub_env obtain jx where jx: "(x, jx) \<in> set env" by auto
      from hy sub_env obtain jy where jy: "(y, jy) \<in> set env" by auto
      from env_lookup[OF jx] env_lookup[OF jy] eqp have j_eq: "jx = jy" by simp
      from jx obtain kx where kx: "kx < length env" "env ! kx = (x, jx)" by (meson in_set_conv_nth)
      from jy j_eq obtain ky where ky: "ky < length env" "env ! ky = (y, jx)" by (meson in_set_conv_nth)
      from kx ky ds have "kx = ky"
        using nth_eq_iff_index_eq[OF ds, of kx ky] by simp
      with kx ky show "x = y" by simp
    qed
    have same_law: "\<forall>t \<in> sym_leaves s1. table_of_laws L laws2 (?\<pi> t) = table_of_laws L laws1 t"
    proof
      fix t assume "t \<in> sym_leaves s1"
      with sub_env obtain j where tj: "(t, j) \<in> set env" by auto
      from env_lookup[OF tj] show "table_of_laws L laws2 (?\<pi> t) = table_of_laws L laws1 t"
        by (simp add: table_of_laws_def)
    qed
    from replay_rv_marginal[OF wft1 wft2 finite_sym_leaves rv ro inj same_law]
    have "out_law (table_of_laws L laws2) (SRV (replay_rv ?\<pi> (eval_sym_err s1))) =
          out_law (table_of_laws L laws1) (SRV (eval_sym_err s1))" .
    moreover have "sem_sym_scalar s2 = SRV (replay_rv ?\<pi> (eval_sym_err s1))"
    proof -
      have "eval_sym_err s2 = replay_rv ?\<pi> (eval_sym_err s1)"
        by (intro ext) (simp add: replay_rv_def ev_eq)
      with hl2 show ?thesis by (simp add: sem_sym_scalar_def)
    qed
    moreover from True
    have "sem_sym_scalar s1 = SRV (eval_sym_err s1)"
      by (simp add: sem_sym_scalar_def)
    ultimately show ?thesis by simp
  qed
qed

end
