theory SymMatch
  imports SymTerm
begin

section \<open>Leaf-Instance Bijection Matching and Soundness\<close>

text \<open>
  Executable bijection-matching checker (\<open>match_leaf\<close>, \<open>match_sym_scalar_aux\<close>,
  \<open>match_sym_scalars\<close>, \<open>match_sym_scalar\<close>) over symbolic RV DAGs, together
  with marginal law-equivalence soundness (\<open>match_sym_scalar_sound\<close>) via
  \<open>HistoryReplay.replay_rv_marginal\<close>.
\<close>

fun match_leaf :: "string list \<Rightarrow> string list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list option" where
  "match_leaf laws1 laws2 i j env =
     (if i < length laws1 \<and> j < length laws2 \<and> laws1 ! i = laws2 ! j then
        (case map_of env i of
           Some j' \<Rightarrow> if j' = j then Some env else None
         | None \<Rightarrow>
             if j \<in> set (map snd env) then None
             else Some ((i, j) # env))
      else None)"

fun match_sym_scalar_aux :: "string list \<Rightarrow> string list \<Rightarrow> sym_scalar \<Rightarrow> sym_scalar \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list option"
  and match_sym_scalars :: "string list \<Rightarrow> string list \<Rightarrow> sym_scalar list \<Rightarrow> sym_scalar list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list option" where
  "match_sym_scalar_aux _ _ (SymRat r1) (SymRat r2) env = (if r1 = r2 then Some env else None)"
| "match_sym_scalar_aux laws1 laws2 (SymLeaf i) (SymLeaf j) env = match_leaf laws1 laws2 i j env"
| "match_sym_scalar_aux laws1 laws2 (SymOp op1 a1 b1) (SymOp op2 a2 b2) env =
    (if op1 = op2 then
       (case match_sym_scalar_aux laws1 laws2 a1 a2 env of
          Some env' \<Rightarrow> match_sym_scalar_aux laws1 laws2 b1 b2 env'
        | None \<Rightarrow> None)
     else None)"
| "match_sym_scalar_aux laws1 laws2 (SymDot xs1 ys1) (SymDot xs2 ys2) env =
    (case match_sym_scalars laws1 laws2 xs1 xs2 env of
       Some env' \<Rightarrow> match_sym_scalars laws1 laws2 ys1 ys2 env'
     | None \<Rightarrow> None)"
| "match_sym_scalar_aux _ _ _ _ _ = None"
| "match_sym_scalars _ _ [] [] env = Some env"
| "match_sym_scalars laws1 laws2 (x # xs) (y # ys) env =
    (case match_sym_scalar_aux laws1 laws2 x y env of
       Some env' \<Rightarrow> match_sym_scalars laws1 laws2 xs ys env'
     | None \<Rightarrow> None)"
| "match_sym_scalars _ _ _ _ _ = None"

definition match_sym_scalar :: "string list \<Rightarrow> string list \<Rightarrow> sym_scalar \<Rightarrow> sym_scalar \<Rightarrow> bool" where
  "match_sym_scalar laws1 laws2 s1 s2 \<longleftrightarrow> (match_sym_scalar_aux laws1 laws2 s1 s2 [] \<noteq> None)"

definition wf_match_env :: "string list \<Rightarrow> string list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> bool" where
  "wf_match_env laws1 laws2 env \<longleftrightarrow>
     distinct (map fst env) \<and> distinct (map snd env) \<and>
     (\<forall>p \<in> set env. fst p < length laws1 \<and> snd p < length laws2 \<and> laws1 ! (fst p) = laws2 ! (snd p))"

lemma match_sym_scalar_aux_induct
  [case_names SymRat SymLeaf SymOp SymDot MismatchScalar Nil Cons MismatchList]:
  assumes "\<And>u1 u2 r1 r2 env. P u1 u2 (SymRat r1) (SymRat r2) env"
    and "\<And>laws1 laws2 i j env. P laws1 laws2 (SymLeaf i) (SymLeaf j) env"
    and "\<And>laws1 laws2 op1 a1 b1 op2 a2 b2 env.
           (op1 = op2 \<Longrightarrow> P laws1 laws2 a1 a2 env) \<Longrightarrow>
           (\<And>x. op1 = op2 \<Longrightarrow> match_sym_scalar_aux laws1 laws2 a1 a2 env = Some x \<Longrightarrow> P laws1 laws2 b1 b2 x) \<Longrightarrow>
           P laws1 laws2 (SymOp op1 a1 b1) (SymOp op2 a2 b2) env"
    and "\<And>laws1 laws2 xs1 ys1 xs2 ys2 env.
           Q laws1 laws2 xs1 xs2 env \<Longrightarrow>
           (\<And>x. match_sym_scalars laws1 laws2 xs1 xs2 env = Some x \<Longrightarrow> Q laws1 laws2 ys1 ys2 x) \<Longrightarrow>
           P laws1 laws2 (SymDot xs1 ys1) (SymDot xs2 ys2) env"
    and "\<And>u1 u2 s1 s2 env. match_sym_scalar_aux u1 u2 s1 s2 env = None \<Longrightarrow> P u1 u2 s1 s2 env"
    and "\<And>u1 u2 env. Q u1 u2 [] [] env"
    and "\<And>laws1 laws2 x xs y ys env.
           P laws1 laws2 x y env \<Longrightarrow>
           (\<And>xa. match_sym_scalar_aux laws1 laws2 x y env = Some xa \<Longrightarrow> Q laws1 laws2 xs ys xa) \<Longrightarrow>
           Q laws1 laws2 (x # xs) (y # ys) env"
    and "\<And>u1 u2 xs1 xs2 env. match_sym_scalars u1 u2 xs1 xs2 env = None \<Longrightarrow> Q u1 u2 xs1 xs2 env"
  shows "P laws1 laws2 s1 s2 env" and "Q laws1 laws2 xs1 xs2 env"
  using assms
  by (induction laws1 laws2 s1 s2 env and laws1 laws2 xs1 xs2 env
      rule: match_sym_scalar_aux_match_sym_scalars.induct) simp_all

lemma match_leaf_wf:
  assumes "wf_match_env laws1 laws2 env"
    and "match_leaf laws1 laws2 i j env = Some env'"
  shows "wf_match_env laws1 laws2 env' \<and> set env \<subseteq> set env' \<and> (i, j) \<in> set env'"
  using assms
  by (auto simp: wf_match_env_def domIff dest: map_of_SomeD split: if_splits option.splits)

lemma match_sym_scalar_aux_wf:
  shows "match_sym_scalar_aux laws1 laws2 s1 s2 env = Some env' \<Longrightarrow>
         wf_match_env laws1 laws2 env \<Longrightarrow>
         wf_match_env laws1 laws2 env' \<and> set env \<subseteq> set env'"
    and "match_sym_scalars laws1 laws2 xs1 xs2 env = Some env' \<Longrightarrow>
         wf_match_env laws1 laws2 env \<Longrightarrow>
         wf_match_env laws1 laws2 env' \<and> set env \<subseteq> set env'"
proof (induction laws1 laws2 s1 s2 env and laws1 laws2 xs1 xs2 env
       arbitrary: env' and env' rule: match_sym_scalar_aux_induct)
  case (SymLeaf laws1 laws2 i j env)
  from match_leaf_wf[OF SymLeaf.prems(2) SymLeaf.prems(1)[unfolded match_sym_scalar_aux.simps]]
  show ?case by blast
next
  case (SymOp laws1 laws2 op1 a1 b1 op2 a2 b2 env)
  from SymOp.prems(1) obtain env1 where
    op_eq: "op1 = op2" and
    ra: "match_sym_scalar_aux laws1 laws2 a1 a2 env = Some env1" and
    rb: "match_sym_scalar_aux laws1 laws2 b1 b2 env1 = Some env'"
    by (auto split: if_splits option.splits)
  from SymOp.IH(1)[OF op_eq ra SymOp.prems(2)]
  have wf1: "wf_match_env laws1 laws2 env1" and sub1: "set env \<subseteq> set env1" by blast+
  from SymOp.IH(2)[OF op_eq ra rb wf1] sub1 show ?case by blast
next
  case (SymDot laws1 laws2 xs1 ys1 xs2 ys2 env)
  from SymDot.prems(1) obtain env1 where
    rx: "match_sym_scalars laws1 laws2 xs1 xs2 env = Some env1" and
    ry: "match_sym_scalars laws1 laws2 ys1 ys2 env1 = Some env'"
    by (auto split: option.splits)
  from SymDot.IH(1)[OF rx SymDot.prems(2)]
  have wf1: "wf_match_env laws1 laws2 env1" and sub1: "set env \<subseteq> set env1" by blast+
  from SymDot.IH(2)[OF rx ry wf1] sub1 show ?case by blast
next
  case (Cons laws1 laws2 x xs y ys env)
  from Cons.prems(1) obtain env1 where
    rx: "match_sym_scalar_aux laws1 laws2 x y env = Some env1" and
    rxs: "match_sym_scalars laws1 laws2 xs ys env1 = Some env'"
    by (auto split: option.splits)
  from Cons.IH(1)[OF rx Cons.prems(2)]
  have wf1: "wf_match_env laws1 laws2 env1" and sub1: "set env \<subseteq> set env1" by blast+
  from Cons.IH(2)[OF rx rxs wf1] sub1 show ?case by blast
qed (auto split: if_splits)

lemma match_sym_scalar_aux_rel:
  shows "match_sym_scalar_aux laws1 laws2 s1 s2 env = Some env' \<Longrightarrow>
         wf_match_env laws1 laws2 env \<Longrightarrow>
         wf_match_env laws1 laws2 env_full \<Longrightarrow>
         set env' \<subseteq> set env_full \<Longrightarrow>
         sym_leaves s1 \<subseteq> fst ` set env' \<and>
         s2 = sym_rename (\<lambda>i. case map_of env_full i of Some j \<Rightarrow> j | None \<Rightarrow> 0) s1"
    and "match_sym_scalars laws1 laws2 xs1 xs2 env = Some env' \<Longrightarrow>
         wf_match_env laws1 laws2 env \<Longrightarrow>
         wf_match_env laws1 laws2 env_full \<Longrightarrow>
         set env' \<subseteq> set env_full \<Longrightarrow>
         (\<Union>x \<in> set xs1. sym_leaves x) \<subseteq> fst ` set env' \<and>
         xs2 = map (sym_rename (\<lambda>i. case map_of env_full i of Some j \<Rightarrow> j | None \<Rightarrow> 0)) xs1"
proof (induction laws1 laws2 s1 s2 env and laws1 laws2 xs1 xs2 env
       arbitrary: env' and env' rule: match_sym_scalar_aux_induct)
  case (SymLeaf laws1 laws2 i j env)
  from match_leaf_wf[OF SymLeaf.prems(2) SymLeaf.prems(1)[unfolded match_sym_scalar_aux.simps]]
  have ij: "(i, j) \<in> set env'" by blast
  with SymLeaf.prems(4) have ij_f: "(i, j) \<in> set env_full" by blast
  from SymLeaf.prems(3) have df: "distinct (map fst env_full)" by (simp add: wf_match_env_def)
  from map_of_is_SomeI[OF df ij_f] have "map_of env_full i = Some j" .
  with ij show ?case by force
next
  case (SymOp laws1 laws2 op1 a1 b1 op2 a2 b2 env)
  from SymOp.prems(1) obtain env1 where
    op_eq: "op1 = op2" and
    ra: "match_sym_scalar_aux laws1 laws2 a1 a2 env = Some env1" and
    rb: "match_sym_scalar_aux laws1 laws2 b1 b2 env1 = Some env'"
    by (auto split: if_splits option.splits)
  from match_sym_scalar_aux_wf(1)[OF ra SymOp.prems(2)]
  have wf1: "wf_match_env laws1 laws2 env1" by blast
  from match_sym_scalar_aux_wf(1)[OF rb wf1] have sub1: "set env1 \<subseteq> set env'" by blast
  with SymOp.prems(4) have sub1f: "set env1 \<subseteq> set env_full" by blast
  from SymOp.IH(1)[OF op_eq ra SymOp.prems(2,3) sub1f]
       SymOp.IH(2)[OF op_eq ra rb wf1 SymOp.prems(3,4)] op_eq image_mono[OF sub1, of fst]
  show ?case by (auto; blast)
next
  case (SymDot laws1 laws2 xs1 ys1 xs2 ys2 env)
  from SymDot.prems(1) obtain env1 where
    rx: "match_sym_scalars laws1 laws2 xs1 xs2 env = Some env1" and
    ry: "match_sym_scalars laws1 laws2 ys1 ys2 env1 = Some env'"
    by (auto split: option.splits)
  from match_sym_scalar_aux_wf(2)[OF rx SymDot.prems(2)]
  have wf1: "wf_match_env laws1 laws2 env1" by blast
  from match_sym_scalar_aux_wf(2)[OF ry wf1] have sub1: "set env1 \<subseteq> set env'" by blast
  with SymDot.prems(4) have sub1f: "set env1 \<subseteq> set env_full" by blast
  from SymDot.IH(1)[OF rx SymDot.prems(2,3) sub1f]
       SymDot.IH(2)[OF rx ry wf1 SymDot.prems(3,4)] image_mono[OF sub1, of fst]
  show ?case by (auto; blast)
next
  case (Cons laws1 laws2 x xs y ys env)
  from Cons.prems(1) obtain env1 where
    rx: "match_sym_scalar_aux laws1 laws2 x y env = Some env1" and
    rxs: "match_sym_scalars laws1 laws2 xs ys env1 = Some env'"
    by (auto split: option.splits)
  from match_sym_scalar_aux_wf(1)[OF rx Cons.prems(2)]
  have wf1: "wf_match_env laws1 laws2 env1" by blast
  from match_sym_scalar_aux_wf(2)[OF rxs wf1] have sub1: "set env1 \<subseteq> set env'" by blast
  with Cons.prems(4) have sub1f: "set env1 \<subseteq> set env_full" by blast
  from Cons.IH(1)[OF rx Cons.prems(2,3) sub1f]
       Cons.IH(2)[OF rx rxs wf1 Cons.prems(3,4)] image_mono[OF sub1, of fst]
  show ?case by (auto; blast)
qed (auto split: if_splits)

theorem match_sym_scalar_sound:
  assumes wfl: "wf_law_env L"
    and sub1: "sym_leaves s1 \<subseteq> {..<length laws1}"
    and sub2: "sym_leaves s2 \<subseteq> {..<length laws2}"
    and m: "match_sym_scalar laws1 laws2 s1 s2"
  shows "out_law (table_of_laws L laws1) (sem_sym_scalar s1) =
         out_law (table_of_laws L laws2) (sem_sym_scalar s2)"
proof -
  from m obtain env where
    dag: "match_sym_scalar_aux laws1 laws2 s1 s2 [] = Some env"
    by (auto simp: match_sym_scalar_def)
  have wf0: "wf_match_env laws1 laws2 []" by (simp add: wf_match_env_def)
  from match_sym_scalar_aux_wf(1)[OF dag wf0]
  have wfe: "wf_match_env laws1 laws2 env" by blast
  let ?\<pi> = "\<lambda>i. case map_of env i of Some j \<Rightarrow> j | None \<Rightarrow> 0"
  from match_sym_scalar_aux_rel(1)[OF dag wf0 wfe subset_refl]
  have sub_env: "sym_leaves s1 \<subseteq> fst ` set env" and s2_eq: "s2 = sym_rename ?\<pi> s1" by blast+
  show ?thesis
  proof (cases "sym_has_leaf s1")
    case False
    with s2_eq have nl2: "\<not> sym_has_leaf s2" by simp
    from s2_eq eval_sym_err_rename[of ?\<pi> s1 "\<lambda>_. None"]
    have eq_err: "eval_sym_err s2 (\<lambda>_. None) = eval_sym_err s1 (\<lambda>_. None)" by simp
    from False nl2 eq_err show ?thesis by (simp add: sem_sym_scalar_def)
  next
    case True
    with s2_eq have hl2: "sym_has_leaf s2" by simp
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
    moreover from True sem_sym_scalar_rename[of ?\<pi> s1] s2_eq
    have "sem_sym_scalar s2 = SRV (replay_rv ?\<pi> (eval_sym_err s1))"
      by (simp add: sem_sym_scalar_def)
    moreover from True
    have "sem_sym_scalar s1 = SRV (eval_sym_err s1)"
      by (simp add: sem_sym_scalar_def)
    ultimately show ?thesis by simp
  qed
qed

end
