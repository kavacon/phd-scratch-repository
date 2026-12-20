theory RegValidator
  imports SymEvalReg Validator
begin

section \<open>Scalarized Inner-Product Normalisation\<close>

fun expand_sym_dot_pairs :: "sym_scalar \<Rightarrow> sym_scalar list \<Rightarrow> sym_scalar list \<Rightarrow> sym_scalar" where
  "expand_sym_dot_pairs acc [] _ = acc"
| "expand_sym_dot_pairs acc _ [] = acc"
| "expand_sym_dot_pairs acc (x # xs) (y # ys) =
     expand_sym_dot_pairs (sym_op Add acc (sym_op Mul x y)) xs ys"

fun expand_sym_dot :: "sym_scalar \<Rightarrow> sym_scalar" where
  "expand_sym_dot (SymRat r) = SymRat r"
| "expand_sym_dot (SymLeaf i) = SymLeaf i"
| "expand_sym_dot (SymOp bop a b) = sym_op bop (expand_sym_dot a) (expand_sym_dot b)"
| "expand_sym_dot (SymDot (x # xs) (y # ys)) =
     (if length xs = length ys
      then expand_sym_dot_pairs
             (sym_op Mul (expand_sym_dot x) (expand_sym_dot y))
             (map expand_sym_dot xs) (map expand_sym_dot ys)
      else SymDot (map expand_sym_dot (x # xs)) (map expand_sym_dot (y # ys)))"
| "expand_sym_dot (SymDot xs ys) = SymDot (map expand_sym_dot xs) (map expand_sym_dot ys)"

lemma sym_has_leaf_expand_dot_pairs[simp]:
  "sym_has_leaf (expand_sym_dot_pairs acc xs ys) \<longleftrightarrow>
   sym_has_leaf acc \<or> (\<exists>i < min (length xs) (length ys). sym_has_leaf (xs ! i) \<or> sym_has_leaf (ys ! i))"
proof (induction xs arbitrary: acc ys)
  case Nil
  then show ?case by simp
next
  case (Cons x xs')
  show ?case
  proof (cases ys)
    case Nil
    then show ?thesis by simp
  next
    case (Cons y ys')
    have idx_iff:
      "(\<exists>i < Suc (min (length xs') (length ys')). sym_has_leaf ((x # xs') ! i) \<or> sym_has_leaf ((y # ys') ! i)) \<longleftrightarrow>
       (sym_has_leaf x \<or> sym_has_leaf y \<or>
        (\<exists>i < min (length xs') (length ys'). sym_has_leaf (xs' ! i) \<or> sym_has_leaf (ys' ! i)))"
    proof
      assume "\<exists>i < Suc (min (length xs') (length ys')). sym_has_leaf ((x # xs') ! i) \<or> sym_has_leaf ((y # ys') ! i)"
      then obtain i where i_lt: "i < Suc (min (length xs') (length ys'))"
        and leaf: "sym_has_leaf ((x # xs') ! i) \<or> sym_has_leaf ((y # ys') ! i)" by blast
      show "sym_has_leaf x \<or> sym_has_leaf y \<or>
            (\<exists>i < min (length xs') (length ys'). sym_has_leaf (xs' ! i) \<or> sym_has_leaf (ys' ! i))"
      proof (cases i)
        case 0
        with leaf show ?thesis by auto
      next
        case (Suc j)
        with i_lt leaf show ?thesis by auto
      qed
    next
      assume "sym_has_leaf x \<or> sym_has_leaf y \<or>
              (\<exists>i < min (length xs') (length ys'). sym_has_leaf (xs' ! i) \<or> sym_has_leaf (ys' ! i))"
      then show "\<exists>i < Suc (min (length xs') (length ys')). sym_has_leaf ((x # xs') ! i) \<or> sym_has_leaf ((y # ys') ! i)"
      proof (elim disjE)
        assume "sym_has_leaf x"
        then show ?thesis by (intro exI[of _ 0]) simp
      next
        assume "sym_has_leaf y"
        then show ?thesis by (intro exI[of _ 0]) simp
      next
        assume "\<exists>i < min (length xs') (length ys'). sym_has_leaf (xs' ! i) \<or> sym_has_leaf (ys' ! i)"
        then obtain j where "j < min (length xs') (length ys')"
          and "sym_has_leaf (xs' ! j) \<or> sym_has_leaf (ys' ! j)" by blast
        then show ?thesis by (intro exI[of _ "Suc j"]) simp
      qed
    qed
    show ?thesis using Cons Cons.IH[of "sym_op Add acc (sym_op Mul x y)" ys'] idx_iff by auto
  qed
qed

lemma sym_has_leaf_expand_sym_dot[simp]:
  "sym_has_leaf (expand_sym_dot s) = sym_has_leaf s"
proof (induction s)
  case (SymDot xs ys)
  show ?case
  proof (cases xs)
    case Nil
    with SymDot.IH show ?thesis by (auto simp: comp_def)
  next
    case (Cons x xs')
    show ?thesis
    proof (cases ys)
      case Nil
      with Cons SymDot.IH show ?thesis by (auto simp: comp_def)
    next
      case (Cons y ys')
      show ?thesis
      proof (cases "length xs' = length ys'")
        case True
        have ex_pair:
          "(\<exists>i < length ys'. sym_has_leaf (map expand_sym_dot xs' ! i) \<or> sym_has_leaf (map expand_sym_dot ys' ! i)) \<longleftrightarrow>
           ((\<exists>z \<in> set xs'. sym_has_leaf z) \<or> (\<exists>z \<in> set ys'. sym_has_leaf z))"
        proof -
          have step1:
            "(\<exists>i < length ys'. sym_has_leaf (map expand_sym_dot xs' ! i) \<or> sym_has_leaf (map expand_sym_dot ys' ! i)) \<longleftrightarrow>
             (\<exists>i < length ys'. sym_has_leaf (xs' ! i) \<or> sym_has_leaf (ys' ! i))"
            using \<open>xs = x # xs'\<close> Cons True SymDot.IH by (auto simp: nth_map nth_mem)
          have step2:
            "(\<exists>i < length ys'. sym_has_leaf (xs' ! i) \<or> sym_has_leaf (ys' ! i)) \<longleftrightarrow>
             ((\<exists>z \<in> set xs'. sym_has_leaf z) \<or> (\<exists>z \<in> set ys'. sym_has_leaf z))"
            using True by (auto simp: set_conv_nth)
          show ?thesis using step1 step2 by blast
        qed
        with \<open>xs = x # xs'\<close> Cons True SymDot.IH ex_pair show ?thesis by auto
      next
        case False
        with \<open>xs = x # xs'\<close> Cons SymDot.IH show ?thesis by simp
      qed
    qed
  qed
qed simp_all

lemma sym_leaves_expand_dot_pairs:
  "sym_leaves (expand_sym_dot_pairs acc xs ys) \<subseteq>
   sym_leaves acc \<union> (\<Union>x \<in> set xs. sym_leaves x) \<union> (\<Union>y \<in> set ys. sym_leaves y)"
proof (induction xs arbitrary: acc ys)
  case Nil
  then show ?case by auto
next
  case (Cons x xs')
  show ?case
  proof (cases ys)
    case Nil
    then show ?thesis by auto
  next
    case (Cons y ys')
    have op_sub: "sym_leaves (sym_op Add acc (sym_op Mul x y)) \<subseteq> sym_leaves acc \<union> sym_leaves x \<union> sym_leaves y"
      using sym_leaves_op[of Add acc "sym_op Mul x y"] sym_leaves_op[of Mul x y] by blast
    from Cons Cons.IH[of "sym_op Add acc (sym_op Mul x y)" ys'] op_sub show ?thesis by auto
  qed
qed

lemma sym_leaves_expand_sym_dot:
  "sym_leaves (expand_sym_dot s) \<subseteq> sym_leaves s"
proof (induction s)
  case (SymOp bop a b)
  show ?case
    using SymOp.IH sym_leaves_op[of bop "expand_sym_dot a" "expand_sym_dot b"] by auto
next
  case (SymDot xs ys)
  show ?case
  proof (cases xs)
    case Nil
    with SymDot.IH show ?thesis by auto
  next
    case (Cons x xs')
    show ?thesis
    proof (cases ys)
      case Nil
      with Cons SymDot.IH show ?thesis by auto
    next
      case (Cons y ys')
      show ?thesis
      proof (cases "length xs' = length ys'")
        case True
        have ih_x: "sym_leaves (expand_sym_dot x) \<subseteq> sym_leaves x"
          using \<open>xs = x # xs'\<close> SymDot.IH(1) by simp
        have ih_y: "sym_leaves (expand_sym_dot y) \<subseteq> sym_leaves y"
          using Cons SymDot.IH(2) by simp
        have base_sub:
          "sym_leaves (sym_op Mul (expand_sym_dot x) (expand_sym_dot y)) \<subseteq>
           sym_leaves x \<union> sym_leaves y"
          using sym_leaves_op[of Mul "expand_sym_dot x" "expand_sym_dot y"] ih_x ih_y by blast
        have tail_x: "(\<Union>z \<in> set (map expand_sym_dot xs'). sym_leaves z) \<subseteq> (\<Union>z \<in> set xs'. sym_leaves z)"
          using \<open>xs = x # xs'\<close> SymDot.IH(1) by fastforce
        have tail_y: "(\<Union>z \<in> set (map expand_sym_dot ys'). sym_leaves z) \<subseteq> (\<Union>z \<in> set ys'. sym_leaves z)"
          using Cons SymDot.IH(2) by fastforce
        have expanded_sub:
          "sym_leaves (expand_sym_dot_pairs
             (sym_op Mul (expand_sym_dot x) (expand_sym_dot y))
             (map expand_sym_dot xs') (map expand_sym_dot ys')) \<subseteq>
           (sym_leaves x \<union> (\<Union>z \<in> set xs'. sym_leaves z)) \<union>
           (sym_leaves y \<union> (\<Union>z \<in> set ys'. sym_leaves z))"
        proof (rule subset_trans[OF sym_leaves_expand_dot_pairs])
          show "sym_leaves (sym_op Mul (expand_sym_dot x) (expand_sym_dot y)) \<union>
                (\<Union>a \<in> set (map expand_sym_dot xs'). sym_leaves a) \<union>
                (\<Union>b \<in> set (map expand_sym_dot ys'). sym_leaves b) \<subseteq>
                (sym_leaves x \<union> (\<Union>z \<in> set xs'. sym_leaves z)) \<union>
                (sym_leaves y \<union> (\<Union>z \<in> set ys'. sym_leaves z))"
            by (rule subset_trans[OF Un_mono[OF Un_mono[OF base_sub tail_x] tail_y]]) auto
        qed
        from \<open>xs = x # xs'\<close> Cons True expanded_sub
        show ?thesis by simp
      next
        case False
        have ih_xs: "\<forall>a \<in> set (x # xs'). sym_leaves (expand_sym_dot a) \<subseteq> sym_leaves a"
          using \<open>xs = x # xs'\<close> SymDot.IH(1) by simp
        have ih_ys: "\<forall>b \<in> set (y # ys'). sym_leaves (expand_sym_dot b) \<subseteq> sym_leaves b"
          using Cons SymDot.IH(2) by simp
        from \<open>xs = x # xs'\<close> Cons False ih_xs ih_ys show ?thesis
          by (fastforce simp: subset_eq)
      qed
    qed
  qed
qed simp_all

lemma eval_sym_err_expand_dot_pairs:
  "eval_sym_err (expand_sym_dot_pairs acc xs ys) \<omega> =
   foldl (strict_op Add) (eval_sym_err acc \<omega>)
     (map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err a \<omega>) xs) (map (\<lambda>b. eval_sym_err b \<omega>) ys))"
proof (induction xs arbitrary: acc ys)
  case Nil
  then show ?case by simp
next
  case (Cons x xs')
  show ?case
  proof (cases ys)
    case Nil
    then show ?thesis by simp
  next
    case (Cons y ys')
    then show ?thesis using Cons.IH[of "sym_op Add acc (sym_op Mul x y)" ys'] by simp
  qed
qed

lemma foldl_strict_op_Add_eq_strict_sum:
  "strict_sum (v # vs) = foldl (strict_op Add) v vs"
  unfolding strict_sum_def by (simp add: strict_op_Add_zero_left)

lemma eval_sym_err_expand_sym_dot:
  "eval_sym_err (expand_sym_dot s) \<omega> = eval_sym_err s \<omega>"
proof (induction s)
  case (SymDot xs ys)
  show ?case
  proof (cases xs)
    case Nil
    with SymDot.IH show ?thesis by simp
  next
    case (Cons x xs')
    show ?thesis
    proof (cases ys)
      case Nil
      with Cons SymDot.IH show ?thesis by simp
    next
      case (Cons y ys')
      have mx: "map (\<lambda>a. eval_sym_err (expand_sym_dot a) \<omega>) xs' = map (\<lambda>a. eval_sym_err a \<omega>) xs'"
        using \<open>xs = x # xs'\<close> SymDot.IH by auto
      have my: "map (\<lambda>b. eval_sym_err (expand_sym_dot b) \<omega>) ys' = map (\<lambda>b. eval_sym_err b \<omega>) ys'"
        using Cons SymDot.IH by auto
      show ?thesis
      proof (cases "length xs' = length ys'")
        case True
        from \<open>xs = x # xs'\<close> Cons True SymDot.IH
        show ?thesis
          by (simp add: eval_sym_err_expand_dot_pairs comp_def mx my
                        foldl_strict_op_Add_eq_strict_sum)
      next
        case False
        from \<open>xs = x # xs'\<close> Cons False SymDot.IH
        show ?thesis
          by (simp add: comp_def mx my)
      qed
    qed
  qed
qed simp_all

lemma sem_sym_scalar_expand_sym_dot:
  "sem_sym_scalar (expand_sym_dot s) = sem_sym_scalar s"
  unfolding sem_sym_scalar_def
  by (simp add: eval_sym_err_expand_sym_dot fun_eq_iff)

section \<open>Executable \<open>vreg\<close> Translation-Validation Checker and Soundness\<close>

text \<open>
  Top-level translation-validation checker (\<open>check_ir_reg_eq_result\<close>,
  \<open>check_reg_prog_eq_result\<close>, \<open>check_reg_prog_eq\<close>) and universal soundness
  theorem (\<open>check_reg_prog_eq_sound\<close>) composing \<open>Validator\<close>, \<open>SymEvalReg\<close>,
  and \<open>SymMatch\<close> over all \<open>wf_int_range_law_env\<close>.
\<close>

definition check_ir_reg_eq_result :: "ir_prog \<Rightarrow> reg_prog \<Rightarrow> string option" where
  "check_ir_reg_eq_result ir_post reg_p =
     (case sym_eval_ir ir_post of
        None \<Rightarrow> Some ''post-IR evaluation or typing failed''
      | Some (s_post, laws_post) \<Rightarrow>
          (case sym_eval_reg reg_p of
             None \<Rightarrow> Some ''vreg evaluation, bitwidth, pool, or release reversibility check failed''
           | Some (s_reg, laws_reg) \<Rightarrow>
               if \<not> match_sym_scalar laws_post (map fst laws_reg)
                        (expand_sym_dot s_post) (expand_sym_dot s_reg) then
                 Some ''post-IR and vreg symbolic RV DAGs do not match''
               else None))"

definition check_reg_prog_eq_result ::
  "ast_prog \<Rightarrow> ir_prog \<Rightarrow> ir_prog \<Rightarrow> reg_prog \<Rightarrow> string option" where
  "check_reg_prog_eq_result ast ir_pre ir_post reg_p =
     (case check_prog_eq_result ast ir_pre ir_post of
        Some err \<Rightarrow> Some err
      | None \<Rightarrow> check_ir_reg_eq_result ir_post reg_p)"

definition check_reg_prog_eq ::
  "ast_prog \<Rightarrow> ir_prog \<Rightarrow> ir_prog \<Rightarrow> reg_prog \<Rightarrow> bool" where
  "check_reg_prog_eq ast ir_pre ir_post reg_p \<longleftrightarrow>
     (check_reg_prog_eq_result ast ir_pre ir_post reg_p = None)"

theorem check_reg_prog_eq_sound:
  assumes wf_laws: "wf_int_range_law_env L"
    and valid: "check_reg_prog_eq ast ir_pre ir_post reg_p"
  shows "\<exists>\<mu>. denote_p Map.empty Map.empty (interp_prog L ast) = Some \<mu> \<and>
             denote_ir L ir_pre = Some \<mu> \<and>
             denote_ir L ir_post = Some \<mu> \<and>
             denote_reg L reg_p = Some \<mu> \<and>
             eval_p Map.empty Map.empty (interp_prog L ast) \<mu>"
proof -
  from valid have
    base_ok: "check_prog_eq ast ir_pre ir_post" and
    reg_chk: "check_ir_reg_eq_result ir_post reg_p = None"
    by (auto simp: check_reg_prog_eq_def check_reg_prog_eq_result_def check_prog_eq_def
             split: option.splits)
  from wf_laws have wf_L: "wf_law_env L" by (rule wf_int_range_law_env_imp_wf)
  from check_prog_eq_sound[OF wf_L base_ok] obtain \<mu> where
    ast_mu: "denote_p Map.empty Map.empty (interp_prog L ast) = Some \<mu>" and
    pre_mu: "denote_ir L ir_pre = Some \<mu>" and
    post_mu: "denote_ir L ir_post = Some \<mu>" and
    eval_mu: "eval_p Map.empty Map.empty (interp_prog L ast) \<mu>"
    by blast
  from reg_chk obtain s_post laws_post s_reg laws_reg where
    post_term: "sym_eval_ir ir_post = Some (s_post, laws_post)" and
    reg_term: "sym_eval_reg reg_p = Some (s_reg, laws_reg)" and
    m_post_reg: "match_sym_scalar laws_post (map fst laws_reg) (expand_sym_dot s_post) (expand_sym_dot s_reg)"
    by (auto simp: check_ir_reg_eq_result_def split: option.splits prod.splits if_splits)
  from sym_eval_ir_sound[OF wf_L post_term]
  have post_leaves: "sym_leaves s_post \<subseteq> {..<length laws_post}"
    and post_eval: "denote_ir L ir_post =
                      Some (out_law (table_of_laws L laws_post) (sem_sym_scalar s_post))"
    by blast+
  from sym_eval_reg_sound[OF wf_laws reg_term]
  have reg_leaves: "sym_leaves s_reg \<subseteq> {..<length laws_reg}"
    and reg_eval: "denote_reg L reg_p =
                     Some (out_law (table_of_laws L (map fst laws_reg)) (sem_sym_scalar s_reg))"
    by blast+
  from sym_leaves_expand_sym_dot[of s_post] post_leaves
  have exp_post_leaves: "sym_leaves (expand_sym_dot s_post) \<subseteq> {..<length laws_post}" by blast
  from sym_leaves_expand_sym_dot[of s_reg] reg_leaves
  have exp_reg_leaves: "sym_leaves (expand_sym_dot s_reg) \<subseteq> {..<length (map fst laws_reg)}" by auto
  from match_sym_scalar_sound[OF wf_L exp_post_leaves exp_reg_leaves m_post_reg]
  have match_eq:
    "out_law (table_of_laws L (map fst laws_reg)) (sem_sym_scalar (expand_sym_dot s_reg)) =
     out_law (table_of_laws L laws_post) (sem_sym_scalar (expand_sym_dot s_post))" by simp
  from post_mu post_eval reg_eval match_eq
  have reg_mu: "denote_reg L reg_p = Some \<mu>"
    by (simp add: sem_sym_scalar_expand_sym_dot)
  from ast_mu pre_mu post_mu reg_mu eval_mu
  show ?thesis by (intro exI[of _ \<mu>]) blast
qed

end
