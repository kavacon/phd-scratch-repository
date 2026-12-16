theory SymTerm
  imports DistIR
begin

section \<open>Symbolic RV Terms, Normalisation, Typing, and Law-Table Realisation\<close>

text \<open>
  Defines the symbolic scalar and vector value representation (\<open>sym_scalar\<close>,
  \<open>sym_val\<close>), \<open>strict_op\<close>-sound algebraic constant folding (\<open>sym_add_rat\<close>,
  \<open>sym_mul_rat\<close>, \<open>sym_op\<close>, \<open>sym_op_val\<close>), leaf-index realisation into Model B values and
  law tables (\<open>eval_sym_err\<close>, \<open>sem_sym_scalar\<close>, \<open>sem_sym_val\<close>, \<open>table_of_laws\<close>),
  typing (\<open>sym_scalar_has_type\<close>, \<open>sym_val_has_type\<close>), and symbolic
  re-preparation (\<open>sym_fresh_scalar_inst\<close>).
\<close>

lemma strict_op_Add_zero_right:
  "strict_op Add x (Some 0) = x"
  by (cases x) simp_all

lemma strict_op_Add_zero_left:
  "strict_op Add (Some 0) x = x"
  by (cases x) simp_all

lemma strict_op_Add_comm:
  "strict_op Add x y = strict_op Add y x"
  by (cases x; cases y) simp_all

lemma strict_op_Sub_eq_Add_uminus:
  "strict_op Sub x (Some c) = strict_op Add x (Some (- c))"
  by (cases x) simp_all

lemma strict_op_Add_Add_const:
  "strict_op Add (strict_op Add x (Some c1)) (Some c2) = strict_op Add x (Some (c1 + c2))"
  by (cases x) simp_all

lemma strict_op_Sub_Add_const:
  "strict_op Add (strict_op Sub x (Some c1)) (Some c2) = strict_op Add x (Some (c2 - c1))"
  by (cases x) simp_all

lemma strict_op_const_Add_const_left:
  "strict_op Add (strict_op Add (Some c1) x) (Some c2) = strict_op Add x (Some (c1 + c2))"
  by (cases x) simp_all

lemma strict_op_Mul_one_right:
  "strict_op Mul x (Some 1) = x"
  by (cases x) simp_all

lemma strict_op_Mul_one_left:
  "strict_op Mul (Some 1) x = x"
  by (cases x) simp_all

lemma strict_op_Div_one_right:
  "strict_op Div x (Some 1) = x"
  by (cases x) simp_all

lemma strict_op_Mul_comm:
  "strict_op Mul x y = strict_op Mul y x"
  by (cases x; cases y) simp_all

lemma strict_op_Mul_Mul_const:
  "strict_op Mul (strict_op Mul x (Some c1)) (Some c2) = strict_op Mul x (Some (c1 * c2))"
  by (cases x) simp_all

lemma strict_op_const_Mul_const_left:
  "strict_op Mul (strict_op Mul (Some c1) x) (Some c2) = strict_op Mul x (Some (c1 * c2))"
  by (cases x) simp_all

datatype sym_scalar =
  SymRat rat
| SymLeaf nat
| SymOp binop sym_scalar sym_scalar
| SymDot "sym_scalar list" "sym_scalar list"

datatype sym_val =
  SymScalar sym_scalar
| SymVec "sym_scalar list"

fun sym_add_rat :: "sym_scalar \<Rightarrow> rat \<Rightarrow> sym_scalar" where
  "sym_add_rat (SymRat a) b = SymRat (a + b)"
| "sym_add_rat (SymOp Add x (SymRat c)) b = sym_add_rat x (c + b)"
| "sym_add_rat (SymOp Sub x (SymRat c)) b = sym_add_rat x (b - c)"
| "sym_add_rat (SymOp Add (SymRat c) x) b = sym_add_rat x (c + b)"
| "sym_add_rat x b = (if b = 0 then x else SymOp Add x (SymRat b))"

fun sym_mul_rat :: "sym_scalar \<Rightarrow> rat \<Rightarrow> sym_scalar" where
  "sym_mul_rat (SymRat a) b = SymRat (a * b)"
| "sym_mul_rat (SymOp Mul x (SymRat c)) b = sym_mul_rat x (c * b)"
| "sym_mul_rat (SymOp Mul (SymRat c) x) b = sym_mul_rat x (c * b)"
| "sym_mul_rat x b = (if b = 1 then x else SymOp Mul x (SymRat b))"

fun sym_op :: "binop \<Rightarrow> sym_scalar \<Rightarrow> sym_scalar \<Rightarrow> sym_scalar" where
  "sym_op Add a (SymRat b) = sym_add_rat a b"
| "sym_op Add (SymRat a) b = sym_add_rat b a"
| "sym_op Sub a (SymRat b) = sym_add_rat a (- b)"
| "sym_op Mul a (SymRat b) = sym_mul_rat a b"
| "sym_op Mul (SymRat a) b = sym_mul_rat b a"
| "sym_op Div (SymRat a) (SymRat b) = (if b = 0 then SymOp Div (SymRat a) (SymRat b) else SymRat (a / b))"
| "sym_op Div a (SymRat b) = (if b = 1 then a else SymOp Div a (SymRat b))"
| "sym_op bop a b = SymOp bop a b"

fun sym_has_leaf :: "sym_scalar \<Rightarrow> bool" where
  "sym_has_leaf (SymRat _) = False"
| "sym_has_leaf (SymLeaf _) = True"
| "sym_has_leaf (SymOp _ a b) = (sym_has_leaf a \<or> sym_has_leaf b)"
| "sym_has_leaf (SymDot xs ys) = ((\<exists>x \<in> set xs. sym_has_leaf x) \<or> (\<exists>y \<in> set ys. sym_has_leaf y))"

fun sym_leaves :: "sym_scalar \<Rightarrow> nat set" where
  "sym_leaves (SymRat _) = {}"
| "sym_leaves (SymLeaf i) = {i}"
| "sym_leaves (SymOp _ a b) = sym_leaves a \<union> sym_leaves b"
| "sym_leaves (SymDot xs ys) = (\<Union>x \<in> set xs. sym_leaves x) \<union> (\<Union>y \<in> set ys. sym_leaves y)"

fun sym_leaves_list :: "sym_scalar \<Rightarrow> nat list" where
  "sym_leaves_list (SymRat _) = []"
| "sym_leaves_list (SymLeaf i) = [i]"
| "sym_leaves_list (SymOp _ a b) = sym_leaves_list a @ sym_leaves_list b"
| "sym_leaves_list (SymDot xs ys) = concat (map sym_leaves_list xs) @ concat (map sym_leaves_list ys)"

lemma set_sym_leaves_list[simp]: "set (sym_leaves_list s) = sym_leaves s"
  by (induction s) auto

lemma finite_sym_leaves[simp]: "finite (sym_leaves s)"
  by (induction s) auto

lemma sym_has_leaf_iff: "sym_has_leaf s \<longleftrightarrow> sym_leaves s \<noteq> {}"
  by (induction s) auto

fun sym_rename :: "(nat \<Rightarrow> nat) \<Rightarrow> sym_scalar \<Rightarrow> sym_scalar" where
  "sym_rename _ (SymRat r) = SymRat r"
| "sym_rename \<pi> (SymLeaf i) = SymLeaf (\<pi> i)"
| "sym_rename \<pi> (SymOp bop a b) = SymOp bop (sym_rename \<pi> a) (sym_rename \<pi> b)"
| "sym_rename \<pi> (SymDot xs ys) = SymDot (map (sym_rename \<pi>) xs) (map (sym_rename \<pi>) ys)"

lemma sym_has_leaf_rename[simp]: "sym_has_leaf (sym_rename \<pi> s) = sym_has_leaf s"
  by (induction s) auto

lemma sym_leaves_rename[simp]: "sym_leaves (sym_rename \<pi> s) = \<pi> ` sym_leaves s"
  by (induction s) auto

lemma sym_rename_id[simp]: "sym_rename id s = s"
  by (induction s) (auto cong: map_cong)

fun eval_sym_err :: "sym_scalar \<Rightarrow> outcome \<Rightarrow> real_err" where
  "eval_sym_err (SymRat r) _ = Some (of_rat r)"
| "eval_sym_err (SymLeaf i) \<omega> = \<omega> i"
| "eval_sym_err (SymOp bop a b) \<omega> = strict_op bop (eval_sym_err a \<omega>) (eval_sym_err b \<omega>)"
| "eval_sym_err (SymDot xs ys) \<omega> =
    strict_sum (map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err a \<omega>) xs) (map (\<lambda>b. eval_sym_err b \<omega>) ys))"

lemma eval_sym_err_rename:
  "eval_sym_err (sym_rename \<pi> s) \<omega> = eval_sym_err s (\<lambda>t. \<omega> (\<pi> t))"
  by (induction s) (auto simp: comp_def cong: map_cong)

lemma eval_sym_err_const:
  "\<not> sym_has_leaf s \<Longrightarrow> eval_sym_err s \<omega> = eval_sym_err s \<omega>'"
  by (induction s) (auto intro!: arg_cong[where f=strict_sum] arg_cong2[where f="map2 (strict_op Mul)"])

definition sem_sym_scalar :: "sym_scalar \<Rightarrow> scalar_val" where
  "sem_sym_scalar s =
     (if sym_has_leaf s then SRV (eval_sym_err s)
      else SReal (eval_sym_err s (\<lambda>_. None)))"

fun sem_sym_val :: "sym_val \<Rightarrow> val" where
  "sem_sym_val (SymScalar s) = VScalar (sem_sym_scalar s)"
| "sem_sym_val (SymVec ss) = VVec (map sem_sym_scalar ss)"

lemma at_val_sem_sym_scalar[simp]:
  "at_val (sem_sym_scalar s) \<omega> = eval_sym_err s \<omega>"
  by (simp add: sem_sym_scalar_def eval_sym_err_const)

lemma is_sreal_sem_sym_scalar[simp]:
  "is_sreal (sem_sym_scalar s) \<longleftrightarrow> \<not> sym_has_leaf s"
  by (simp add: sem_sym_scalar_def)

lemma sem_sym_scalar_rename:
  "sem_sym_scalar (sym_rename \<pi> s) = replay_scalar \<pi> (sem_sym_scalar s)"
  by (auto simp: sem_sym_scalar_def eval_sym_err_rename replay_rv_def fun_eq_iff)

lemma sym_has_leaf_add_rat[simp]:
  "sym_has_leaf (sym_add_rat x b) = sym_has_leaf x"
  by (induction x b rule: sym_add_rat.induct) auto

lemma sym_leaves_add_rat[simp]:
  "sym_leaves (sym_add_rat x b) = sym_leaves x"
  by (induction x b rule: sym_add_rat.induct) auto

lemma sym_has_leaf_mul_rat[simp]:
  "sym_has_leaf (sym_mul_rat x b) = sym_has_leaf x"
  by (induction x b rule: sym_mul_rat.induct) auto

lemma sym_leaves_mul_rat[simp]:
  "sym_leaves (sym_mul_rat x b) = sym_leaves x"
  by (induction x b rule: sym_mul_rat.induct) auto

lemma sym_has_leaf_op[simp]:
  "sym_has_leaf (sym_op bop a b) \<longleftrightarrow> (sym_has_leaf a \<or> sym_has_leaf b)"
  by (induction bop a b rule: sym_op.induct) auto

lemma sym_leaves_op:
  "sym_leaves (sym_op bop a b) \<subseteq> sym_leaves a \<union> sym_leaves b"
  by (induction bop a b rule: sym_op.induct) auto

lemma eval_sym_err_add_rat[simp]:
  "eval_sym_err (sym_add_rat x b) \<omega> =
   strict_op Add (eval_sym_err x \<omega>) (Some (of_rat b))"
  by (induction x b rule: sym_add_rat.induct)
     (simp_all add: of_rat_add of_rat_diff strict_op_Add_Add_const strict_op_Sub_Add_const
                    strict_op_const_Add_const_left strict_op_Add_zero_right)

lemma eval_sym_err_mul_rat[simp]:
  "eval_sym_err (sym_mul_rat x b) \<omega> =
   strict_op Mul (eval_sym_err x \<omega>) (Some (of_rat b))"
  by (induction x b rule: sym_mul_rat.induct)
     (simp_all add: of_rat_mult strict_op_Mul_Mul_const strict_op_const_Mul_const_left strict_op_Mul_one_right)

lemma eval_sym_err_op[simp]:
  "eval_sym_err (sym_op bop a b) \<omega> =
   strict_op bop (eval_sym_err a \<omega>) (eval_sym_err b \<omega>)"
  by (induction bop a b rule: sym_op.induct)
     (simp_all add: strict_op_Add_comm strict_op_Add_zero_left of_rat_minus
                    strict_op_Sub_eq_Add_uminus of_rat_mult of_rat_divide
                    strict_op_Mul_comm strict_op_Mul_one_left strict_op_Mul_one_right
                    strict_op_Div_one_right)

lemma sem_sym_scalar_op:
  "sem_sym_scalar (sym_op bop a b) =
   op_scalar (sem_sym_scalar a) bop (sem_sym_scalar b)"
proof (cases "sym_has_leaf a")
  case True_a: True
  show ?thesis
  proof (cases "sym_has_leaf b")
    case True_b: True
    with True_a show ?thesis
      by (simp add: sem_sym_scalar_def fun_eq_iff)
  next
    case False_b: False
    have eq: "(\<lambda>\<omega>. strict_op bop (eval_sym_err a \<omega>) (eval_sym_err b (\<lambda>_. None))) =
              (\<lambda>\<omega>. strict_op bop (eval_sym_err a \<omega>) (eval_sym_err b \<omega>))"
      by (intro ext; rule arg_cong2[where f="strict_op bop"]; rule refl eval_sym_err_const[OF False_b])
    with True_a False_b show ?thesis
      by (simp add: sem_sym_scalar_def fun_eq_iff)
  qed
next
  case False_a: False
  show ?thesis
  proof (cases "sym_has_leaf b")
    case True_b: True
    have eq: "(\<lambda>\<omega>. strict_op bop (eval_sym_err a (\<lambda>_. None)) (eval_sym_err b \<omega>)) =
              (\<lambda>\<omega>. strict_op bop (eval_sym_err a \<omega>) (eval_sym_err b \<omega>))"
      by (intro ext; rule arg_cong2[where f="strict_op bop"]; rule eval_sym_err_const[OF False_a] refl)
    with False_a True_b show ?thesis
      by (simp add: sem_sym_scalar_def fun_eq_iff)
  next
    case False_b: False
    with False_a show ?thesis
      by (simp add: sem_sym_scalar_def)
  qed
qed

lemma sem_sym_scalar_dot:
  assumes "xs \<noteq> []" "length xs = length ys"
  shows "op_val (VVec (map sem_sym_scalar xs)) Mul (VVec (map sem_sym_scalar ys)) =
         Some (VScalar (sem_sym_scalar (SymDot xs ys)))"
proof -
  have m1: "(\<forall>v \<in> set (map sem_sym_scalar xs). is_sreal v) \<and>
            (\<forall>w \<in> set (map sem_sym_scalar ys). is_sreal w) \<longleftrightarrow>
            \<not> sym_has_leaf (SymDot xs ys)"
    by auto
  have m2: "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>))
                 (map sem_sym_scalar xs) (map sem_sym_scalar ys) =
            map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err a \<omega>) xs) (map (\<lambda>b. eval_sym_err b \<omega>) ys)" for \<omega>
    using assms(2) by (intro nth_equalityI) simp_all
  show ?thesis using assms m1 m2
    by (auto simp: sem_sym_scalar_def fun_eq_iff)
qed

lemma wf_eval_sym_err:
  "is_rv (eval_sym_err s) \<and> reads_only_rv (sym_leaves s) (eval_sym_err s)"
proof (induction s)
  case (SymRat r)
  have m: "(\<lambda>_. Some (of_rat r)) \<in> measurable (PiM {} (\<lambda>_. real_err_M)) real_err_M"
    by (rule measurable_const) simp
  have rv: "is_rv (\<lambda>_. Some (of_rat r))"
    unfolding is_rv_def by (intro exI[of _ "{}"] exI[of _ "\<lambda>_. Some (of_rat r)"]) (simp add: m)
  show ?case using rv by (simp add: reads_only_rv_def)
next
  case (SymLeaf i)
  from F4_proj_rv[of i] show ?case
    by (simp add: proj_inst_def[abs_def])
next
  case (SymOp bop a b)
  show ?case
  proof (cases "sym_has_leaf a \<or> sym_has_leaf b")
    case False
    then have nla: "\<not> sym_has_leaf a" and nlb: "\<not> sym_has_leaf b" by simp_all
    let ?c = "strict_op bop (eval_sym_err a (\<lambda>_. None)) (eval_sym_err b (\<lambda>_. None))"
    have eq_c: "eval_sym_err (SymOp bop a b) = (\<lambda>_. ?c)"
      by (intro ext; simp; rule arg_cong2[where f="strict_op bop"]; rule eval_sym_err_const; simp add: nla nlb)
    have m: "(\<lambda>_. ?c) \<in> measurable (PiM {} (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_const) simp
    have rv: "is_rv (eval_sym_err (SymOp bop a b))"
      unfolding is_rv_def eq_c by (intro exI[of _ "{}"] exI[of _ "\<lambda>_. ?c"]) (simp add: m)
    have ro: "reads_only_rv (sym_leaves (SymOp bop a b)) (eval_sym_err (SymOp bop a b))"
      unfolding eq_c by (simp add: reads_only_rv_def)
    from rv ro show ?thesis by blast
  next
    case True
    have wfa: "wf_scalar (sem_sym_scalar a)" and wfb: "wf_scalar (sem_sym_scalar b)"
      and roa: "reads_only_scalar (sym_leaves a) (sem_sym_scalar a)"
      and rob: "reads_only_scalar (sym_leaves b) (sem_sym_scalar b)"
      using SymOp.IH by (simp_all add: sem_sym_scalar_def)
    from F3_op_RV[OF _ _ wfa wfb roa rob, of bop] True
    have "wf_scalar (op_scalar (sem_sym_scalar a) bop (sem_sym_scalar b)) \<and>
          reads_only_scalar (sym_leaves a \<union> sym_leaves b) (op_scalar (sem_sym_scalar a) bop (sem_sym_scalar b))"
      by simp
    moreover have "op_scalar (sem_sym_scalar a) bop (sem_sym_scalar b) =
                   SRV (eval_sym_err (SymOp bop a b))"
    proof (cases "sym_has_leaf a")
      case True_a: True
      show ?thesis
      proof (cases "sym_has_leaf b")
        case True
        with True_a show ?thesis by (simp add: sem_sym_scalar_def fun_eq_iff)
      next
        case False
        have eq: "(\<lambda>\<omega>. strict_op bop (eval_sym_err a \<omega>) (eval_sym_err b (\<lambda>_. None))) =
                  eval_sym_err (SymOp bop a b)"
          by (intro ext; simp; rule arg_cong2[where f="strict_op bop"]; rule refl eval_sym_err_const[OF False])
        from True_a False eq show ?thesis
          by (simp add: sem_sym_scalar_def)
      qed
    next
      case False_a: False
      from True False_a have True_b: "sym_has_leaf b" by simp
      have eq: "(\<lambda>\<omega>. strict_op bop (eval_sym_err a (\<lambda>_. None)) (eval_sym_err b \<omega>)) =
                eval_sym_err (SymOp bop a b)"
        by (intro ext; simp; rule arg_cong2[where f="strict_op bop"]; rule eval_sym_err_const[OF False_a] refl)
      from False_a True_b eq show ?thesis
        by (simp add: sem_sym_scalar_def)
    qed
    ultimately have "wf_scalar (SRV (eval_sym_err (SymOp bop a b))) \<and>
                     reads_only_scalar (sym_leaves a \<union> sym_leaves b) (SRV (eval_sym_err (SymOp bop a b)))"
      by simp
    moreover have "eval_sym_err (SymOp bop a b) =
                   (\<lambda>c. strict_op bop (eval_sym_err a c) (eval_sym_err b c))"
      by (intro ext) simp
    ultimately show ?thesis by simp
  qed
next
  case (SymDot xs ys)
  show ?case
  proof (cases "xs = [] \<or> ys = []")
    case True
    then have eq: "eval_sym_err (SymDot xs ys) = (\<lambda>_. strict_sum [])"
      by (auto simp: fun_eq_iff)
    have m: "(\<lambda>_. strict_sum []) \<in> measurable (PiM {} (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_const) simp
    have rv: "is_rv (eval_sym_err (SymDot xs ys))"
      unfolding is_rv_def by (intro exI[of _ "{}"] exI[of _ "\<lambda>_. strict_sum []"]) (simp add: m eq)
    show ?thesis using rv eq by (simp add: reads_only_rv_def)
  next
    case False
    let ?n = "min (length xs) (length ys)"
    let ?xs' = "take ?n xs" and ?ys' = "take ?n ys"
    have ne: "?xs' \<noteq> []" and len_eq: "length ?xs' = length ?ys'" using False by simp_all
    let ?T = "sym_leaves (SymDot xs ys)"
    have finT: "finite ?T" by simp
    have ok1: "\<forall>v \<in> set (map sem_sym_scalar ?xs'). wf_scalar v \<and> reads_only_scalar ?T v"
    proof
      fix v assume "v \<in> set (map sem_sym_scalar ?xs')"
      then obtain x where x: "x \<in> set ?xs'" "v = sem_sym_scalar x" by auto
      from x(1) have xin: "x \<in> set xs" by (meson in_set_takeD)
      from SymDot.IH(1)[OF xin] have rv: "is_rv (eval_sym_err x)"
        and ro: "reads_only_rv (sym_leaves x) (eval_sym_err x)" by blast+
      have sub: "sym_leaves x \<subseteq> ?T" using xin by auto
      from F1_enlarge_rv[OF ro sub] rv x(2) show "wf_scalar v \<and> reads_only_scalar ?T v"
        by (simp add: sem_sym_scalar_def)
    qed
    have ok2: "\<forall>w \<in> set (map sem_sym_scalar ?ys'). wf_scalar w \<and> reads_only_scalar ?T w"
    proof
      fix w assume "w \<in> set (map sem_sym_scalar ?ys')"
      then obtain y where y: "y \<in> set ?ys'" "w = sem_sym_scalar y" by auto
      from y(1) have yin: "y \<in> set ys" by (meson in_set_takeD)
      from SymDot.IH(2)[OF yin] have rv: "is_rv (eval_sym_err y)"
        and ro: "reads_only_rv (sym_leaves y) (eval_sym_err y)" by blast+
      have sub: "sym_leaves y \<subseteq> ?T" using yin by auto
      from F1_enlarge_rv[OF ro sub] rv y(2) show "wf_scalar w \<and> reads_only_scalar ?T w"
        by (simp add: sem_sym_scalar_def)
    qed
    have m2: "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>))
                   (map sem_sym_scalar ?xs') (map sem_sym_scalar ?ys') =
              map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err a \<omega>) xs) (map (\<lambda>b. eval_sym_err b \<omega>) ys)" for \<omega>
      by (intro nth_equalityI) simp_all
    show ?thesis
    proof (cases "(\<forall>v \<in> set (map sem_sym_scalar ?xs'). is_sreal v) \<and>
                  (\<forall>w \<in> set (map sem_sym_scalar ?ys'). is_sreal w)")
      case True
      then have nl_xs: "\<forall>x \<in> set ?xs'. \<not> sym_has_leaf x" and nl_ys: "\<forall>y \<in> set ?ys'. \<not> sym_has_leaf y"
        by auto
      let ?c = "strict_sum (map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err a (\<lambda>_. None)) ?xs')
                                                 (map (\<lambda>b. eval_sym_err b (\<lambda>_. None)) ?ys'))"
      have eq_c: "eval_sym_err (SymDot xs ys) = (\<lambda>_. ?c)"
      proof (intro ext)
        fix \<omega>
        have mxs: "map (\<lambda>a. eval_sym_err a \<omega>) ?xs' = map (\<lambda>a. eval_sym_err a (\<lambda>_. None)) ?xs'"
          using nl_xs by (auto intro: eval_sym_err_const)
        have mys: "map (\<lambda>b. eval_sym_err b \<omega>) ?ys' = map (\<lambda>b. eval_sym_err b (\<lambda>_. None)) ?ys'"
          using nl_ys by (auto intro: eval_sym_err_const)
        have m23: "map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err a \<omega>) xs) (map (\<lambda>b. eval_sym_err b \<omega>) ys) =
                   map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err a \<omega>) ?xs') (map (\<lambda>b. eval_sym_err b \<omega>) ?ys')"
          by (intro nth_equalityI) simp_all
        show "eval_sym_err (SymDot xs ys) \<omega> = ?c"
          by (simp add: mxs mys m23)
      qed
      have m: "(\<lambda>_. ?c) \<in> measurable (PiM {} (\<lambda>_. real_err_M)) real_err_M"
        by (rule measurable_const) simp
      have rv: "is_rv (eval_sym_err (SymDot xs ys))"
        unfolding is_rv_def eq_c by (intro exI[of _ "{}"] exI[of _ "\<lambda>_. ?c"]) (simp add: m)
      have ro: "reads_only_rv ?T (eval_sym_err (SymDot xs ys))"
        unfolding eq_c by (simp add: reads_only_rv_def)
      from rv ro show ?thesis by blast
    next
      case False
      have eq_rv: "(\<lambda>\<omega>. strict_sum (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>))
                         (map sem_sym_scalar ?xs') (map sem_sym_scalar ?ys'))) =
                   eval_sym_err (SymDot xs ys)"
        by (intro ext) (simp add: m2)
      have op_eq: "op_val (VVec (map sem_sym_scalar ?xs')) Mul (VVec (map sem_sym_scalar ?ys')) =
                   Some (VScalar (SRV (eval_sym_err (SymDot xs ys))))"
        using ne len_eq False eq_rv by simp
      from F3_op_Dot[OF finT finT _ _ ok1 ok2 op_eq] ne len_eq
      have rv: "is_rv (eval_sym_err (SymDot xs ys))"
        and ro: "reads_only_rv ?T (eval_sym_err (SymDot xs ys))" by simp_all
      from rv ro show ?thesis by blast
    qed
  qed
qed

section \<open>Law-Table Realisation, Symbolic Typing, and Operations\<close>

definition table_of_laws :: "law_env \<Rightarrow> string list \<Rightarrow> law_table" where
  "table_of_laws L ks i = (if i < length ks then Some (embed_real_law (L (ks ! i))) else None)"

lemma dom_table_of_laws[simp]: "dom (table_of_laws L ks) = {..<length ks}"
  by (auto simp: table_of_laws_def dom_def)

lemma wf_table_of_laws[simp]: "wf_law_env L \<Longrightarrow> wf_table (table_of_laws L ks)"
  by (auto simp: wf_table_def table_of_laws_def wf_law_env_def is_err_law_embed_real_law)

lemma fresh_inst_table_of_laws[simp]: "fresh_inst (table_of_laws L ks) = length ks"
  unfolding fresh_inst_def
  by (rule Least_equality) auto

lemma table_of_laws_snoc[simp]:
  "(table_of_laws L ks)(length ks \<mapsto> embed_real_law (L k)) = table_of_laws L (ks @ [k])"
  by (intro ext) (auto simp: table_of_laws_def nth_append)

lemma table_of_laws_append_ext[simp]:
  "table_of_laws L ks \<sqsubseteq> table_of_laws L (ks @ ks')"
  by (auto simp: table_of_laws_def table_ext_def map_le_def nth_append)

fun sym_scalar_has_type :: "nat \<Rightarrow> sym_scalar \<Rightarrow> scalar_ty \<Rightarrow> bool" where
  "sym_scalar_has_type _ s TReal \<longleftrightarrow> \<not> sym_has_leaf s"
| "sym_scalar_has_type n s TDist \<longleftrightarrow> sym_has_leaf s \<and> sym_leaves s \<subseteq> {..<n}"

fun sym_val_has_type :: "nat \<Rightarrow> sym_val \<Rightarrow> ty \<Rightarrow> bool" where
  "sym_val_has_type n (SymScalar s) (TScalar \<alpha>) \<longleftrightarrow> sym_scalar_has_type n s \<alpha>"
| "sym_val_has_type n (SymVec ss) (TVec \<alpha>s) \<longleftrightarrow>
     ss \<noteq> [] \<and> list_all2 (sym_scalar_has_type n) ss \<alpha>s"
| "sym_val_has_type _ _ _ \<longleftrightarrow> False"

lemma sym_scalar_has_type_mono:
  "sym_scalar_has_type n s \<alpha> \<Longrightarrow> n \<le> m \<Longrightarrow> sym_scalar_has_type m s \<alpha>"
  by (cases \<alpha>) auto

lemma sym_val_has_type_mono:
  assumes "sym_val_has_type n sv \<tau>" "n \<le> m"
  shows "sym_val_has_type m sv \<tau>"
  using assms
  by (cases sv; cases \<tau>) (auto simp: list_all2_conv_all_nth sym_scalar_has_type_mono)

lemma sym_val_has_type_val_has_type:
  assumes "sym_val_has_type (length laws) sv \<tau>"
  shows "val_has_type (table_of_laws L laws) (sem_sym_val sv) \<tau>"
  using assms
proof (cases sv; cases \<tau>)
  case (SymScalar s)
  case (TScalar \<alpha>)
  with assms SymScalar show ?thesis
  proof (cases \<alpha>)
    case TReal
    with assms SymScalar TScalar show ?thesis by (simp add: sem_sym_scalar_def)
  next
    case TDist
    with assms SymScalar TScalar
    have hl: "sym_has_leaf s" and sub: "sym_leaves s \<subseteq> {..<length laws}" by simp_all
    from wf_eval_sym_err[of s]
    have rv: "is_rv (eval_sym_err s)" and ro: "reads_only_rv (sym_leaves s) (eval_sym_err s)"
      by simp_all
    from F1_enlarge_rv[OF ro sub] have "reads_only_rv {..<length laws} (eval_sym_err s)" .
    with rv hl SymScalar TScalar TDist show ?thesis by (simp add: sem_sym_scalar_def)
  qed
next
  case (SymVec ss)
  case (TVec \<alpha>s)
  with assms SymVec
  have ne: "ss \<noteq> []" and l2: "list_all2 (sym_scalar_has_type (length laws)) ss \<alpha>s"
    by simp_all
  have "\<forall>i < length ss. scalar_has_type (table_of_laws L laws) (sem_sym_scalar (ss ! i)) (\<alpha>s ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length ss"
    with l2 have t: "sym_scalar_has_type (length laws) (ss ! i) (\<alpha>s ! i)"
      by (auto simp: list_all2_conv_all_nth)
    from wf_eval_sym_err[of "ss ! i"]
    have rv: "is_rv (eval_sym_err (ss ! i))"
      and ro: "reads_only_rv (sym_leaves (ss ! i)) (eval_sym_err (ss ! i))" by simp_all
    show "scalar_has_type (table_of_laws L laws) (sem_sym_scalar (ss ! i)) (\<alpha>s ! i)"
    proof (cases "\<alpha>s ! i")
      case TReal
      with t show ?thesis by (simp add: sem_sym_scalar_def)
    next
      case TDist
      with t have hl: "sym_has_leaf (ss ! i)" and sub: "sym_leaves (ss ! i) \<subseteq> {..<length laws}" by simp_all
      from F1_enlarge_rv[OF ro] sub have "reads_only_rv {..<length laws} (eval_sym_err (ss ! i))" by simp
      with rv hl TDist show ?thesis by (simp add: sem_sym_scalar_def)
    qed
  qed
  with SymVec TVec ne l2 show ?thesis
    by (auto simp: list_all2_conv_all_nth)
qed simp_all

lemma obs_equiv_scalar_has_type:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 z = Some (VScalar a1)" and h2: "\<eta>2 z = Some (VScalar a2)"
    and st2: "scalar_has_type \<Sigma>2 a2 \<alpha>"
  shows "scalar_has_type \<Sigma>1 a1 \<alpha>"
proof -
  from eq have sh_eq: "shape_env \<eta>1 z = shape_env \<eta>2 z" by (simp add: obs_equiv_def obs_def)
  with h1 h2 have sha: "shape_scalar a1 = shape_scalar a2" by (simp add: shape_env_def)
  from wf1 h1 have wfa1: "wf_scalar a1" and ro1: "reads_only_scalar (dom \<Sigma>1) a1"
    by (auto simp: wf_state_def dest!: spec[where x=z])
  from sha st2 wfa1 ro1 show ?thesis
    by (cases \<alpha>; cases a1; cases a2) simp_all
qed

lemma obs_equiv_val_has_type:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 z = Some v1" and h2: "\<eta>2 z = Some v2"
    and vt2: "val_has_type \<Sigma>2 v2 \<tau>"
  shows "val_has_type \<Sigma>1 v1 \<tau>"
proof -
  from eq have sh_eq: "shape_env \<eta>1 z = shape_env \<eta>2 z" by (simp add: obs_equiv_def obs_def)
  with h1 h2 have shv: "shape_val v1 = shape_val v2" by (simp add: shape_env_def)
  from wf1 h1 have wfv1: "wf_val v1" and ro1: "reads_only_val (dom \<Sigma>1) v1"
    unfolding wf_state_def by auto
  show ?thesis
  proof (cases v1)
    case (VScalar a1)
    show ?thesis
    proof (cases v2)
      case (VScalar a2)
      show ?thesis
      proof (cases \<tau>)
        case (TScalar \<alpha>)
        from h1 h2 \<open>v1 = VScalar a1\<close> \<open>v2 = VScalar a2\<close>
        have h1': "\<eta>1 z = Some (VScalar a1)" and h2': "\<eta>2 z = Some (VScalar a2)" by simp_all
        from obs_equiv_scalar_has_type[OF wf1 wf2 eq h1' h2'] vt2 TScalar \<open>v1 = VScalar a1\<close> \<open>v2 = VScalar a2\<close>
        show ?thesis by simp
      qed (use shv vt2 \<open>v1 = VScalar a1\<close> \<open>v2 = VScalar a2\<close> in simp_all)
    qed (use shv vt2 \<open>v1 = VScalar a1\<close> in simp_all)
  next
    case (VVec vs1)
    note v1_eq = VVec
    show ?thesis
    proof (cases v2)
      case (VVec vs2)
      show ?thesis
      proof (cases \<tau>)
        case (TVec \<alpha>s)
        from shv vt2 v1_eq \<open>v2 = VVec vs2\<close> TVec
        have l12: "length vs1 = length vs2" and l2: "list_all2 (scalar_has_type \<Sigma>2) vs2 \<alpha>s"
          and ne1: "vs1 \<noteq> []"
          by (auto dest: map_eq_imp_length_eq list_all2_lengthD)
        have all_elem: "scalar_has_type \<Sigma>1 (vs1 ! i) (\<alpha>s ! i)" if i: "i < length vs1" for i
        proof -
          from i v1_eq wfv1 ro1 have wfi: "wf_scalar (vs1 ! i)" and roi: "reads_only_scalar (dom \<Sigma>1) (vs1 ! i)"
            by auto
          from shv v1_eq \<open>v2 = VVec vs2\<close> have m_eq: "map shape_scalar vs1 = map shape_scalar vs2" by simp
          from arg_cong[OF m_eq, of "\<lambda>xs. xs ! i"] i l12
          have shi: "shape_scalar (vs1 ! i) = shape_scalar (vs2 ! i)" by simp
          from i l12 l2 have sti: "scalar_has_type \<Sigma>2 (vs2 ! i) (\<alpha>s ! i)"
            by (auto simp: list_all2_conv_all_nth)
          from shi sti wfi roi show ?thesis
            by (cases "\<alpha>s ! i"; cases "vs1 ! i"; cases "vs2 ! i") simp_all
        qed
        with v1_eq TVec ne1 l12 l2 show ?thesis
          by (auto simp: list_all2_conv_all_nth)
      qed (use shv vt2 v1_eq \<open>v2 = VVec vs2\<close> in simp_all)
    qed (use shv vt2 v1_eq in simp_all)
  qed
qed

lemma sym_scalar_has_type_op:
  assumes "sym_scalar_has_type n a \<alpha>" "sym_scalar_has_type n b \<beta>"
  shows "sym_scalar_has_type n (sym_op bop a b) (scalar_join \<alpha> \<beta>)"
  using assms sym_leaves_op[of bop a b]
  by (cases \<alpha>; cases \<beta>; auto simp: subset_iff; force simp: sym_has_leaf_iff)

lemma foldl_scalar_join_TReal:
  "foldl scalar_join init xs = TReal \<longleftrightarrow> (init = TReal \<and> (\<forall>x \<in> set xs. x = TReal))"
proof (induction xs arbitrary: init)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  show ?case using Cons.IH[of "scalar_join init a"] by (cases init; cases a) simp_all
qed

definition sym_op_val :: "ty \<Rightarrow> sym_val \<Rightarrow> binop \<Rightarrow> ty \<Rightarrow> sym_val \<Rightarrow> (ty \<times> sym_val) option" where
  "sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 = (case (\<tau>1, sv1, \<tau>2, sv2) of
     (TScalar \<alpha>, SymScalar a, TScalar \<beta>, SymScalar b) \<Rightarrow>
       Some (TScalar (scalar_join \<alpha> \<beta>), SymScalar (sym_op bop a b))
   | (TVec \<alpha>s, SymVec vs, TVec \<beta>s, SymVec ws) \<Rightarrow>
       if \<alpha>s \<noteq> [] \<and> length \<alpha>s = length \<beta>s \<and> length vs = length \<alpha>s \<and> length ws = length \<beta>s
       then (case bop of
               Add \<Rightarrow> Some (TVec (map2 scalar_join \<alpha>s \<beta>s), SymVec (map2 (sym_op Add) vs ws))
             | Sub \<Rightarrow> Some (TVec (map2 scalar_join \<alpha>s \<beta>s), SymVec (map2 (sym_op Sub) vs ws))
             | Mul \<Rightarrow> Some (TScalar (foldl scalar_join TReal (map2 scalar_join \<alpha>s \<beta>s)), SymScalar (SymDot vs ws))
             | Div \<Rightarrow> None)
       else None
   | (TVec \<alpha>s, SymVec vs, TScalar \<beta>, SymScalar c) \<Rightarrow>
       if \<alpha>s \<noteq> [] \<and> length vs = length \<alpha>s
       then (case bop of
               Mul \<Rightarrow> Some (TVec (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s), SymVec (map (\<lambda>v. sym_op Mul v c) vs))
             | Div \<Rightarrow> Some (TVec (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s), SymVec (map (\<lambda>v. sym_op Div v c) vs))
             | _ \<Rightarrow> None)
       else None
   | (TScalar \<beta>, SymScalar c, TVec \<alpha>s, SymVec vs) \<Rightarrow>
       if \<alpha>s \<noteq> [] \<and> length vs = length \<alpha>s \<and> bop = Mul
       then Some (TVec (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s), SymVec (map (\<lambda>v. sym_op Mul v c) vs))
       else None
   | _ \<Rightarrow> None)"

lemma sym_op_val_sound:
  assumes "sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 = Some (\<tau>', sv')"
    and "sym_val_has_type n sv1 \<tau>1" "sym_val_has_type n sv2 \<tau>2"
  shows "sym_val_has_type n sv' \<tau>' \<and>
         op_val (sem_sym_val sv1) bop (sem_sym_val sv2) = Some (sem_sym_val sv')"
proof (cases \<tau>1)
  case (TScalar \<alpha>)
  show ?thesis
  proof (cases \<tau>2)
    case (TScalar \<beta>)
    from assms(2,3) \<open>\<tau>1 = TScalar \<alpha>\<close> TScalar obtain a b where
      s1: "sv1 = SymScalar a" and s2: "sv2 = SymScalar b" and
      t1: "sym_scalar_has_type n a \<alpha>" and t2: "sym_scalar_has_type n b \<beta>"
      by (cases sv1; cases sv2) auto
    from assms(1) \<open>\<tau>1 = TScalar \<alpha>\<close> TScalar s1 s2
    have out: "\<tau>' = TScalar (scalar_join \<alpha> \<beta>)" "sv' = SymScalar (sym_op bop a b)"
      by (auto simp: sym_op_val_def)
    from sym_scalar_has_type_op[OF t1 t2] out s1 s2 sem_sym_scalar_op[of bop a b]
    show ?thesis by simp
  next
    case (TVec \<beta>s)
    from assms(2,3) \<open>\<tau>1 = TScalar \<alpha>\<close> TVec obtain c vs where
      s1: "sv1 = SymScalar c" and s2: "sv2 = SymVec vs" and
      tc: "sym_scalar_has_type n c \<alpha>" and ne: "vs \<noteq> []" and
      l2: "list_all2 (sym_scalar_has_type n) vs \<beta>s"
      by (cases sv1; cases sv2) auto
    from assms(1) \<open>\<tau>1 = TScalar \<alpha>\<close> TVec s1 s2
    have bop: "bop = Mul" and ne_b: "\<beta>s \<noteq> []" and lvb: "length vs = length \<beta>s"
      and out: "\<tau>' = TVec (map (\<lambda>\<beta>. scalar_join \<beta> \<alpha>) \<beta>s)"
               "sv' = SymVec (map (\<lambda>v. sym_op Mul v c) vs)"
      by (auto simp: sym_op_val_def split: if_splits)
    have wt: "list_all2 (sym_scalar_has_type n) (map (\<lambda>v. sym_op Mul v c) vs) (map (\<lambda>\<beta>. scalar_join \<beta> \<alpha>) \<beta>s)"
      using l2 tc by (auto simp: list_all2_conv_all_nth sym_scalar_has_type_op)
    with out ne s1 s2 bop sem_sym_scalar_op[of Mul _ c] show ?thesis
      by (auto simp: comp_def)
  qed
next
  case (TVec \<alpha>s)
  show ?thesis
  proof (cases \<tau>2)
    case (TScalar \<beta>)
    from assms(2,3) TVec TScalar obtain vs c where
      s1: "sv1 = SymVec vs" and s2: "sv2 = SymScalar c" and
      ne: "vs \<noteq> []" and l2: "list_all2 (sym_scalar_has_type n) vs \<alpha>s" and
      tc: "sym_scalar_has_type n c \<beta>"
      by (cases sv1; cases sv2) auto
    from assms(1) TVec TScalar s1 s2
    have bop_cases: "bop = Mul \<or> bop = Div" and ne_a: "\<alpha>s \<noteq> []" and lva: "length vs = length \<alpha>s"
      and out: "\<tau>' = TVec (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s)"
               "sv' = SymVec (map (\<lambda>v. sym_op bop v c) vs)"
      by (auto simp: sym_op_val_def split: binop.splits if_splits)
    have wt: "list_all2 (sym_scalar_has_type n) (map (\<lambda>v. sym_op bop v c) vs) (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s)"
      using l2 tc by (auto simp: list_all2_conv_all_nth sym_scalar_has_type_op)
    from bop_cases show ?thesis
    proof
      assume "bop = Mul"
      with wt out ne s1 s2 sem_sym_scalar_op[of Mul _ c] show ?thesis
        by (auto simp: comp_def)
    next
      assume "bop = Div"
      with wt out ne s1 s2 sem_sym_scalar_op[of Div _ c] show ?thesis
        by (auto simp: comp_def)
    qed
  next
    case (TVec \<beta>s)
    from assms(2,3) \<open>\<tau>1 = TVec \<alpha>s\<close> TVec obtain vs ws where
      s1: "sv1 = SymVec vs" and s2: "sv2 = SymVec ws" and
      nev: "vs \<noteq> []" and l2a: "list_all2 (sym_scalar_has_type n) vs \<alpha>s" and
      new: "ws \<noteq> []" and l2b: "list_all2 (sym_scalar_has_type n) ws \<beta>s"
      by (cases sv1; cases sv2) auto
    from assms(1) \<open>\<tau>1 = TVec \<alpha>s\<close> TVec s1 s2
    have len_ab: "length \<alpha>s = length \<beta>s" and len_va: "length vs = length \<alpha>s" and len_wb: "length ws = length \<beta>s"
      and bop_ne: "bop \<noteq> Div"
      by (auto simp: sym_op_val_def split: if_splits binop.splits)
    have len_vw: "length vs = length ws" using len_ab len_va len_wb by simp
    have nea: "\<alpha>s \<noteq> []" using nev len_va by auto
    show ?thesis
    proof (cases bop)
      case Add
      from assms(1) \<open>\<tau>1 = TVec \<alpha>s\<close> TVec s1 s2 Add len_ab len_va len_wb nev nea
      have out: "\<tau>' = TVec (map2 scalar_join \<alpha>s \<beta>s)" "sv' = SymVec (map2 (sym_op Add) vs ws)"
        by (auto simp: sym_op_val_def)
      have wt: "list_all2 (sym_scalar_has_type n) (map2 (sym_op Add) vs ws) (map2 scalar_join \<alpha>s \<beta>s)"
        using l2a l2b len_ab len_va len_wb
        by (auto simp: list_all2_conv_all_nth sym_scalar_has_type_op)
      moreover have "map2 (\<lambda>v w. op_scalar v Add w) (map sem_sym_scalar vs) (map sem_sym_scalar ws) =
                     map sem_sym_scalar (map2 (sym_op Add) vs ws)"
        using len_vw by (intro nth_equalityI) (simp_all add: sem_sym_scalar_op)
      ultimately show ?thesis using out nev new len_vw s1 s2 Add by simp
    next
      case Sub
      from assms(1) \<open>\<tau>1 = TVec \<alpha>s\<close> TVec s1 s2 Sub len_ab len_va len_wb nev nea
      have out: "\<tau>' = TVec (map2 scalar_join \<alpha>s \<beta>s)" "sv' = SymVec (map2 (sym_op Sub) vs ws)"
        by (auto simp: sym_op_val_def)
      have wt: "list_all2 (sym_scalar_has_type n) (map2 (sym_op Sub) vs ws) (map2 scalar_join \<alpha>s \<beta>s)"
        using l2a l2b len_ab len_va len_wb
        by (auto simp: list_all2_conv_all_nth sym_scalar_has_type_op)
      moreover have "map2 (\<lambda>v w. op_scalar v Sub w) (map sem_sym_scalar vs) (map sem_sym_scalar ws) =
                     map sem_sym_scalar (map2 (sym_op Sub) vs ws)"
        using len_vw by (intro nth_equalityI) (simp_all add: sem_sym_scalar_op)
      ultimately show ?thesis using out nev new len_vw s1 s2 Sub by simp
    next
      case Mul
      from assms(1) \<open>\<tau>1 = TVec \<alpha>s\<close> TVec s1 s2 Mul len_ab len_va len_wb nev nea
      have out: "\<tau>' = TScalar (foldl scalar_join TReal (map2 scalar_join \<alpha>s \<beta>s))"
                "sv' = SymScalar (SymDot vs ws)"
        by (auto simp: sym_op_val_def)
      have wt: "sym_scalar_has_type n (SymDot vs ws) (foldl scalar_join TReal (map2 scalar_join \<alpha>s \<beta>s))"
      proof (cases "foldl scalar_join TReal (map2 scalar_join \<alpha>s \<beta>s)")
        case TReal
        then have "\<forall>i < length vs. \<alpha>s ! i = TReal \<and> \<beta>s ! i = TReal"
        proof (intro allI impI)
          fix i assume i: "i < length vs"
          with TReal len_ab len_va len_wb
          have "scalar_join (\<alpha>s ! i) (\<beta>s ! i) = TReal"
            by (auto simp: foldl_scalar_join_TReal set_zip)
          then show "\<alpha>s ! i = TReal \<and> \<beta>s ! i = TReal"
            by (cases "\<alpha>s ! i"; cases "\<beta>s ! i") auto
        qed
        with l2a l2b len_ab len_va len_wb
        have "\<not> sym_has_leaf (SymDot vs ws)"
          by (auto simp: list_all2_conv_all_nth in_set_conv_nth)
        with TReal show ?thesis by simp
      next
        case TDist
        from TDist have "\<exists>x \<in> set (map2 scalar_join \<alpha>s \<beta>s). x \<noteq> TReal"
          using foldl_scalar_join_TReal[of TReal "map2 scalar_join \<alpha>s \<beta>s"] by auto
        then obtain i where i: "i < length vs" "scalar_join (\<alpha>s ! i) (\<beta>s ! i) \<noteq> TReal"
          using len_ab len_va len_wb by (auto simp: in_set_conv_nth)
        from i(2) have sc_d: "scalar_join (\<alpha>s ! i) (\<beta>s ! i) = TDist"
          by (cases "scalar_join (\<alpha>s ! i) (\<beta>s ! i)") auto
        from i(1) l2a l2b len_ab len_va len_wb
        have ta: "sym_scalar_has_type n (vs ! i) (\<alpha>s ! i)"
          and tb: "sym_scalar_has_type n (ws ! i) (\<beta>s ! i)"
          by (auto simp: list_all2_conv_all_nth)
        have hl_el: "sym_has_leaf (vs ! i) \<or> sym_has_leaf (ws ! i)"
          using ta tb sc_d by (cases "\<alpha>s ! i"; cases "\<beta>s ! i") auto
        with i(1) len_vw have hl: "sym_has_leaf (SymDot vs ws)"
          by (auto simp: nth_mem)
        have sub: "sym_leaves (SymDot vs ws) \<subseteq> {..<n}"
        proof -
          have s1': "sym_leaves v \<subseteq> {..<n}" if "v \<in> set vs" for v
          proof -
            from that obtain k where k: "k < length vs" "vs ! k = v" by (meson in_set_conv_nth)
            with l2a have "sym_scalar_has_type n v (\<alpha>s ! k)" by (auto simp: list_all2_conv_all_nth)
            then show ?thesis by (cases "\<alpha>s ! k") (auto simp: sym_has_leaf_iff)
          qed
          have s2': "sym_leaves w \<subseteq> {..<n}" if "w \<in> set ws" for w
          proof -
            from that obtain k where k: "k < length ws" "ws ! k = w" by (meson in_set_conv_nth)
            with l2b have "sym_scalar_has_type n w (\<beta>s ! k)" by (auto simp: list_all2_conv_all_nth)
            then show ?thesis by (cases "\<beta>s ! k") (auto simp: sym_has_leaf_iff)
          qed
          from s1' s2' show ?thesis by auto
        qed
        from TDist hl sub show ?thesis by simp
      qed
      with out sem_sym_scalar_dot[OF nev len_vw] s1 s2 Mul show ?thesis by simp
    next
      case Div
      with bop_ne show ?thesis by simp
    qed
  qed
qed

section \<open>Symbolic Re-preparation and History Replay\<close>

fun sym_fresh_scalar_inst :: "sym_scalar \<Rightarrow> string list \<Rightarrow> sym_scalar \<times> string list" where
  "sym_fresh_scalar_inst s laws =
     (if sym_has_leaf s then
        let ls = remdups (sym_leaves_list s);
            n = length laws;
            laws' = laws @ map (\<lambda>i. laws ! i) ls;
            pairs = zip ls [n ..< n + length ls];
            \<pi> = (\<lambda>i. case map_of pairs i of Some j \<Rightarrow> j | None \<Rightarrow> i)
        in (sym_rename \<pi> s, laws')
      else (s, laws))"

lemma map_of_zip_inj:
  assumes "distinct xs" "length xs = length ys" "distinct ys"
  shows "inj_on (\<lambda>i. case map_of (zip xs ys) i of Some j \<Rightarrow> j | None \<Rightarrow> i) (set xs)"
proof (rule inj_onI)
  fix x1 x2 assume x1: "x1 \<in> set xs" and x2: "x2 \<in> set xs"
    and eq: "(case map_of (zip xs ys) x1 of Some j \<Rightarrow> j | None \<Rightarrow> x1) =
             (case map_of (zip xs ys) x2 of Some j \<Rightarrow> j | None \<Rightarrow> x2)"
  from assms(1,2) x1 obtain k1 where k1: "k1 < length xs" "xs ! k1 = x1"
    and m1: "map_of (zip xs ys) x1 = Some (ys ! k1)"
    by (metis in_set_conv_nth map_of_zip_nth)
  from assms(1,2) x2 obtain k2 where k2: "k2 < length xs" "xs ! k2 = x2"
    and m2: "map_of (zip xs ys) x2 = Some (ys ! k2)"
    by (metis in_set_conv_nth map_of_zip_nth)
  from eq m1 m2 have "ys ! k1 = ys ! k2" by simp
  with assms(2,3) k1 k2 show "x1 = x2" by (simp add: nth_eq_iff_index_eq)
qed

lemma sym_fresh_scalar_inst_witness:
  assumes "sym_leaves s \<subseteq> {..<length laws}"
    and "sym_fresh_scalar_inst s laws = (s', laws')"
  shows "\<exists>laws_ext \<pi>.
           laws' = laws @ laws_ext \<and>
           s' = sym_rename \<pi> s \<and>
           sym_leaves s' \<subseteq> {..<length laws'} \<and>
           inj_on \<pi> (sym_leaves s) \<and>
           \<pi> ` sym_leaves s \<subseteq> {length laws ..< length laws'} \<and>
           (\<forall>t \<in> sym_leaves s. laws' ! (\<pi> t) = laws ! t)"
proof (cases "sym_has_leaf s")
  case False
  with assms have "laws' = laws" "s' = s" "sym_leaves s = {}"
    by (simp_all add: sym_has_leaf_iff)
  then show ?thesis
    by (intro exI[of _ "[]"] exI[of _ id]) auto
next
  case True
  let ?ls = "remdups (sym_leaves_list s)"
  let ?n = "length laws"
  let ?ext = "map (\<lambda>i. laws ! i) ?ls"
  let ?ys = "[?n ..< ?n + length ?ls]"
  let ?pairs = "zip ?ls ?ys"
  let ?\<pi> = "\<lambda>i. case map_of ?pairs i of Some j \<Rightarrow> j | None \<Rightarrow> i"
  from True assms(2) have l': "laws' = laws @ ?ext" and s': "s' = sym_rename ?\<pi> s"
    by (simp_all add: Let_def)
  have d_ls: "distinct ?ls" and set_ls: "set ?ls = sym_leaves s" by simp_all
  have len_ys: "length ?ls = length ?ys" and d_ys: "distinct ?ys" by simp_all
  have inj: "inj_on ?\<pi> (sym_leaves s)"
    using map_of_zip_inj[OF d_ls len_ys d_ys] set_ls by simp
  have img_and_law: "?\<pi> t \<in> {?n ..< length laws'} \<and> laws' ! (?\<pi> t) = laws ! t" if t: "t \<in> sym_leaves s" for t
  proof -
    from t set_ls have "t \<in> set ?ls" by simp
    then obtain k where k: "k < length ?ls" "?ls ! k = t" by (meson in_set_conv_nth)
    from k(1) len_ys have ky: "k < length ?ys" by simp
    from map_of_zip_nth[OF len_ys d_ls ky] k(2)
    have "map_of ?pairs t = Some (?ys ! k)" by simp
    moreover have "?ys ! k = ?n + k" using k(1) by simp
    ultimately have pt: "?\<pi> t = ?n + k" by simp
    from k(1) l' have len': "length laws' = ?n + length ?ls" by simp
    from pt k len' l' show ?thesis by (auto simp: nth_append)
  qed
  from l' s' inj img_and_law show ?thesis
    by (intro exI[of _ ?ext] exI[of _ ?\<pi>]) auto
qed

lemma sym_fresh_scalar_inst_type:
  assumes "sym_scalar_has_type (length laws) s \<alpha>" "sym_fresh_scalar_inst s laws = (s', laws')"
  shows "length laws \<le> length laws' \<and> sym_scalar_has_type (length laws') s' \<alpha>"
proof (cases \<alpha>)
  case TReal
  with assms show ?thesis by simp
next
  case TDist
  with assms have hl: "sym_has_leaf s" and sub: "sym_leaves s \<subseteq> {..<length laws}" by simp_all
  from sym_fresh_scalar_inst_witness[OF sub assms(2)] hl TDist
  show ?thesis by auto
qed

lemma sym_fresh_scalar_inst_sound:
  assumes wfl: "wf_law_env L"
    and wfe: "wf_state \<eta> (table_of_laws L laws)"
    and sub: "sym_leaves s \<subseteq> {..<length laws}"
    and sym_rep: "sym_fresh_scalar_inst s laws = (s', laws')"
    and rep: "fresh_scalar_inst (table_of_laws L laws) (sem_sym_scalar s) = (a', \<Sigma>'')"
  shows "(\<eta>(x \<mapsto> VScalar (sem_sym_scalar s')), table_of_laws L laws') \<approx> (\<eta>(x \<mapsto> VScalar a'), \<Sigma>'') \<and>
         wf_state (\<eta>(x \<mapsto> VScalar (sem_sym_scalar s'))) (table_of_laws L laws') \<and>
         wf_state (\<eta>(x \<mapsto> VScalar a')) \<Sigma>'' \<and>
         table_of_laws L laws \<sqsubseteq> \<Sigma>''"
proof (cases "sym_has_leaf s")
  case False
  with sym_rep have s': "s' = s" and l': "laws' = laws" by simp_all
  from False have isr: "sem_sym_scalar s = SReal (eval_sym_err s (\<lambda>_. None))"
    by (simp add: sem_sym_scalar_def)
  with rep have a': "a' = SReal (eval_sym_err s (\<lambda>_. None))" and sig: "\<Sigma>'' = table_of_laws L laws"
    by simp_all
  have wf_s: "wf_scalar (SReal (eval_sym_err s (\<lambda>_. None)))"
    and ro_s: "reads_only_scalar (dom (table_of_laws L laws)) (SReal (eval_sym_err s (\<lambda>_. None)))"
    by simp_all
  from wf_state_upd[OF wfe, of "VScalar (SReal (eval_sym_err s (\<lambda>_. None)))" x] wf_s ro_s
  have wfu: "wf_state (\<eta>(x \<mapsto> VScalar (SReal (eval_sym_err s (\<lambda>_. None))))) (table_of_laws L laws)"
    by simp
  with s' l' isr a' sig show ?thesis by (simp add: obs_equiv_def)
next
  case True
  from sym_fresh_scalar_inst_witness[OF sub sym_rep] obtain ext \<pi> where
    ext_l: "laws' = laws @ ext" and s': "s' = sym_rename \<pi> s"
    and inj: "inj_on \<pi> (sym_leaves s)"
    and rng: "\<pi> ` sym_leaves s \<subseteq> {length laws ..< length laws'}"
    and same_l: "\<forall>t \<in> sym_leaves s. laws' ! (\<pi> t) = laws ! t" by blast
  have wf': "wf_table (table_of_laws L laws')" using wfl by simp
  have ext': "table_of_laws L laws \<sqsubseteq> table_of_laws L laws'" using ext_l by simp
  from wf_eval_sym_err[of s]
  have rvx: "is_rv (eval_sym_err s)"
    and rox: "reads_only_rv (sym_leaves s) (eval_sym_err s)" by simp_all
  have disj: "\<pi> ` sym_leaves s \<subseteq> dom (table_of_laws L laws') - dom (table_of_laws L laws)"
    using rng by auto
  have same_tbl: "\<forall>t \<in> sym_leaves s. table_of_laws L laws' (\<pi> t) = table_of_laws L laws t"
  proof
    fix t assume t: "t \<in> sym_leaves s"
    with sub have t_lt: "t < length laws" by auto
    from t rng have pt_lt: "\<pi> t < length laws'" by auto
    from t_lt pt_lt same_l t show "table_of_laws L laws' (\<pi> t) = table_of_laws L laws t"
      by (simp add: table_of_laws_def)
  qed
  have sub_dom: "sym_leaves s \<subseteq> dom (table_of_laws L laws)" using sub by simp
  from True have sem_srv: "sem_sym_scalar s = SRV (eval_sym_err s)"
    by (simp add: sem_sym_scalar_def)
  from rep sem_srv have a'_eq: "a' = SRV (proj_inst (fresh_inst (table_of_laws L laws)))"
    and sig_eq: "\<Sigma>'' = (table_of_laws L laws)(fresh_inst (table_of_laws L laws) \<mapsto> out_law (table_of_laws L laws) (SRV (eval_sym_err s)))"
    by (auto simp: Let_def)
  from True have hl': "sym_has_leaf s'" using s' by simp
  from hl' s' sem_sym_scalar_rename[of \<pi> s] sem_srv
  have sem_s': "sem_sym_scalar s' = SRV (replay_rv \<pi> (eval_sym_err s))"
    by simp
  from replay_rv_obs_equiv[OF wfe wf' ext' rvx finite_sym_leaves sub_dom rox inj disj same_tbl, of x]
       sem_s' a'_eq sig_eq
  show ?thesis by (simp add: Let_def)
qed

end
