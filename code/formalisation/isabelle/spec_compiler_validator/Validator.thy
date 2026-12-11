theory Validator
  imports DistIR
begin

section \<open>Compositional Region-Equivalence Interface\<close>

text \<open>
  Open-state observational equivalence modulo a live-variable region \<open>L :: vname set\<close>.
  Wave 2 uses this interface to factor AST-vs-IR_pre and IR_pre-vs-IR_post soundness.
  Wave 3 extends \<open>sym_op\<close> (via \<open>sym_add_rat\<close>) with proven \<open>strict_op\<close>-sound algebraic
  normalisation (\<open>x + 0 = x\<close>, \<open>0 + x = x\<close>, \<open>x - 0 = x\<close>, \<open>(x \<plusminus> c1) \<plusminus> c2 = x \<plusminus> (c1 \<plusminus> c2)\<close>,
  \<open>c2 + (x \<plusminus> c1) = x \<plusminus> (c2 \<plusminus> c1)\<close>), while intentionally keeping \<open>\<bottom>\<close>-erasing rules
  (\<open>0 * x = 0\<close>, \<open>x * 0 = 0\<close>, \<open>x - x = 0\<close>) absent.

  Unimplemented Stretch Goal extension hooks (DO NOT IMPLEMENT in Stages 0--3):
  - Stretch S1: small-step continuation machine (\<open>M1--M5\<close>) over \<open>region_equiv\<close> frames.
  - Stretch S2: booleans, comparisons, and structured control-flow regions
    (\<open>scf.if\<close> / \<open>scf.for\<close> / \<open>scf.while\<close> / recursion) composing via
    \<open>region_equiv L_in\<close> -> \<open>region_equiv L_out\<close>.
  - Stretch S3: linear register lowering, bitwidth narrowing (\<open>i32\<close>),
    \<open>in-place-updates\<close> consumption checks, ancilla \<open>release\<close>, and MQT \<open>qc\<close>
    circuit lowering.
  - Stretch S4: universal (\<open>\<forall>p\<close>) elaboration / replay compiler correctness
    proofs (\<open>2A+\<close> / \<open>2C\<close>).
\<close>

definition restrict_env :: "vname set \<Rightarrow> val_env \<Rightarrow> val_env" where
  "restrict_env L \<eta> x = (if x \<in> L then \<eta> x else None)"

lemma restrict_env_id[simp]: "restrict_env L (restrict_env L \<eta>) = restrict_env L \<eta>"
  by (intro ext) (simp add: restrict_env_def)

lemma restrict_env_upd_in[simp]:
  "x \<in> L \<Longrightarrow> restrict_env L (\<eta>(x \<mapsto> v)) = (restrict_env L \<eta>)(x \<mapsto> v)"
  by (intro ext) (auto simp: restrict_env_def)

lemma restrict_env_upd_notin[simp]:
  "x \<notin> L \<Longrightarrow> restrict_env L (\<eta>(x \<mapsto> v)) = restrict_env L \<eta>"
  by (intro ext) (auto simp: restrict_env_def)

lemma restrict_env_remove:
  "(restrict_env (insert x L) \<eta>)(x := None) = restrict_env (L - {x}) \<eta>"
  by (intro ext) (auto simp: restrict_env_def)

definition region_equiv :: "vname set \<Rightarrow> val_env \<times> law_table \<Rightarrow> val_env \<times> law_table \<Rightarrow> bool" where
  "region_equiv L S1 S2 \<longleftrightarrow>
     wf_state (restrict_env L (fst S1)) (snd S1) \<and>
     wf_state (restrict_env L (fst S2)) (snd S2) \<and>
     (restrict_env L (fst S1), snd S1) \<approx> (restrict_env L (fst S2), snd S2)"

lemma region_equiv_refl:
  "wf_state (restrict_env L \<eta>) \<Sigma> \<Longrightarrow> region_equiv L (\<eta>, \<Sigma>) (\<eta>, \<Sigma>)"
  by (simp add: region_equiv_def obs_equiv_def)

lemma region_equiv_sym:
  "region_equiv L S1 S2 \<Longrightarrow> region_equiv L S2 S1"
  by (simp add: region_equiv_def obs_equiv_def)

lemma region_equiv_trans:
  "region_equiv L S1 S2 \<Longrightarrow> region_equiv L S2 S3 \<Longrightarrow> region_equiv L S1 S3"
  by (simp add: region_equiv_def obs_equiv_def)

lemma restrict_env_forget_fin:
  assumes "finite D"
  shows "wf_state (restrict_env L \<eta>1) \<Sigma>1 \<Longrightarrow> wf_state (restrict_env L \<eta>2) \<Sigma>2 \<Longrightarrow>
         (restrict_env L \<eta>1, \<Sigma>1) \<approx> (restrict_env L \<eta>2, \<Sigma>2) \<Longrightarrow>
         (restrict_env (L - D) \<eta>1, \<Sigma>1) \<approx> (restrict_env (L - D) \<eta>2, \<Sigma>2) \<and>
         wf_state (restrict_env (L - D) \<eta>1) \<Sigma>1 \<and>
         wf_state (restrict_env (L - D) \<eta>2) \<Sigma>2"
  using assms
proof (induction D arbitrary: L)
  case empty
  then show ?case by simp
next
  case (insert x D)
  from insert.IH[OF insert.prems]
  have eq0: "(restrict_env (L - D) \<eta>1, \<Sigma>1) \<approx> (restrict_env (L - D) \<eta>2, \<Sigma>2)"
    and wf1: "wf_state (restrict_env (L - D) \<eta>1) \<Sigma>1"
    and wf2: "wf_state (restrict_env (L - D) \<eta>2) \<Sigma>2" by blast+
  have u1: "(restrict_env (L - D) \<eta>1)(x := None) = restrict_env (L - insert x D) \<eta>1"
    by (intro ext) (auto simp: restrict_env_def)
  have u2: "(restrict_env (L - D) \<eta>2)(x := None) = restrict_env (L - insert x D) \<eta>2"
    by (intro ext) (auto simp: restrict_env_def)
  from A2_forgetting[OF wf1 wf2 eq0, of x] u1 u2
  show ?case by simp
qed

lemma region_equiv_forget:
  assumes "L' \<subseteq> L" "region_equiv L S1 S2"
  shows "region_equiv L' S1 S2"
proof -
  obtain \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 where s1: "S1 = (\<eta>1, \<Sigma>1)" and s2: "S2 = (\<eta>2, \<Sigma>2)"
    by (cases S1; cases S2) auto
  from assms(2) s1 s2 have wf1: "wf_state (restrict_env L \<eta>1) \<Sigma>1"
    and wf2: "wf_state (restrict_env L \<eta>2) \<Sigma>2"
    and eq: "(restrict_env L \<eta>1, \<Sigma>1) \<approx> (restrict_env L \<eta>2, \<Sigma>2)"
    unfolding region_equiv_def by simp_all
  from wf1 have fin1: "finite (dom (restrict_env L \<eta>1))" unfolding wf_state_def by simp
  let ?D = "dom (restrict_env L \<eta>1) - L'"
  have finD: "finite ?D" using fin1 by simp
  from eq have "sh (restrict_env L \<eta>1) = sh (restrict_env L \<eta>2)"
    by (simp add: obs_equiv_def obs_def)
  from sh_eq_dom[OF this] have eq_dom: "dom (restrict_env L \<eta>1) = dom (restrict_env L \<eta>2)" .
  have r1: "restrict_env (L - ?D) \<eta>1 = restrict_env L' \<eta>1"
    using assms(1) by (intro ext) (auto simp: restrict_env_def dom_def)
  have r2: "restrict_env (L - ?D) \<eta>2 = restrict_env L' \<eta>2"
    using assms(1) eq_dom by (intro ext) (auto simp: restrict_env_def dom_def)
  from restrict_env_forget_fin[OF finD wf1 wf2 eq] r1 r2 s1 s2
  show ?thesis unfolding region_equiv_def by simp
qed

fun stmt_read_vars :: "stmt \<Rightarrow> vname set" where
  "stmt_read_vars (SAssign _ e) = expr_names e"
| "stmt_read_vars (SUpdate x _ e) = {x} \<union> expr_names e"
| "stmt_read_vars (SExpr e) = expr_names e"

fun prog_vars :: "prog \<Rightarrow> vname set" where
  "prog_vars (PReturn e) = expr_names e"
| "prog_vars (PSeq s p) = stmt_read_vars s \<union> prog_vars p"

lemma restrict_env_upd_insert[simp]:
  "(restrict_env (insert x L) \<eta>)(x \<mapsto> v) = (restrict_env L \<eta>)(x \<mapsto> v)"
  by (intro ext) (auto simp: restrict_env_def)

lemma denote_e_restrict_env:
  "expr_names e \<subseteq> L \<Longrightarrow> denote_e (restrict_env L \<eta>) \<Sigma> e = denote_e \<eta> \<Sigma> e"
proof (induction e arbitrary: \<Sigma>)
  case (EVar x)
  then show ?case by (simp add: restrict_env_def)
next
  case (EOp bop e1 e2)
  from EOp.prems have r1: "expr_names e1 \<subseteq> L" and r2: "expr_names e2 \<subseteq> L" by auto
  from EOp.IH(1)[OF r1] EOp.IH(2)[OF r2] show ?case
    by (cases "denote_e \<eta> \<Sigma> e1") (auto split: option.splits prod.splits)
next
  case (EVec es)
  have "(\<Union>e \<in> set es. expr_names e) \<subseteq> L \<Longrightarrow>
        (\<forall>e \<in> set es. \<forall>\<Sigma>. expr_names e \<subseteq> L \<longrightarrow> denote_e (restrict_env L \<eta>) \<Sigma> e = denote_e \<eta> \<Sigma> e) \<Longrightarrow>
        denote_e_list (restrict_env L \<eta>) \<Sigma> es = denote_e_list \<eta> \<Sigma> es" for \<Sigma>
  proof (induction es arbitrary: \<Sigma>)
    case Nil
    then show ?case by simp
  next
    case (Cons e es')
    from Cons.prems have re: "expr_names e \<subseteq> L" and res: "(\<Union>e \<in> set es'. expr_names e) \<subseteq> L" by auto
    from Cons.prems(2) re have d1: "denote_e (restrict_env L \<eta>) \<Sigma> e = denote_e \<eta> \<Sigma> e" by simp
    show ?case
    proof (cases "denote_e \<eta> \<Sigma> e")
      case None
      with d1 show ?thesis by simp
    next
      case (Some p1)
      then obtain v \<Sigma>1 where dp: "denote_e \<eta> \<Sigma> e = Some (v, \<Sigma>1)" by (cases p1) auto
      from Cons.IH[OF res] Cons.prems(2) d1 dp show ?thesis
        by (cases v; cases "denote_e_list \<eta> \<Sigma>1 es'") simp_all
    qed
  qed
  with EVec show ?case by (auto split: option.splits prod.splits)
next
  case (EDistIndep e)
  then show ?case by (auto split: option.splits prod.splits val.splits scalar_val.splits)
qed simp_all

lemma denote_s_restrict_env:
  assumes "stmt_read_vars s \<subseteq> L"
  shows "denote_s (restrict_env L \<eta>) \<Sigma> s =
         map_option (\<lambda>(\<eta>', \<Sigma>'). (restrict_env (L \<union> (case s of SAssign x _ \<Rightarrow> {x} | SUpdate x _ _ \<Rightarrow> {x} | SExpr _ \<Rightarrow> {})) \<eta>', \<Sigma>'))
                    (denote_s \<eta> \<Sigma> s)"
  using assms
proof (cases s)
  case (SAssign x e)
  with assms have re: "expr_names e \<subseteq> L" by simp
  have upd_eq: "(restrict_env L \<eta>)(x \<mapsto> v) = restrict_env (L \<union> {x}) (\<eta>(x \<mapsto> v))" for v
    by (intro ext) (auto simp: restrict_env_def)
  from SAssign denote_e_restrict_env[OF re, of \<eta> \<Sigma>] upd_eq show ?thesis
    by (cases "denote_e \<eta> \<Sigma> e") auto
next
  case (SUpdate x bop e)
  with assms have xL: "x \<in> L" and re: "expr_names e \<subseteq> L" by auto
  from SUpdate insert_absorb[OF xL] denote_e_restrict_env[OF re, of \<eta> \<Sigma>] show ?thesis
  proof (cases "\<eta> x"; cases "denote_e \<eta> \<Sigma> e")
    fix a p1 assume hx: "\<eta> x = Some a" and de: "denote_e \<eta> \<Sigma> e = Some p1"
    then obtain v1 \<Sigma>1 where dp: "denote_e \<eta> \<Sigma> e = Some (v1, \<Sigma>1)" by (cases p1) auto
    show ?thesis
      by (cases "op_val a bop v1")
         (use SUpdate xL hx dp denote_e_restrict_env[OF re, of \<eta> \<Sigma>] in \<open>auto simp: restrict_env_def\<close>)+
  qed (auto simp: restrict_env_def)
next
  case (SExpr e)
  with assms have re: "expr_names e \<subseteq> L" by simp
  from SExpr denote_e_restrict_env[OF re, of \<eta> \<Sigma>] show ?thesis
    by (cases "denote_e \<eta> \<Sigma> e") auto
qed

lemma denote_p_restrict_env:
  assumes "prog_vars p \<subseteq> L"
  shows "denote_p (restrict_env L \<eta>) \<Sigma> p = denote_p \<eta> \<Sigma> p"
  using assms
proof (induction p arbitrary: L \<eta> \<Sigma>)
  case (PReturn e)
  then show ?case by (auto simp: denote_e_restrict_env split: option.splits val.splits)
next
  case (PSeq s p)
  let ?L1 = "L \<union> (case s of SAssign x _ \<Rightarrow> {x} | SUpdate x _ _ \<Rightarrow> {x} | SExpr _ \<Rightarrow> {})"
  from PSeq.prems have rs: "stmt_read_vars s \<subseteq> L" and rp: "prog_vars p \<subseteq> ?L1" by auto
  from denote_s_restrict_env[OF rs, of \<eta> \<Sigma>] PSeq.IH[OF rp]
  show ?case by (cases "denote_s \<eta> \<Sigma> s") auto
qed

lemma region_equiv_prog:
  assumes "region_equiv L (\<eta>1, \<Sigma>1) (\<eta>2, \<Sigma>2)" "prog_vars p \<subseteq> L"
  shows "denote_p \<eta>1 \<Sigma>1 p = denote_p \<eta>2 \<Sigma>2 p"
proof -
  from assms(1) have wf1: "wf_state (restrict_env L \<eta>1) \<Sigma>1"
    and wf2: "wf_state (restrict_env L \<eta>2) \<Sigma>2"
    and eq: "(restrict_env L \<eta>1, \<Sigma>1) \<approx> (restrict_env L \<eta>2, \<Sigma>2)"
    unfolding region_equiv_def by simp_all
  from A4_prog_abstraction[OF wf1 wf2 eq, of p]
       denote_p_restrict_env[OF assms(2), of \<eta>1 \<Sigma>1]
       denote_p_restrict_env[OF assms(2), of \<eta>2 \<Sigma>2]
  show ?thesis by simp
qed

section \<open>Symbolic RV DAG, Constant Folding, Normalisation, and Law-Table Realisation\<close>

lemma strict_op_Add_zero_right:
  "strict_op Add x (Some 0) = x"
  by (cases x) simp_all

lemma strict_op_Add_zero_left:
  "strict_op Add (Some 0) x = x"
  by (cases x) simp_all

lemma strict_op_Sub_zero_right:
  "strict_op Sub x (Some 0) = x"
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

lemma strict_op_Add_Sub_const:
  "strict_op Sub (strict_op Add x (Some c1)) (Some c2) = strict_op Add x (Some (c1 - c2))"
  by (cases x) simp_all

lemma strict_op_Sub_Add_const:
  "strict_op Add (strict_op Sub x (Some c1)) (Some c2) = strict_op Add x (Some (c2 - c1))"
  by (cases x) simp_all

lemma strict_op_Sub_Sub_const:
  "strict_op Sub (strict_op Sub x (Some c1)) (Some c2) = strict_op Sub x (Some (c1 + c2))"
  by (cases x) simp_all

lemma strict_op_const_Add_Add:
  "strict_op Add (Some c2) (strict_op Add x (Some c1)) = strict_op Add x (Some (c2 + c1))"
  by (cases x) simp_all

lemma strict_op_const_Add_Sub:
  "strict_op Add (Some c2) (strict_op Sub x (Some c1)) = strict_op Add x (Some (c2 - c1))"
  by (cases x) simp_all

lemma strict_op_const_Add_const_left:
  "strict_op Add (strict_op Add (Some c1) x) (Some c2) = strict_op Add x (Some (c1 + c2))"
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

fun sym_op :: "binop \<Rightarrow> sym_scalar \<Rightarrow> sym_scalar \<Rightarrow> sym_scalar" where
  "sym_op Add a (SymRat b) = sym_add_rat a b"
| "sym_op Add (SymRat a) b = sym_add_rat b a"
| "sym_op Sub a (SymRat b) = sym_add_rat a (- b)"
| "sym_op Mul (SymRat a) (SymRat b) = SymRat (a * b)"
| "sym_op Div (SymRat a) (SymRat b) = (if b = 0 then SymOp Div (SymRat a) (SymRat b) else SymRat (a / b))"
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

fun eval_sym_err :: "(nat \<Rightarrow> nat) \<Rightarrow> sym_scalar \<Rightarrow> outcome \<Rightarrow> real_err" where
  "eval_sym_err _ (SymRat r) _ = Some (of_rat r)"
| "eval_sym_err alloc (SymLeaf i) \<omega> = \<omega> (alloc i)"
| "eval_sym_err alloc (SymOp bop a b) \<omega> = strict_op bop (eval_sym_err alloc a \<omega>) (eval_sym_err alloc b \<omega>)"
| "eval_sym_err alloc (SymDot xs ys) \<omega> =
    strict_sum (map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err alloc a \<omega>) xs) (map (\<lambda>b. eval_sym_err alloc b \<omega>) ys))"

lemma eval_sym_err_rename:
  "eval_sym_err id (sym_rename \<pi> s) \<omega> = eval_sym_err id s (\<lambda>t. \<omega> (\<pi> t))"
  by (induction s) (auto simp: comp_def cong: map_cong)

lemma eval_sym_err_const:
  "\<not> sym_has_leaf s \<Longrightarrow> eval_sym_err alloc s \<omega> = eval_sym_err alloc s \<omega>'"
  by (induction s) (auto intro!: arg_cong[where f=strict_sum] arg_cong2[where f="map2 (strict_op Mul)"])

definition sem_sym_scalar :: "(nat \<Rightarrow> nat) \<Rightarrow> sym_scalar \<Rightarrow> scalar_val" where
  "sem_sym_scalar alloc s =
     (if sym_has_leaf s then SRV (eval_sym_err alloc s)
      else SReal (eval_sym_err alloc s (\<lambda>_. None)))"

fun sem_sym_val :: "(nat \<Rightarrow> nat) \<Rightarrow> sym_val \<Rightarrow> val" where
  "sem_sym_val alloc (SymScalar s) = VScalar (sem_sym_scalar alloc s)"
| "sem_sym_val alloc (SymVec ss) = VVec (map (sem_sym_scalar alloc) ss)"

lemma at_val_sem_sym_scalar[simp]:
  "at_val (sem_sym_scalar alloc s) \<omega> = eval_sym_err alloc s \<omega>"
  by (simp add: sem_sym_scalar_def eval_sym_err_const)

lemma is_sreal_sem_sym_scalar[simp]:
  "is_sreal (sem_sym_scalar alloc s) \<longleftrightarrow> \<not> sym_has_leaf s"
  by (simp add: sem_sym_scalar_def)

lemma sem_sym_scalar_rename:
  "sem_sym_scalar id (sym_rename \<pi> s) = replay_scalar \<pi> (sem_sym_scalar id s)"
  by (auto simp: sem_sym_scalar_def eval_sym_err_rename replay_rv_def fun_eq_iff)

lemma sym_has_leaf_add_rat[simp]:
  "sym_has_leaf (sym_add_rat x b) = sym_has_leaf x"
  by (induction x b rule: sym_add_rat.induct) auto

lemma sym_leaves_add_rat[simp]:
  "sym_leaves (sym_add_rat x b) = sym_leaves x"
  by (induction x b rule: sym_add_rat.induct) auto

lemma sym_has_leaf_op[simp]:
  "sym_has_leaf (sym_op bop a b) \<longleftrightarrow> (sym_has_leaf a \<or> sym_has_leaf b)"
  by (induction bop a b rule: sym_op.induct) auto

lemma sym_leaves_op:
  "sym_leaves (sym_op bop a b) \<subseteq> sym_leaves a \<union> sym_leaves b"
  by (induction bop a b rule: sym_op.induct) auto

lemma eval_sym_err_add_rat[simp]:
  "eval_sym_err alloc (sym_add_rat x b) \<omega> =
   strict_op Add (eval_sym_err alloc x \<omega>) (Some (of_rat b))"
  by (induction x b rule: sym_add_rat.induct)
     (simp_all add: of_rat_add of_rat_diff strict_op_Add_Add_const strict_op_Sub_Add_const
                    strict_op_const_Add_const_left strict_op_Add_zero_right)

lemma eval_sym_err_op[simp]:
  "eval_sym_err alloc (sym_op bop a b) \<omega> =
   strict_op bop (eval_sym_err alloc a \<omega>) (eval_sym_err alloc b \<omega>)"
  by (induction bop a b rule: sym_op.induct)
     (simp_all add: strict_op_Add_comm strict_op_Add_zero_left of_rat_minus
                    strict_op_Sub_eq_Add_uminus of_rat_mult of_rat_divide)

lemma sem_sym_scalar_op:
  "sem_sym_scalar alloc (sym_op bop a b) =
   op_scalar (sem_sym_scalar alloc a) bop (sem_sym_scalar alloc b)"
proof (cases "sym_has_leaf a")
  case True_a: True
  show ?thesis
  proof (cases "sym_has_leaf b")
    case True_b: True
    with True_a show ?thesis
      by (simp add: sem_sym_scalar_def fun_eq_iff)
  next
    case False_b: False
    have eq: "(\<lambda>\<omega>. strict_op bop (eval_sym_err alloc a \<omega>) (eval_sym_err alloc b (\<lambda>_. None))) =
              (\<lambda>\<omega>. strict_op bop (eval_sym_err alloc a \<omega>) (eval_sym_err alloc b \<omega>))"
      by (intro ext; rule arg_cong2[where f="strict_op bop"]; rule refl eval_sym_err_const[OF False_b])
    with True_a False_b show ?thesis
      by (simp add: sem_sym_scalar_def fun_eq_iff)
  qed
next
  case False_a: False
  show ?thesis
  proof (cases "sym_has_leaf b")
    case True_b: True
    have eq: "(\<lambda>\<omega>. strict_op bop (eval_sym_err alloc a (\<lambda>_. None)) (eval_sym_err alloc b \<omega>)) =
              (\<lambda>\<omega>. strict_op bop (eval_sym_err alloc a \<omega>) (eval_sym_err alloc b \<omega>))"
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
  shows "op_val (VVec (map (sem_sym_scalar alloc) xs)) Mul (VVec (map (sem_sym_scalar alloc) ys)) =
         Some (VScalar (sem_sym_scalar alloc (SymDot xs ys)))"
proof -
  have m1: "(\<forall>v \<in> set (map (sem_sym_scalar alloc) xs). is_sreal v) \<and>
            (\<forall>w \<in> set (map (sem_sym_scalar alloc) ys). is_sreal w) \<longleftrightarrow>
            \<not> sym_has_leaf (SymDot xs ys)"
    by auto
  have m2: "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>))
                 (map (sem_sym_scalar alloc) xs) (map (sem_sym_scalar alloc) ys) =
            map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err alloc a \<omega>) xs) (map (\<lambda>b. eval_sym_err alloc b \<omega>) ys)" for \<omega>
    using assms(2) by (intro nth_equalityI) simp_all
  show ?thesis using assms m1 m2
    by (auto simp: sem_sym_scalar_def fun_eq_iff)
qed

lemma wf_eval_sym_err:
  "is_rv (eval_sym_err alloc s) \<and> reads_only_rv (alloc ` sym_leaves s) (eval_sym_err alloc s)"
proof (induction s)
  case (SymRat r)
  have m: "(\<lambda>_. Some (of_rat r)) \<in> measurable (PiM {} (\<lambda>_. real_err_M)) real_err_M"
    by (rule measurable_const) simp
  have rv: "is_rv (\<lambda>_. Some (of_rat r))"
    unfolding is_rv_def by (intro exI[of _ "{}"] exI[of _ "\<lambda>_. Some (of_rat r)"]) (simp add: m)
  show ?case using rv by (simp add: reads_only_rv_def)
next
  case (SymLeaf i)
  from F4_proj_rv[of "alloc i"] show ?case
    by (simp add: proj_inst_def[abs_def])
next
  case (SymOp bop a b)
  show ?case
  proof (cases "sym_has_leaf a \<or> sym_has_leaf b")
    case False
    then have nla: "\<not> sym_has_leaf a" and nlb: "\<not> sym_has_leaf b" by simp_all
    let ?c = "strict_op bop (eval_sym_err alloc a (\<lambda>_. None)) (eval_sym_err alloc b (\<lambda>_. None))"
    have eq_c: "eval_sym_err alloc (SymOp bop a b) = (\<lambda>_. ?c)"
      by (intro ext; simp; rule arg_cong2[where f="strict_op bop"]; rule eval_sym_err_const; simp add: nla nlb)
    have m: "(\<lambda>_. ?c) \<in> measurable (PiM {} (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_const) simp
    have rv: "is_rv (eval_sym_err alloc (SymOp bop a b))"
      unfolding is_rv_def eq_c by (intro exI[of _ "{}"] exI[of _ "\<lambda>_. ?c"]) (simp add: m)
    have ro: "reads_only_rv (alloc ` sym_leaves (SymOp bop a b)) (eval_sym_err alloc (SymOp bop a b))"
      unfolding eq_c by (simp add: reads_only_rv_def)
    from rv ro show ?thesis by blast
  next
    case True
    let ?Ta = "alloc ` sym_leaves a" and ?Tb = "alloc ` sym_leaves b"
    have wfa: "wf_scalar (sem_sym_scalar alloc a)" and wfb: "wf_scalar (sem_sym_scalar alloc b)"
      and roa: "reads_only_scalar ?Ta (sem_sym_scalar alloc a)"
      and rob: "reads_only_scalar ?Tb (sem_sym_scalar alloc b)"
      using SymOp.IH by (simp_all add: sem_sym_scalar_def)
    from F3_op_RV[OF _ _ wfa wfb roa rob, of bop] True
    have "wf_scalar (op_scalar (sem_sym_scalar alloc a) bop (sem_sym_scalar alloc b)) \<and>
          reads_only_scalar (?Ta \<union> ?Tb) (op_scalar (sem_sym_scalar alloc a) bop (sem_sym_scalar alloc b))"
      by simp
    moreover have "op_scalar (sem_sym_scalar alloc a) bop (sem_sym_scalar alloc b) =
                   SRV (eval_sym_err alloc (SymOp bop a b))"
    proof (cases "sym_has_leaf a")
      case True_a: True
      show ?thesis
      proof (cases "sym_has_leaf b")
        case True
        with True_a show ?thesis by (simp add: sem_sym_scalar_def fun_eq_iff)
      next
        case False
        have eq: "(\<lambda>\<omega>. strict_op bop (eval_sym_err alloc a \<omega>) (eval_sym_err alloc b (\<lambda>_. None))) =
                  eval_sym_err alloc (SymOp bop a b)"
          by (intro ext; simp; rule arg_cong2[where f="strict_op bop"]; rule refl eval_sym_err_const[OF False])
        from True_a False eq show ?thesis
          by (simp add: sem_sym_scalar_def)
      qed
    next
      case False_a: False
      from True False_a have True_b: "sym_has_leaf b" by simp
      have eq: "(\<lambda>\<omega>. strict_op bop (eval_sym_err alloc a (\<lambda>_. None)) (eval_sym_err alloc b \<omega>)) =
                eval_sym_err alloc (SymOp bop a b)"
        by (intro ext; simp; rule arg_cong2[where f="strict_op bop"]; rule eval_sym_err_const[OF False_a] refl)
      from False_a True_b eq show ?thesis
        by (simp add: sem_sym_scalar_def)
    qed
    ultimately have "wf_scalar (SRV (eval_sym_err alloc (SymOp bop a b))) \<and>
                     reads_only_scalar (?Ta \<union> ?Tb) (SRV (eval_sym_err alloc (SymOp bop a b)))"
      by simp
    moreover have "eval_sym_err alloc (SymOp bop a b) =
                   (\<lambda>c. strict_op bop (eval_sym_err alloc a c) (eval_sym_err alloc b c))"
      by (intro ext) simp
    ultimately show ?thesis by (simp add: image_Un)
  qed
next
  case (SymDot xs ys)
  show ?case
  proof (cases "xs = [] \<or> ys = []")
    case True
    then have eq: "eval_sym_err alloc (SymDot xs ys) = (\<lambda>_. strict_sum [])"
      by (auto simp: fun_eq_iff)
    have m: "(\<lambda>_. strict_sum []) \<in> measurable (PiM {} (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_const) simp
    have rv: "is_rv (eval_sym_err alloc (SymDot xs ys))"
      unfolding is_rv_def by (intro exI[of _ "{}"] exI[of _ "\<lambda>_. strict_sum []"]) (simp add: m eq)
    show ?thesis using rv eq by (simp add: reads_only_rv_def)
  next
    case False
    let ?n = "min (length xs) (length ys)"
    let ?xs' = "take ?n xs" and ?ys' = "take ?n ys"
    have ne: "?xs' \<noteq> []" and len_eq: "length ?xs' = length ?ys'" using False by simp_all
    let ?T = "alloc ` sym_leaves (SymDot xs ys)"
    have finT: "finite ?T" by simp
    have ok1: "\<forall>v \<in> set (map (sem_sym_scalar alloc) ?xs'). wf_scalar v \<and> reads_only_scalar ?T v"
    proof
      fix v assume "v \<in> set (map (sem_sym_scalar alloc) ?xs')"
      then obtain x where x: "x \<in> set ?xs'" "v = sem_sym_scalar alloc x" by auto
      from x(1) have xin: "x \<in> set xs" by (meson in_set_takeD)
      from SymDot.IH(1)[OF xin] have rv: "is_rv (eval_sym_err alloc x)"
        and ro: "reads_only_rv (alloc ` sym_leaves x) (eval_sym_err alloc x)" by blast+
      have sub: "alloc ` sym_leaves x \<subseteq> ?T" using xin by auto
      from F1_enlarge_rv[OF ro sub] rv x(2) show "wf_scalar v \<and> reads_only_scalar ?T v"
        by (simp add: sem_sym_scalar_def)
    qed
    have ok2: "\<forall>w \<in> set (map (sem_sym_scalar alloc) ?ys'). wf_scalar w \<and> reads_only_scalar ?T w"
    proof
      fix w assume "w \<in> set (map (sem_sym_scalar alloc) ?ys')"
      then obtain y where y: "y \<in> set ?ys'" "w = sem_sym_scalar alloc y" by auto
      from y(1) have yin: "y \<in> set ys" by (meson in_set_takeD)
      from SymDot.IH(2)[OF yin] have rv: "is_rv (eval_sym_err alloc y)"
        and ro: "reads_only_rv (alloc ` sym_leaves y) (eval_sym_err alloc y)" by blast+
      have sub: "alloc ` sym_leaves y \<subseteq> ?T" using yin by auto
      from F1_enlarge_rv[OF ro sub] rv y(2) show "wf_scalar w \<and> reads_only_scalar ?T w"
        by (simp add: sem_sym_scalar_def)
    qed
    have m2: "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>))
                   (map (sem_sym_scalar alloc) ?xs') (map (sem_sym_scalar alloc) ?ys') =
              map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err alloc a \<omega>) xs) (map (\<lambda>b. eval_sym_err alloc b \<omega>) ys)" for \<omega>
      by (intro nth_equalityI) simp_all
    show ?thesis
    proof (cases "(\<forall>v \<in> set (map (sem_sym_scalar alloc) ?xs'). is_sreal v) \<and>
                  (\<forall>w \<in> set (map (sem_sym_scalar alloc) ?ys'). is_sreal w)")
      case True
      then have nl_xs: "\<forall>x \<in> set ?xs'. \<not> sym_has_leaf x" and nl_ys: "\<forall>y \<in> set ?ys'. \<not> sym_has_leaf y"
        by auto
      let ?c = "strict_sum (map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err alloc a (\<lambda>_. None)) ?xs')
                                                 (map (\<lambda>b. eval_sym_err alloc b (\<lambda>_. None)) ?ys'))"
      have eq_c: "eval_sym_err alloc (SymDot xs ys) = (\<lambda>_. ?c)"
      proof (intro ext)
        fix \<omega>
        have mxs: "map (\<lambda>a. eval_sym_err alloc a \<omega>) ?xs' = map (\<lambda>a. eval_sym_err alloc a (\<lambda>_. None)) ?xs'"
          using nl_xs by (auto intro: eval_sym_err_const)
        have mys: "map (\<lambda>b. eval_sym_err alloc b \<omega>) ?ys' = map (\<lambda>b. eval_sym_err alloc b (\<lambda>_. None)) ?ys'"
          using nl_ys by (auto intro: eval_sym_err_const)
        have m23: "map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err alloc a \<omega>) xs) (map (\<lambda>b. eval_sym_err alloc b \<omega>) ys) =
                   map2 (strict_op Mul) (map (\<lambda>a. eval_sym_err alloc a \<omega>) ?xs') (map (\<lambda>b. eval_sym_err alloc b \<omega>) ?ys')"
          by (intro nth_equalityI) simp_all
        show "eval_sym_err alloc (SymDot xs ys) \<omega> = ?c"
          by (simp add: mxs mys m23)
      qed
      have m: "(\<lambda>_. ?c) \<in> measurable (PiM {} (\<lambda>_. real_err_M)) real_err_M"
        by (rule measurable_const) simp
      have rv: "is_rv (eval_sym_err alloc (SymDot xs ys))"
        unfolding is_rv_def eq_c by (intro exI[of _ "{}"] exI[of _ "\<lambda>_. ?c"]) (simp add: m)
      have ro: "reads_only_rv ?T (eval_sym_err alloc (SymDot xs ys))"
        unfolding eq_c by (simp add: reads_only_rv_def)
      from rv ro show ?thesis by blast
    next
      case False
      have eq_rv: "(\<lambda>\<omega>. strict_sum (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>))
                         (map (sem_sym_scalar alloc) ?xs') (map (sem_sym_scalar alloc) ?ys'))) =
                   eval_sym_err alloc (SymDot xs ys)"
        by (intro ext) (simp add: m2)
      have op_eq: "op_val (VVec (map (sem_sym_scalar alloc) ?xs')) Mul (VVec (map (sem_sym_scalar alloc) ?ys')) =
                   Some (VScalar (SRV (eval_sym_err alloc (SymDot xs ys))))"
        using ne len_eq False eq_rv by simp
      from F3_op_Dot[OF finT finT _ _ ok1 ok2 op_eq] ne len_eq
      have rv: "is_rv (eval_sym_err alloc (SymDot xs ys))"
        and ro: "reads_only_rv ?T (eval_sym_err alloc (SymDot xs ys))" by simp_all
      from rv ro show ?thesis by blast
    qed
  qed
qed

lemma wf_sem_sym_scalar:
  assumes "sym_leaves s \<subseteq> T"
  shows "wf_scalar (sem_sym_scalar alloc s) \<and> reads_only_scalar (alloc ` T) (sem_sym_scalar alloc s)"
proof -
  from wf_eval_sym_err[of alloc s]
  have rv: "is_rv (eval_sym_err alloc s)" and ro: "reads_only_rv (alloc ` sym_leaves s) (eval_sym_err alloc s)"
    by blast+
  from F1_enlarge_rv[OF ro image_mono[OF assms]] rv
  show ?thesis by (simp add: sem_sym_scalar_def)
qed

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

section \<open>Symbolic Re-preparation and History Replay\<close>

fun sym_reprep_scalar :: "sym_scalar \<Rightarrow> string list \<Rightarrow> sym_scalar \<times> string list" where
  "sym_reprep_scalar s laws =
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

lemma sym_reprep_scalar_witness:
  assumes "sym_leaves s \<subseteq> {..<length laws}"
    and "sym_reprep_scalar s laws = (s', laws')"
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

lemma sym_reprep_scalar_sound:
  assumes wfl: "wf_law_env L"
    and wfe: "wf_state \<eta> (table_of_laws L laws)"
    and sub: "sym_leaves s \<subseteq> {..<length laws}"
    and sym_rep: "sym_reprep_scalar s laws = (s', laws')"
    and rep: "fresh_scalar_inst (table_of_laws L laws) (sem_sym_scalar id s) = (a', \<Sigma>'')"
  shows "(\<eta>(x \<mapsto> VScalar (sem_sym_scalar id s')), table_of_laws L laws') \<approx> (\<eta>(x \<mapsto> VScalar a'), \<Sigma>'') \<and>
         wf_state (\<eta>(x \<mapsto> VScalar (sem_sym_scalar id s'))) (table_of_laws L laws') \<and>
         wf_state (\<eta>(x \<mapsto> VScalar a')) \<Sigma>'' \<and>
         table_of_laws L laws \<sqsubseteq> \<Sigma>''"
proof (cases "sym_has_leaf s")
  case False
  with sym_rep have s': "s' = s" and l': "laws' = laws" by simp_all
  from False have isr: "sem_sym_scalar id s = SReal (eval_sym_err id s (\<lambda>_. None))"
    by (simp add: sem_sym_scalar_def)
  with rep have a': "a' = SReal (eval_sym_err id s (\<lambda>_. None))" and sig: "\<Sigma>'' = table_of_laws L laws"
    by simp_all
  have wf_s: "wf_scalar (SReal (eval_sym_err id s (\<lambda>_. None)))"
    and ro_s: "reads_only_scalar (dom (table_of_laws L laws)) (SReal (eval_sym_err id s (\<lambda>_. None)))"
    by simp_all
  from wf_state_upd[OF wfe, of "VScalar (SReal (eval_sym_err id s (\<lambda>_. None)))" x] wf_s ro_s
  have wfu: "wf_state (\<eta>(x \<mapsto> VScalar (SReal (eval_sym_err id s (\<lambda>_. None))))) (table_of_laws L laws)"
    by simp
  with s' l' isr a' sig show ?thesis by (simp add: obs_equiv_def)
next
  case True
  from sym_reprep_scalar_witness[OF sub sym_rep] obtain ext \<pi> where
    ext_l: "laws' = laws @ ext" and s': "s' = sym_rename \<pi> s"
    and inj: "inj_on \<pi> (sym_leaves s)"
    and rng: "\<pi> ` sym_leaves s \<subseteq> {length laws ..< length laws'}"
    and same_l: "\<forall>t \<in> sym_leaves s. laws' ! (\<pi> t) = laws ! t" by blast
  have wf': "wf_table (table_of_laws L laws')" using wfl by simp
  have ext': "table_of_laws L laws \<sqsubseteq> table_of_laws L laws'" using ext_l by simp
  from wf_eval_sym_err[of id s]
  have rvx: "is_rv (eval_sym_err id s)"
    and rox: "reads_only_rv (sym_leaves s) (eval_sym_err id s)" by simp_all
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
  from True have sem_srv: "sem_sym_scalar id s = SRV (eval_sym_err id s)"
    by (simp add: sem_sym_scalar_def)
  from rep sem_srv have a'_eq: "a' = SRV (proj_inst (fresh_inst (table_of_laws L laws)))"
    and sig_eq: "\<Sigma>'' = (table_of_laws L laws)(fresh_inst (table_of_laws L laws) \<mapsto> out_law (table_of_laws L laws) (SRV (eval_sym_err id s)))"
    by (auto simp: Let_def)
  from True have hl': "sym_has_leaf s'" using s' by simp
  from hl' s' sem_sym_scalar_rename[of \<pi> s] sem_srv
  have sem_s': "sem_sym_scalar id s' = SRV (replay_rv \<pi> (eval_sym_err id s))"
    by simp
  from history_replay_scalar[OF wfe wf' ext' rvx finite_sym_leaves sub_dom rox inj disj same_tbl, of x]
       sem_s' a'_eq sig_eq
  show ?thesis by (simp add: Let_def)
qed

section \<open>Symbolic AST Evaluator and Soundness via Region Equivalence\<close>

type_synonym sym_vmap = "vname \<Rightarrow> (ty \<times> sym_val) option"

fun sym_scalar_has_type :: "nat \<Rightarrow> sym_scalar \<Rightarrow> scalar_ty \<Rightarrow> bool" where
  "sym_scalar_has_type _ s TReal \<longleftrightarrow> \<not> sym_has_leaf s"
| "sym_scalar_has_type n s TDist \<longleftrightarrow> sym_has_leaf s \<and> sym_leaves s \<subseteq> {..<n}"

fun sym_val_has_type :: "nat \<Rightarrow> sym_val \<Rightarrow> ty \<Rightarrow> bool" where
  "sym_val_has_type n (SymScalar s) (TScalar \<alpha>) \<longleftrightarrow> sym_scalar_has_type n s \<alpha>"
| "sym_val_has_type n (SymVec ss) (TVec \<alpha>s) \<longleftrightarrow>
     ss \<noteq> [] \<and> list_all2 (sym_scalar_has_type n) ss \<alpha>s"
| "sym_val_has_type _ _ _ \<longleftrightarrow> False"

fun sym_val_leaves :: "sym_val \<Rightarrow> nat set" where
  "sym_val_leaves (SymScalar s) = sym_leaves s"
| "sym_val_leaves (SymVec ss) = (\<Union>s \<in> set ss. sym_leaves s)"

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
  shows "val_has_type (table_of_laws L laws) (sem_sym_val id sv) \<tau>"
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
    from wf_eval_sym_err[of id s]
    have rv: "is_rv (eval_sym_err id s)" and ro: "reads_only_rv (sym_leaves s) (eval_sym_err id s)"
      by simp_all
    from F1_enlarge_rv[OF ro sub] have "reads_only_rv {..<length laws} (eval_sym_err id s)" .
    with rv hl SymScalar TScalar TDist show ?thesis by (simp add: sem_sym_scalar_def)
  qed
next
  case (SymVec ss)
  case (TVec \<alpha>s)
  with assms SymVec
  have ne: "ss \<noteq> []" and l2: "list_all2 (sym_scalar_has_type (length laws)) ss \<alpha>s"
    by simp_all
  have "\<forall>i < length ss. scalar_has_type (table_of_laws L laws) (sem_sym_scalar id (ss ! i)) (\<alpha>s ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length ss"
    with l2 have t: "sym_scalar_has_type (length laws) (ss ! i) (\<alpha>s ! i)"
      by (auto simp: list_all2_conv_all_nth)
    from wf_eval_sym_err[of id "ss ! i"]
    have rv: "is_rv (eval_sym_err id (ss ! i))"
      and ro: "reads_only_rv (sym_leaves (ss ! i)) (eval_sym_err id (ss ! i))" by simp_all
    show "scalar_has_type (table_of_laws L laws) (sem_sym_scalar id (ss ! i)) (\<alpha>s ! i)"
    proof (cases "\<alpha>s ! i")
      case TReal
      with t show ?thesis by (simp add: sem_sym_scalar_def)
    next
      case TDist
      with t have hl: "sym_has_leaf (ss ! i)" and sub: "sym_leaves (ss ! i) \<subseteq> {..<length laws}" by simp_all
      from F1_enlarge_rv[OF ro] sub have "reads_only_rv {..<length laws} (eval_sym_err id (ss ! i))" by simp
      with rv hl TDist show ?thesis by (simp add: sem_sym_scalar_def)
    qed
  qed
  with SymVec TVec ne l2 show ?thesis
    by (auto simp: list_all2_conv_all_nth)
qed simp_all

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

fun sym_eval_ast_expr :: "sym_vmap \<Rightarrow> string list \<Rightarrow> ast_expr \<Rightarrow> (ty \<times> sym_val \<times> string list) option"
  and sym_eval_ast_list :: "sym_vmap \<Rightarrow> string list \<Rightarrow> ast_expr list \<Rightarrow> (scalar_ty list \<times> sym_scalar list \<times> string list) option" where
  "sym_eval_ast_expr _ laws (AEReal r) = Some (TScalar TReal, SymScalar (SymRat r), laws)"
| "sym_eval_ast_expr vm laws (AEVar x) = map_option (\<lambda>(\<tau>, sv). (\<tau>, sv, laws)) (vm x)"
| "sym_eval_ast_expr _ laws (AEDist k) = Some (TScalar TDist, SymScalar (SymLeaf (length laws)), laws @ [k])"
| "sym_eval_ast_expr vm laws (ADistIndep e) =
    (case sym_eval_ast_expr vm laws e of
       Some (TScalar TDist, SymScalar s, laws1) \<Rightarrow>
         let (s', laws') = sym_reprep_scalar s laws1 in
         Some (TScalar TDist, SymScalar s', laws')
     | _ \<Rightarrow> None)"
| "sym_eval_ast_expr vm laws (AEOp bop e1 e2) =
    (case sym_eval_ast_expr vm laws e1 of
       None \<Rightarrow> None
     | Some (\<tau>1, sv1, laws1) \<Rightarrow>
         (case sym_eval_ast_expr vm laws1 e2 of
            None \<Rightarrow> None
          | Some (\<tau>2, sv2, laws2) \<Rightarrow>
              map_option (\<lambda>(\<tau>, sv). (\<tau>, sv, laws2)) (sym_op_val \<tau>1 sv1 bop \<tau>2 sv2)))"
| "sym_eval_ast_expr vm laws (AEVec es) =
    (if es = [] then None
     else map_option (\<lambda>(\<alpha>s, ss, laws'). (TVec \<alpha>s, SymVec ss, laws')) (sym_eval_ast_list vm laws es))"
| "sym_eval_ast_list _ laws [] = Some ([], [], laws)"
| "sym_eval_ast_list vm laws (e # es) =
    (case sym_eval_ast_expr vm laws e of
       Some (TScalar \<alpha>, SymScalar s, laws1) \<Rightarrow>
         (case sym_eval_ast_list vm laws1 es of
            Some (\<alpha>s, ss, laws2) \<Rightarrow> Some (\<alpha> # \<alpha>s, s # ss, laws2)
          | None \<Rightarrow> None)
     | _ \<Rightarrow> None)"

fun sym_eval_ast_stmt :: "sym_vmap \<Rightarrow> string list \<Rightarrow> ast_stmt \<Rightarrow> (sym_vmap \<times> string list) option" where
  "sym_eval_ast_stmt vm laws (ASAssign x e) =
    map_option (\<lambda>(\<tau>, sv, laws1). (vm(x \<mapsto> (\<tau>, sv)), laws1)) (sym_eval_ast_expr vm laws e)"
| "sym_eval_ast_stmt vm laws (ASUpdate x bop e) =
    (case vm x of
       None \<Rightarrow> None
     | Some (\<tau>x, svx) \<Rightarrow>
         (case sym_eval_ast_expr vm laws e of
            None \<Rightarrow> None
          | Some (\<tau>e, sve, laws1) \<Rightarrow>
              if (bop = Mul \<or> bop = Div) \<and> \<not> is_scalar_ty \<tau>e then None
              else map_option (\<lambda>(\<tau>', sv'). (vm(x \<mapsto> (\<tau>', sv')), laws1))
                              (sym_op_val \<tau>x svx bop \<tau>e sve)))"
| "sym_eval_ast_stmt vm laws (ASExpr e) =
    map_option (\<lambda>(_, _, laws1). (vm, laws1)) (sym_eval_ast_expr vm laws e)"

fun sym_eval_ast_stmts :: "sym_vmap \<Rightarrow> string list \<Rightarrow> ast_stmt list \<Rightarrow> (sym_vmap \<times> string list) option" where
  "sym_eval_ast_stmts vm laws [] = Some (vm, laws)"
| "sym_eval_ast_stmts vm laws (s # ss) =
    (case sym_eval_ast_stmt vm laws s of
       None \<Rightarrow> None
     | Some (vm1, laws1) \<Rightarrow> sym_eval_ast_stmts vm1 laws1 ss)"

definition sym_eval_ast :: "ast_prog \<Rightarrow> (sym_scalar \<times> string list) option" where
  "sym_eval_ast p = (case p of AProg ss ret \<Rightarrow>
    (case sym_eval_ast_stmts Map.empty [] ss of
       None \<Rightarrow> None
     | Some (vm, laws) \<Rightarrow>
         (case sym_eval_ast_expr vm laws ret of
            Some (TScalar _, SymScalar s, laws') \<Rightarrow> Some (s, laws')
          | _ \<Rightarrow> None)))"

definition sym_vmap_wf :: "nat \<Rightarrow> sym_vmap \<Rightarrow> bool" where
  "sym_vmap_wf n vm \<longleftrightarrow> finite (dom vm) \<and> (\<forall>x \<tau> sv. vm x = Some (\<tau>, sv) \<longrightarrow> sym_val_has_type n sv \<tau>)"

definition sem_sym_vmap :: "(nat \<Rightarrow> nat) \<Rightarrow> sym_vmap \<Rightarrow> val_env" where
  "sem_sym_vmap alloc vm x = map_option (\<lambda>(_, sv). sem_sym_val alloc sv) (vm x)"

lemma dom_sem_sym_vmap[simp]: "dom (sem_sym_vmap alloc vm) = dom vm"
  by (auto simp: sem_sym_vmap_def dom_def)

lemma wf_state_sem_sym_vmap:
  assumes "wf_law_env L" "sym_vmap_wf (length laws) vm"
  shows "wf_state (sem_sym_vmap id vm) (table_of_laws L laws)"
proof -
  from assms(2) have fin: "finite (dom vm)" and wt: "\<forall>x \<tau> sv. vm x = Some (\<tau>, sv) \<longrightarrow> sym_val_has_type (length laws) sv \<tau>"
    unfolding sym_vmap_wf_def by simp_all
  have "\<forall>x v. sem_sym_vmap id vm x = Some v \<longrightarrow> wf_val v \<and> reads_only_val (dom (table_of_laws L laws)) v"
  proof (intro allI impI)
    fix x v assume "sem_sym_vmap id vm x = Some v"
    then obtain \<tau> sv where "vm x = Some (\<tau>, sv)" and veq: "v = sem_sym_val id sv"
      by (auto simp: sem_sym_vmap_def)
    with wt have "sym_val_has_type (length laws) sv \<tau>" by blast
    from val_has_type_imp_wf[OF sym_val_has_type_val_has_type[OF this]] veq
    show "wf_val v \<and> reads_only_val (dom (table_of_laws L laws)) v" by simp
  qed
  with assms(1) fin show ?thesis unfolding wf_state_def by simp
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

lemma sym_op_val_sound:
  assumes "sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 = Some (\<tau>', sv')"
    and "sym_val_has_type n sv1 \<tau>1" "sym_val_has_type n sv2 \<tau>2"
  shows "sym_val_has_type n sv' \<tau>' \<and>
         op_val (sem_sym_val alloc sv1) bop (sem_sym_val alloc sv2) = Some (sem_sym_val alloc sv')"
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
    from sym_scalar_has_type_op[OF t1 t2] out s1 s2 sem_sym_scalar_op[of alloc bop a b]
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
    with out ne s1 s2 bop sem_sym_scalar_op[of alloc Mul _ c] show ?thesis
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
      with wt out ne s1 s2 sem_sym_scalar_op[of alloc Mul _ c] show ?thesis
        by (auto simp: comp_def)
    next
      assume "bop = Div"
      with wt out ne s1 s2 sem_sym_scalar_op[of alloc Div _ c] show ?thesis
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
      moreover have "map2 (\<lambda>v w. op_scalar v Add w) (map (sem_sym_scalar alloc) vs) (map (sem_sym_scalar alloc) ws) =
                     map (sem_sym_scalar alloc) (map2 (sym_op Add) vs ws)"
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
      moreover have "map2 (\<lambda>v w. op_scalar v Sub w) (map (sem_sym_scalar alloc) vs) (map (sem_sym_scalar alloc) ws) =
                     map (sem_sym_scalar alloc) (map2 (sym_op Sub) vs ws)"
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
      with out sem_sym_scalar_dot[OF nev len_vw, of alloc] s1 s2 Mul show ?thesis by simp
    next
      case Div
      with bop_ne show ?thesis by simp
    qed
  qed
qed

lemma sym_eval_ast_expr_names:
  "sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws') \<Longrightarrow> expr_names (interp_expr L e) \<subseteq> dom vm"
proof (induction e arbitrary: laws \<tau> sv laws')
  case (AEVar x)
  then show ?case by auto
next
  case (ADistIndep e)
  then show ?case by (auto simp: Let_def split: option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
next
  case (AEOp bop e1 e2)
  then show ?case by (auto split: option.splits prod.splits)
next
  case (AEVec es)
  from AEVec.prems obtain \<alpha>s ss where ne: "es \<noteq> []"
    and rl: "sym_eval_ast_list vm laws es = Some (\<alpha>s, ss, laws')"
    by (auto split: if_splits option.splits prod.splits)
  have list_ok: "(\<Union>e \<in> set es. expr_names (interp_expr L e)) \<subseteq> dom vm"
    using AEVec.IH rl
  proof (induction es arbitrary: laws \<alpha>s ss laws')
    case Nil
    then show ?case by simp
  next
    case (Cons e es')
    from Cons.prems(2) obtain \<alpha> s laws1 \<alpha>s' ss' where
      re: "sym_eval_ast_expr vm laws e = Some (TScalar \<alpha>, SymScalar s, laws1)" and
      rest: "sym_eval_ast_list vm laws1 es' = Some (\<alpha>s', ss', laws')"
      by (auto split: option.splits prod.splits ty.splits sym_val.splits)
    from Cons.prems(1)[of e, OF _ re] Cons.IH[OF _ rest] Cons.prems(1)
    show ?case by auto
  qed
  with list_ok show ?case by simp
qed simp_all

lemma sym_eval_ast_expr_upd_fresh:
  "sym_eval_ast_expr vm laws e = Some res \<Longrightarrow> x \<notin> dom vm \<Longrightarrow>
   sym_eval_ast_expr (vm(x \<mapsto> v)) laws e = Some res"
proof (induction e arbitrary: laws res)
  case (AEVar y)
  then show ?case by (auto split: if_splits)
next
  case (ADistIndep e)
  then show ?case
    by (auto simp: Let_def simp del: sym_reprep_scalar.simps
             split: option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
next
  case (AEOp bop e1 e2)
  then show ?case by (auto split: option.splits prod.splits)
next
  case (AEVec es)
  from AEVec.prems(1) obtain \<alpha>s ss laws' where ne: "es \<noteq> []"
    and rl: "sym_eval_ast_list vm laws es = Some (\<alpha>s, ss, laws')"
    and res_eq: "res = (TVec \<alpha>s, SymVec ss, laws')"
    by (auto split: if_splits option.splits prod.splits)
  have list_ok: "sym_eval_ast_list (vm(x \<mapsto> v)) laws es = Some (\<alpha>s, ss, laws')"
    using AEVec.IH rl
  proof (induction es arbitrary: laws \<alpha>s ss laws')
    case Nil
    then show ?case by simp
  next
    case (Cons e es')
    from Cons.prems(2) obtain \<alpha> s laws1 \<alpha>s' ss' where
      re: "sym_eval_ast_expr vm laws e = Some (TScalar \<alpha>, SymScalar s, laws1)" and
      rest: "sym_eval_ast_list vm laws1 es' = Some (\<alpha>s', ss', laws')" and
      eqs: "\<alpha>s = \<alpha> # \<alpha>s'" "ss = s # ss'"
      by (auto split: option.splits prod.splits ty.splits sym_val.splits)
    from Cons.prems(1)[of e, OF _ re AEVec.prems(2)] Cons.IH[OF _ rest] Cons.prems(1) eqs
    show ?case by (auto simp: fun_upd_def)
  qed
  with ne res_eq show ?case by (simp add: fun_upd_def)
qed simp_all

lemma sym_reprep_scalar_type:
  assumes "sym_scalar_has_type (length laws) s \<alpha>" "sym_reprep_scalar s laws = (s', laws')"
  shows "length laws \<le> length laws' \<and> sym_scalar_has_type (length laws') s' \<alpha>"
proof (cases \<alpha>)
  case TReal
  with assms show ?thesis by simp
next
  case TDist
  with assms have hl: "sym_has_leaf s" and sub: "sym_leaves s \<subseteq> {..<length laws}" by simp_all
  from sym_reprep_scalar_witness[OF sub assms(2)] hl TDist
  show ?thesis by auto
qed

lemma sym_eval_ast_expr_sound:
  assumes wfl: "wf_law_env L"
  shows "sym_vmap_wf (length laws) vm \<Longrightarrow>
         sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws') \<Longrightarrow>
         length laws \<le> length laws' \<and>
         sym_val_has_type (length laws') sv \<tau> \<and>
         (\<exists>v \<Sigma>'. denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L e) = Some (v, \<Sigma>') \<and>
                  wf_table \<Sigma>' \<and>
                  (\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
                       ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>') \<approx>
                       ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
                       wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>' \<and>
                       wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')))"
proof (induction e arbitrary: vm laws \<tau> sv laws')
  case (AEReal r)
  then have l_eq: "laws' = laws" and t_eq: "\<tau> = TScalar TReal" and sv_eq: "sv = SymScalar (SymRat r)"
    by simp_all
  have wf0: "wf_state (sem_sym_vmap id vm) (table_of_laws L laws)"
    by (rule wf_state_sem_sym_vmap[OF wfl AEReal.prems(1)])
  let ?v = "VScalar (SReal (Some (of_rat r)))"
  have wfv0: "wf_val ?v" and rov0: "reads_only_val (dom (table_of_laws L laws)) ?v" by simp_all
  have all_\<zeta>: "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ?v), table_of_laws L laws') \<approx>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ?v)) (table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
    using wf_state_upd[OF wf0 wfv0 rov0] l_eq sv_eq by (simp add: obs_equiv_def sem_sym_scalar_def)
  from l_eq t_eq sv_eq wfl
  have "length laws \<le> length laws'"
    and "sym_val_has_type (length laws') sv \<tau>"
    and "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L (AEReal r)) = Some (?v, table_of_laws L laws')"
    and "wf_table (table_of_laws L laws')"
    by simp_all
  from this all_\<zeta> show ?case by (intro conjI exI[of _ ?v] exI[of _ "table_of_laws L laws'"])
next
  case (AEVar x)
  then obtain v_eq: "vm x = Some (\<tau>, sv)" and l_eq: "laws' = laws" by auto
  from AEVar.prems(1) v_eq have tsv: "sym_val_has_type (length laws) sv \<tau>"
    unfolding sym_vmap_wf_def by blast
  have wf0: "wf_state (sem_sym_vmap id vm) (table_of_laws L laws)"
    by (rule wf_state_sem_sym_vmap[OF wfl AEVar.prems(1)])
  from val_has_type_imp_wf[OF sym_val_has_type_val_has_type[OF tsv]]
  have wfv0: "wf_val (sem_sym_val id sv)"
    and rov0: "reads_only_val (dom (table_of_laws L laws)) (sem_sym_val id sv)" by blast+
  have all_\<zeta>: "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<approx>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
    using wf_state_upd[OF wf0 wfv0 rov0] l_eq by (simp add: obs_equiv_def)
  from v_eq l_eq tsv wfl
  have "length laws \<le> length laws'"
    and "sym_val_has_type (length laws') sv \<tau>"
    and "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L (AEVar x)) = Some (sem_sym_val id sv, table_of_laws L laws')"
    and "wf_table (table_of_laws L laws')"
    by (simp_all add: sem_sym_vmap_def)
  from this all_\<zeta> show ?case by (intro conjI exI[of _ "sem_sym_val id sv"] exI[of _ "table_of_laws L laws'"])
next
  case (AEDist k)
  then have l_eq: "laws' = laws @ [k]" and t_eq: "\<tau> = TScalar TDist"
    and sv_eq: "sv = SymScalar (SymLeaf (length laws))" by simp_all
  from AEDist.prems(1) l_eq have vm': "sym_vmap_wf (length laws') vm"
    by (auto simp: sym_vmap_wf_def intro: sym_val_has_type_mono[where n="length laws"])
  have wf': "wf_state (sem_sym_vmap id vm) (table_of_laws L laws')"
    by (rule wf_state_sem_sym_vmap[OF wfl vm'])
  have tsv: "sym_val_has_type (length laws') (SymScalar (SymLeaf (length laws))) (TScalar TDist)"
    using l_eq by simp
  from val_has_type_imp_wf[OF sym_val_has_type_val_has_type[OF tsv]]
  have wfv0: "wf_val (sem_sym_val id (SymScalar (SymLeaf (length laws))))"
    and rov0: "reads_only_val (dom (table_of_laws L laws')) (sem_sym_val id (SymScalar (SymLeaf (length laws))))"
    by blast+
  from wfl have isk: "is_real_law (L k)" unfolding wf_law_env_def by simp
  let ?v = "VScalar (SRV (proj_inst (length laws)))"
  have sem_leaf: "sem_sym_val id (SymScalar (SymLeaf (length laws))) = ?v"
    by (simp add: sem_sym_scalar_def fun_eq_iff proj_inst_def)
  have all_\<zeta>: "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ?v), table_of_laws L laws') \<approx>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ?v)) (table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
    using wf_state_upd[OF wf' wfv0 rov0] sem_leaf sv_eq by (simp add: obs_equiv_def)
  from l_eq t_eq sv_eq isk tsv wfl
  have "length laws \<le> length laws'"
    and "sym_val_has_type (length laws') sv \<tau>"
    and "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L (AEDist k)) = Some (?v, table_of_laws L laws')"
    and "wf_table (table_of_laws L laws')"
    by (simp_all add: Let_def)
  from this all_\<zeta> show ?case by (intro conjI exI[of _ ?v] exI[of _ "table_of_laws L laws'"])
next
  case (ADistIndep e)
  from ADistIndep.prems(2) obtain s laws1 s' where
    re: "sym_eval_ast_expr vm laws e = Some (TScalar TDist, SymScalar s, laws1)" and
    srep: "sym_reprep_scalar s laws1 = (s', laws')" and
    t_eq: "\<tau> = TScalar TDist" and sv_eq: "sv = SymScalar s'"
    by (auto simp: Let_def simp del: sym_reprep_scalar.simps
             split: option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
  from ADistIndep.IH[OF ADistIndep.prems(1) re] obtain v1 \<Sigma>1 where
    l1: "length laws \<le> length laws1" and
    t1: "sym_val_has_type (length laws1) (SymScalar s) (TScalar TDist)" and
    de1: "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L e) = Some (v1, \<Sigma>1)" and
    wft1: "wf_table \<Sigma>1" and
    all1: "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
             ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx>
             ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id (SymScalar s)), table_of_laws L laws1) \<and>
             wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v1)) \<Sigma>1 \<and>
             wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id (SymScalar s))) (table_of_laws L laws1)"
    by blast
  from t1 have ts: "sym_scalar_has_type (length laws1) s TDist" by simp
  from ts have hl: "sym_has_leaf s" and sub_s: "sym_leaves s \<subseteq> {..<length laws1}" by simp_all
  from hl have sem_s: "sem_sym_scalar id s = SRV (eval_sym_err id s)"
    by (simp add: sem_sym_scalar_def)
  from sym_reprep_scalar_type[OF ts srep]
  have l2: "length laws1 \<le> length laws'" and ts': "sym_scalar_has_type (length laws') s' TDist" by blast+
  from ADistIndep.prems(1) have fin_vm: "finite (dom vm)" unfolding sym_vmap_wf_def by simp
  from ex_fresh_vname[OF fin_vm] obtain \<zeta>0 where z0n: "\<zeta>0 \<notin> dom vm" by blast
  from all1[rule_format, OF z0n]
  have "sh ((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> v1)) \<zeta>0 = sh ((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar id s))) \<zeta>0"
    by (simp add: obs_equiv_def obs_def)
  then have "shape_val v1 = shape_val (VScalar (SRV (eval_sym_err id s)))"
    using sem_s by (simp add: sh_def)
  then obtain a1 where v1_eq_a: "v1 = VScalar a1" and sha1: "shape_scalar a1 = ShRV"
    by (cases v1) auto
  from sha1 obtain X1 where a1_eq: "a1 = SRV X1" by (cases a1) simp_all
  from v1_eq_a a1_eq have v1_eq: "v1 = VScalar (SRV X1)" by simp
  let ?s1 = "fresh_inst \<Sigma>1"
  let ?\<Sigma>1' = "\<Sigma>1(?s1 \<mapsto> out_law \<Sigma>1 (SRV X1))"
  let ?v = "VScalar (SRV (proj_inst ?s1))"
  from de1 v1_eq
  have de_indep: "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L (ADistIndep e)) = Some (?v, ?\<Sigma>1')"
    by (simp add: Let_def)
  from ADistIndep.prems(1) l1 have vm1: "sym_vmap_wf (length laws1) vm"
    unfolding sym_vmap_wf_def using sym_val_has_type_mono by blast
  have wf_st1: "wf_state (sem_sym_vmap id vm) (table_of_laws L laws1)"
    by (rule wf_state_sem_sym_vmap[OF wfl vm1])
  let ?s2 = "fresh_inst (table_of_laws L laws1)"
  let ?\<Sigma>2' = "(table_of_laws L laws1)(?s2 \<mapsto> out_law (table_of_laws L laws1) (SRV (eval_sym_err id s)))"
  let ?a2 = "SRV (proj_inst ?s2)"
  have rep2: "fresh_scalar_inst (table_of_laws L laws1) (sem_sym_scalar id s) = (?a2, ?\<Sigma>2')"
    by (simp add: sem_s Let_def)
  have all_\<zeta>: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> ?v), ?\<Sigma>1') \<approx>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ?v)) ?\<Sigma>1' \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
    if zn: "\<zeta> \<notin> dom vm" for \<zeta>
  proof -
    from fin_vm have "finite (insert \<zeta> (dom vm))" by simp
    from ex_fresh_vname[OF this] obtain \<zeta>a where zan: "\<zeta>a \<notin> dom vm" and zaz: "\<zeta>a \<noteq> \<zeta>" by auto
    from all1[rule_format, OF zan]
    have eq_a: "((sem_sym_vmap id vm)(\<zeta>a \<mapsto> v1), \<Sigma>1) \<approx>
                ((sem_sym_vmap id vm)(\<zeta>a \<mapsto> sem_sym_val id (SymScalar s)), table_of_laws L laws1)"
      and wf1_a: "wf_state ((sem_sym_vmap id vm)(\<zeta>a \<mapsto> v1)) \<Sigma>1"
      and wf2_a: "wf_state ((sem_sym_vmap id vm)(\<zeta>a \<mapsto> sem_sym_val id (SymScalar s))) (table_of_laws L laws1)"
      by blast+
    have h1a: "((sem_sym_vmap id vm)(\<zeta>a \<mapsto> v1)) \<zeta>a = Some (VScalar (SRV X1))" using v1_eq by simp
    have h2a: "((sem_sym_vmap id vm)(\<zeta>a \<mapsto> sem_sym_val id (SymScalar s))) \<zeta>a = Some (VScalar (SRV (eval_sym_err id s)))"
      using sem_s by simp
    from zn zaz have zn_a: "\<zeta> \<notin> dom ((sem_sym_vmap id vm)(\<zeta>a \<mapsto> v1))" by simp
    from A3_dist_indep_step[OF wf1_a wf2_a eq_a h1a h2a zn_a refl refl refl refl]
    have eq_step: "((sem_sym_vmap id vm)(\<zeta>a \<mapsto> v1, \<zeta> \<mapsto> ?v), ?\<Sigma>1') \<approx>
                   ((sem_sym_vmap id vm)(\<zeta>a \<mapsto> sem_sym_val id (SymScalar s), \<zeta> \<mapsto> VScalar ?a2), ?\<Sigma>2')"
      and wf1_s: "wf_state ((sem_sym_vmap id vm)(\<zeta>a \<mapsto> v1, \<zeta> \<mapsto> ?v)) ?\<Sigma>1'"
      and wf2_s: "wf_state ((sem_sym_vmap id vm)(\<zeta>a \<mapsto> sem_sym_val id (SymScalar s), \<zeta> \<mapsto> VScalar ?a2)) ?\<Sigma>2'"
      by blast+
    have vm_za: "vm \<zeta>a = None" using zan by (cases "vm \<zeta>a") auto
    have u1: "(((sem_sym_vmap id vm)(\<zeta>a \<mapsto> v1, \<zeta> \<mapsto> ?v))(\<zeta>a := None)) = (sem_sym_vmap id vm)(\<zeta> \<mapsto> ?v)"
      and u2: "(((sem_sym_vmap id vm)(\<zeta>a \<mapsto> sem_sym_val id (SymScalar s), \<zeta> \<mapsto> VScalar ?a2))(\<zeta>a := None)) =
               (sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar ?a2)"
      using zaz vm_za by (intro ext; auto simp: fun_upd_def sem_sym_vmap_def)+
    from A2_forgetting[OF wf1_s wf2_s eq_step, of \<zeta>a, unfolded u1 u2]
    have eq12: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> ?v), ?\<Sigma>1') \<approx> ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar ?a2), ?\<Sigma>2')"
      and wf1_f: "wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ?v)) ?\<Sigma>1'" by blast+
    from sym_reprep_scalar_sound[OF wfl wf_st1 sub_s srep rep2, of \<zeta>]
    have eq23: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar id s')), table_of_laws L laws') \<approx>
                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar ?a2), ?\<Sigma>2')"
      and wf2_f: "wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar id s'))) (table_of_laws L laws')"
      by blast+
    from eq12 eq23 wf1_f wf2_f sv_eq show ?thesis by (simp add: obs_equiv_def)
  qed
  have wft': "wf_table ?\<Sigma>1'" using all_\<zeta>[OF z0n] unfolding wf_state_def by blast
  have all_\<zeta>': "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ?v), ?\<Sigma>1') \<approx>
                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ?v)) ?\<Sigma>1' \<and>
                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
    using all_\<zeta> by blast
  from l1 l2 have l12: "length laws \<le> length laws'" by simp
  from t_eq sv_eq ts' have t_sv: "sym_val_has_type (length laws') sv \<tau>" by simp
  from l12 t_sv de_indep wft' all_\<zeta>'
  show ?case by (intro conjI exI[of _ ?v] exI[of _ ?\<Sigma>1'])
next
  case (AEOp bop e1 e2)
  from AEOp.prems(2) obtain \<tau>1 sv1 laws1 \<tau>2 sv2 where
    r1: "sym_eval_ast_expr vm laws e1 = Some (\<tau>1, sv1, laws1)" and
    r2: "sym_eval_ast_expr vm laws1 e2 = Some (\<tau>2, sv2, laws')" and
    rop: "sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 = Some (\<tau>, sv)"
    by (auto split: option.splits prod.splits)
  from AEOp.IH(1)[OF AEOp.prems(1) r1] obtain v1 \<Sigma>1 where
    l1: "length laws \<le> length laws1" and t1: "sym_val_has_type (length laws1) sv1 \<tau>1" and
    de1: "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L e1) = Some (v1, \<Sigma>1)" and
    wft1: "wf_table \<Sigma>1" and
    all1: "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
             ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx>
             ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv1), table_of_laws L laws1) \<and>
             wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v1)) \<Sigma>1 \<and>
             wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv1)) (table_of_laws L laws1)"
    by blast
  from AEOp.prems(1) l1 have vm1: "sym_vmap_wf (length laws1) vm"
    unfolding sym_vmap_wf_def using sym_val_has_type_mono by blast
  from AEOp.prems(1) have fin_vm: "finite (dom vm)" unfolding sym_vmap_wf_def by simp
  have step_e2:
    "\<exists>v2 \<Sigma>2 v.
       denote_e (sem_sym_vmap id vm) \<Sigma>1 (interp_expr L e2) = Some (v2, \<Sigma>2) \<and>
       op_val v1 bop v2 = Some v \<and>
       wf_table \<Sigma>2 \<and>
       length laws1 \<le> length laws' \<and> sym_val_has_type (length laws') sv2 \<tau>2 \<and>
       (\<forall>\<zeta>. \<zeta> \<notin> {\<zeta>1, \<zeta>2} \<union> dom vm \<longrightarrow>
            ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>2) \<approx>
            ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
            wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>2 \<and>
            wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws'))"
    if z1n: "\<zeta>1 \<notin> dom vm" and z2n: "\<zeta>2 \<notin> insert \<zeta>1 (dom vm)" for \<zeta>1 \<zeta>2
  proof -
    let ?vm1 = "vm(\<zeta>1 \<mapsto> (\<tau>1, sv1))"
    from vm1 t1 fin_vm have wfv1: "sym_vmap_wf (length laws1) ?vm1"
      unfolding sym_vmap_wf_def by auto
    from sym_eval_ast_expr_upd_fresh[OF r2 z1n]
    have r2_1: "sym_eval_ast_expr ?vm1 laws1 e2 = Some (\<tau>2, sv2, laws')" .
    from AEOp.IH(2)[OF wfv1 r2_1] obtain v2_sym \<Sigma>2_sym where
      l2: "length laws1 \<le> length laws'" and t2: "sym_val_has_type (length laws') sv2 \<tau>2" and
      de2_sym: "denote_e (sem_sym_vmap id ?vm1) (table_of_laws L laws1) (interp_expr L e2) = Some (v2_sym, \<Sigma>2_sym)" and
      all2: "\<forall>\<zeta>. \<zeta> \<notin> dom ?vm1 \<longrightarrow>
               ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> v2_sym), \<Sigma>2_sym) \<approx>
               ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> sem_sym_val id sv2), table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> v2_sym)) \<Sigma>2_sym \<and>
               wf_state ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> sem_sym_val id sv2)) (table_of_laws L laws')"
      by blast
    have sem_vm1: "sem_sym_vmap id ?vm1 = (sem_sym_vmap id vm)(\<zeta>1 \<mapsto> sem_sym_val id sv1)"
      by (intro ext) (auto simp: sem_sym_vmap_def fun_upd_def)
    from all1[rule_format, OF z1n] sem_vm1
    have eq_1: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1), \<Sigma>1) \<approx> (sem_sym_vmap id ?vm1, table_of_laws L laws1)"
      and wf_1a: "wf_state ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1)) \<Sigma>1"
      and wf_1b: "wf_state (sem_sym_vmap id ?vm1) (table_of_laws L laws1)" by simp_all
    from A3_expr_abstraction(1)[OF wf_1a wf_1b eq_1, of "interp_expr L e2"] de2_sym
    obtain v2 \<Sigma>2 where de2_upd: "denote_e ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1)) \<Sigma>1 (interp_expr L e2) = Some (v2, \<Sigma>2)"
      by auto
    have req: "restrict_env (dom vm) ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1)) = restrict_env (dom vm) (sem_sym_vmap id vm)"
      using z1n by (intro ext) (auto simp: restrict_env_def)
    from sym_eval_ast_expr_names[OF r2, of L]
    have r2_names: "expr_names (interp_expr L e2) \<subseteq> dom vm" .
    from denote_e_restrict_env[OF r2_names, of "(sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1)" \<Sigma>1]
         denote_e_restrict_env[OF r2_names, of "sem_sym_vmap id vm" \<Sigma>1] req de2_upd
    have de2: "denote_e (sem_sym_vmap id vm) \<Sigma>1 (interp_expr L e2) = Some (v2, \<Sigma>2)" by simp
    have z2_n1: "\<zeta>2 \<notin> dom ?vm1" and z2_na: "\<zeta>2 \<notin> dom ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1))" using z2n by simp_all
    from A3_expr_abstraction(2)[OF wf_1a wf_1b eq_1 de2_upd de2_sym z2_na]
    have eq_2a: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2), \<Sigma>2) \<approx> ((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> v2_sym), \<Sigma>2_sym)"
      and wf_2a: "wf_state ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2)) \<Sigma>2" by blast+
    from all2[rule_format, OF z2_n1] sem_vm1
    have eq_2b: "((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> v2_sym), \<Sigma>2_sym) \<approx>
                 ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> sem_sym_val id sv1, \<zeta>2 \<mapsto> sem_sym_val id sv2), table_of_laws L laws')"
      and wf_2b: "wf_state ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> sem_sym_val id sv1, \<zeta>2 \<mapsto> sem_sym_val id sv2)) (table_of_laws L laws')"
      by simp_all
    from eq_2a eq_2b
    have eq_comb: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2), \<Sigma>2) \<approx>
                   ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> sem_sym_val id sv1, \<zeta>2 \<mapsto> sem_sym_val id sv2), table_of_laws L laws')"
      by (simp add: obs_equiv_def)
    from sym_op_val_sound[OF rop sym_val_has_type_mono[OF t1 l2] t2, of id]
    have opv2: "op_val (sem_sym_val id sv1) bop (sem_sym_val id sv2) = Some (sem_sym_val id sv)" by blast
    have z12_ne: "\<zeta>1 \<noteq> \<zeta>2" using z2n by auto
    have h11: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2)) \<zeta>1 = Some v1"
      and h12: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> sem_sym_val id sv1, \<zeta>2 \<mapsto> sem_sym_val id sv2)) \<zeta>1 = Some (sem_sym_val id sv1)"
      and h21: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2)) \<zeta>2 = Some v2"
      and h22: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> sem_sym_val id sv1, \<zeta>2 \<mapsto> sem_sym_val id sv2)) \<zeta>2 = Some (sem_sym_val id sv2)"
      using z12_ne by simp_all
    from fin_vm have "finite ({\<zeta>1, \<zeta>2} \<union> dom vm)" by simp
    from ex_fresh_vname[OF this] obtain \<zeta>3 where z3n: "\<zeta>3 \<notin> dom ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2))" by auto
    from A3_op_val_computing(1)[OF wf_2a wf_2b eq_comb h11 h12 h21 h22 z3n, of bop] opv2
    obtain v where opv1: "op_val v1 bop v2 = Some v" by auto
    have wft2: "wf_table \<Sigma>2" using wf_2a unfolding wf_state_def by simp
    have all_sub: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>2) \<approx>
                   ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
                   wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>2 \<and>
                   wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
      if zn: "\<zeta> \<notin> {\<zeta>1, \<zeta>2} \<union> dom vm" for \<zeta>
    proof -
      from zn have zn': "\<zeta> \<notin> dom ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2))" by simp
      from A3_op_val_computing(2)[OF wf_2a wf_2b eq_comb h11 h12 h21 h22 zn' opv1 opv2]
      have eq_c: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2, \<zeta> \<mapsto> v), \<Sigma>2) \<approx>
                  ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> sem_sym_val id sv1, \<zeta>2 \<mapsto> sem_sym_val id sv2, \<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws')"
        and wf1_c: "wf_state ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2, \<zeta> \<mapsto> v)) \<Sigma>2"
        and wf2_c: "wf_state ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> sem_sym_val id sv1, \<zeta>2 \<mapsto> sem_sym_val id sv2, \<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
        by blast+
      from A2_forgetting[OF wf1_c wf2_c eq_c, of \<zeta>2]
      have eq_f1: "(((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2, \<zeta> \<mapsto> v))(\<zeta>2 := None), \<Sigma>2) \<approx>
                   (((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> sem_sym_val id sv1, \<zeta>2 \<mapsto> sem_sym_val id sv2, \<zeta> \<mapsto> sem_sym_val id sv))(\<zeta>2 := None), table_of_laws L laws')"
        and wf1_f1: "wf_state (((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2, \<zeta> \<mapsto> v))(\<zeta>2 := None)) \<Sigma>2"
        and wf2_f1: "wf_state (((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> sem_sym_val id sv1, \<zeta>2 \<mapsto> sem_sym_val id sv2, \<zeta> \<mapsto> sem_sym_val id sv))(\<zeta>2 := None)) (table_of_laws L laws')"
        by blast+
      have vm_z1: "vm \<zeta>1 = None" and vm_z2: "vm \<zeta>2 = None"
        using z1n z2n by (cases "vm \<zeta>1"; cases "vm \<zeta>2"; auto)+
      have r1: "((((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> v1, \<zeta>2 \<mapsto> v2, \<zeta> \<mapsto> v))(\<zeta>2 := None))(\<zeta>1 := None)) =
                (sem_sym_vmap id vm)(\<zeta> \<mapsto> v)"
        and r2: "((((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> sem_sym_val id sv1, \<zeta>2 \<mapsto> sem_sym_val id sv2, \<zeta> \<mapsto> sem_sym_val id sv))(\<zeta>2 := None))(\<zeta>1 := None)) =
                 (sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)"
        using vm_z1 vm_z2 z12_ne zn by (intro ext; auto simp: fun_upd_def sem_sym_vmap_def)+
      from A2_forgetting[OF wf1_f1 wf2_f1 eq_f1, of \<zeta>1, unfolded r1 r2]
      show ?thesis .
    qed
    have all_sub': "\<forall>\<zeta>. \<zeta> \<notin> {\<zeta>1, \<zeta>2} \<union> dom vm \<longrightarrow>
                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>2) \<approx>
                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>2 \<and>
                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
      using all_sub by blast
    from de2 opv1 wft2 l2 t2 all_sub'
    show ?thesis by (intro conjI exI[of _ v2] exI[of _ \<Sigma>2] exI[of _ v])
  qed
  from ex_fresh_vname[OF fin_vm] obtain \<zeta>1_0 where z1_0: "\<zeta>1_0 \<notin> dom vm" by blast
  from fin_vm have "finite (insert \<zeta>1_0 (dom vm))" by simp
  from ex_fresh_vname[OF this] obtain \<zeta>2_0 where z2_0: "\<zeta>2_0 \<notin> insert \<zeta>1_0 (dom vm)" by blast
  from step_e2[OF z1_0 z2_0] obtain v2 \<Sigma>2 v where
    de2: "denote_e (sem_sym_vmap id vm) \<Sigma>1 (interp_expr L e2) = Some (v2, \<Sigma>2)" and
    opv: "op_val v1 bop v2 = Some v" and
    wft2: "wf_table \<Sigma>2" and
    l2: "length laws1 \<le> length laws'" and
    t2: "sym_val_has_type (length laws') sv2 \<tau>2"
    by blast
  have all_\<zeta>: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>2) \<approx>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>2 \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
    if zn: "\<zeta> \<notin> dom vm" for \<zeta>
  proof -
    from fin_vm have "finite (insert \<zeta> (dom vm))" by simp
    from ex_fresh_vname[OF this] obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom vm" and z1z: "\<zeta>1 \<noteq> \<zeta>" by auto
    from fin_vm have "finite (insert \<zeta> (insert \<zeta>1 (dom vm)))" by simp
    from ex_fresh_vname[OF this] obtain \<zeta>2 where z2n: "\<zeta>2 \<notin> insert \<zeta>1 (dom vm)" and z2z: "\<zeta>2 \<noteq> \<zeta>" by auto
    from step_e2[OF z1n z2n] obtain v2' \<Sigma>2' v' where
      de2': "denote_e (sem_sym_vmap id vm) \<Sigma>1 (interp_expr L e2) = Some (v2', \<Sigma>2')" and
      opv': "op_val v1 bop v2' = Some v'" and
      all_sub: "\<forall>\<zeta>. \<zeta> \<notin> {\<zeta>1, \<zeta>2} \<union> dom vm \<longrightarrow>
                  ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v'), \<Sigma>2') \<approx>
                  ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
                  wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v')) \<Sigma>2' \<and>
                  wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
      by blast
    from de2 de2' opv opv' have "v2' = v2" "\<Sigma>2' = \<Sigma>2" "v' = v" by simp_all
    with all_sub[rule_format, of \<zeta>] zn z1z z2z show ?thesis by simp
  qed
  from sym_op_val_sound[OF rop sym_val_has_type_mono[OF t1 l2] t2, of id]
  have t': "sym_val_has_type (length laws') sv \<tau>" by blast
  from de1 de2 opv have de_full: "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L (AEOp bop e1 e2)) = Some (v, \<Sigma>2)"
    by simp
  have all_\<zeta>': "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>2) \<approx>
                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>2 \<and>
                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
    using all_\<zeta> by blast
  from l1 l2 have l12: "length laws \<le> length laws'" by simp
  from l12 t' de_full wft2 all_\<zeta>'
  show ?case by (intro conjI exI[of _ v] exI[of _ \<Sigma>2])
next
  case (AEVec es)
  from AEVec.prems(2) obtain \<alpha>s ss where
    ne: "es \<noteq> []" and
    rl: "sym_eval_ast_list vm laws es = Some (\<alpha>s, ss, laws')" and
    out: "\<tau> = TVec \<alpha>s" "sv = SymVec ss"
    by (auto split: if_splits option.splits prod.splits)
  have list_ok:
    "\<And>vm laws \<alpha>s ss laws'.
       (\<forall>e \<in> set es. \<forall>vm laws \<tau> sv laws'. sym_vmap_wf (length laws) vm \<longrightarrow>
          sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws') \<longrightarrow>
          length laws \<le> length laws' \<and> sym_val_has_type (length laws') sv \<tau> \<and>
          (\<exists>v \<Sigma>'. denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L e) = Some (v, \<Sigma>') \<and>
                   wf_table \<Sigma>' \<and>
                   (\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
                        ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>') \<approx>
                        ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
                        wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>' \<and>
                        wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')))) \<Longrightarrow>
       es \<noteq> [] \<Longrightarrow> sym_vmap_wf (length laws) vm \<Longrightarrow>
       sym_eval_ast_list vm laws es = Some (\<alpha>s, ss, laws') \<Longrightarrow>
       length laws \<le> length laws' \<and>
       ss \<noteq> [] \<and> list_all2 (sym_scalar_has_type (length laws')) ss \<alpha>s \<and>
       (\<exists>as \<Sigma>'. denote_e_list (sem_sym_vmap id vm) (table_of_laws L laws) (map (interp_expr L) es) = Some (as, \<Sigma>') \<and>
                wf_table \<Sigma>' \<and>
                (\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
                     ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec as), \<Sigma>') \<approx>
                     ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss)), table_of_laws L laws') \<and>
                     wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec as)) \<Sigma>' \<and>
                     wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss))) (table_of_laws L laws')))"
  proof (induction es)
    case Nil thus ?case by simp
  next
    case (Cons e es')
    from Cons.prems(4) obtain \<alpha> s laws1 \<alpha>s' ss' where
      r1: "sym_eval_ast_expr vm laws e = Some (TScalar \<alpha>, SymScalar s, laws1)" and
      r2: "sym_eval_ast_list vm laws1 es' = Some (\<alpha>s', ss', laws')" and
      eqs: "\<alpha>s = \<alpha> # \<alpha>s'" "ss = s # ss'"
      by (auto split: option.splits prod.splits ty.splits sym_val.splits)
    from Cons.prems(1)[rule_format, OF _ Cons.prems(3) r1]
    obtain v1 \<Sigma>1 where
      l1: "length laws \<le> length laws1" and t1_v: "sym_val_has_type (length laws1) (SymScalar s) (TScalar \<alpha>)" and
      de1: "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L e) = Some (v1, \<Sigma>1)" and
      wft1: "wf_table \<Sigma>1" and
      all1: "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar id s)), table_of_laws L laws1) \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v1)) \<Sigma>1 \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar id s))) (table_of_laws L laws1)"
      by auto
    from t1_v have ts: "sym_scalar_has_type (length laws1) s \<alpha>" by simp
    from Cons.prems(3) have fin_vm: "finite (dom vm)" unfolding sym_vmap_wf_def by simp
    from Cons.prems(3) l1 have vm1: "sym_vmap_wf (length laws1) vm"
      unfolding sym_vmap_wf_def using sym_val_has_type_mono by blast
    from ex_fresh_vname[OF fin_vm] obtain \<zeta>a where zan: "\<zeta>a \<notin> dom vm" by blast
    from all1[rule_format, OF zan]
    have "sh ((sem_sym_vmap id vm)(\<zeta>a \<mapsto> v1)) \<zeta>a = sh ((sem_sym_vmap id vm)(\<zeta>a \<mapsto> VScalar (sem_sym_scalar id s))) \<zeta>a"
      by (simp add: obs_equiv_def obs_def)
    then have "shape_val v1 = shape_val (VScalar (sem_sym_scalar id s))" by (simp add: sh_def)
    then obtain a1 where v1_eq: "v1 = VScalar a1" by (cases v1) auto
    show ?case
    proof (cases "es' = []")
      case True
      with r2 eqs have l'_eq: "laws' = laws1" and \<alpha>s'_eq: "\<alpha>s' = []" and ss'_eq: "ss' = []" by simp_all
      from de1 v1_eq True have dl: "denote_e_list (sem_sym_vmap id vm) (table_of_laws L laws) (map (interp_expr L) (e # es')) = Some ([a1], \<Sigma>1)"
        by simp
      have all_\<zeta>: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec [a1]), \<Sigma>1) \<approx>
                   ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss)), table_of_laws L laws') \<and>
                   wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec [a1])) \<Sigma>1 \<and>
                   wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss))) (table_of_laws L laws')"
        if zn: "\<zeta> \<notin> dom vm" for \<zeta>
      proof -
        from fin_vm have "finite (insert \<zeta> (dom vm))" by simp
        from ex_fresh_vname[OF this] obtain \<zeta>0 where z0n: "\<zeta>0 \<notin> dom vm" and z0ne: "\<zeta>0 \<noteq> \<zeta>" by auto
        from all1[rule_format, OF z0n] v1_eq
        have eq0: "((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar a1), \<Sigma>1) \<approx>
                   ((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar id s)), table_of_laws L laws1)"
          and wf10: "wf_state ((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar a1)) \<Sigma>1"
          and wf20: "wf_state ((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar id s))) (table_of_laws L laws1)"
          by blast+
        have zn': "\<zeta> \<notin> dom ((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar a1))" using zn z0ne by simp
        have h10: "((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar a1)) \<zeta>0 = Some (VScalar a1)"
          and h20: "((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar id s))) \<zeta>0 = Some (VScalar (sem_sym_scalar id s))"
          by simp_all
        from A2_singleton_vec[OF wf10 wf20 eq0 h10 h20 zn']
        have eq1: "((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar a1, \<zeta> \<mapsto> VVec [a1]), \<Sigma>1) \<approx>
                   ((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar id s), \<zeta> \<mapsto> VVec [sem_sym_scalar id s]), table_of_laws L laws1)"
          and wf11: "wf_state ((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar a1, \<zeta> \<mapsto> VVec [a1])) \<Sigma>1"
          and wf21: "wf_state ((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar id s), \<zeta> \<mapsto> VVec [sem_sym_scalar id s])) (table_of_laws L laws1)"
          by blast+
        have vm_z0: "vm \<zeta>0 = None" using z0n by (cases "vm \<zeta>0") auto
        have u1: "(((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar a1, \<zeta> \<mapsto> VVec [a1]))(\<zeta>0 := None)) = (sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec [a1])"
          and u2: "(((sem_sym_vmap id vm)(\<zeta>0 \<mapsto> VScalar (sem_sym_scalar id s), \<zeta> \<mapsto> VVec [sem_sym_scalar id s]))(\<zeta>0 := None)) =
                   (sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec [sem_sym_scalar id s])"
          using z0ne vm_z0 by (intro ext; auto simp: fun_upd_def sem_sym_vmap_def)+
        from A2_forgetting[OF wf11 wf21 eq1, of \<zeta>0] u1 u2 eqs ss'_eq l'_eq
        show ?thesis by simp
      qed
      have all_\<zeta>': "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
                    ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec [a1]), \<Sigma>1) \<approx>
                    ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss)), table_of_laws L laws') \<and>
                    wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec [a1])) \<Sigma>1 \<and>
                    wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss))) (table_of_laws L laws')"
        using all_\<zeta> by blast
      from l1 l'_eq eqs \<alpha>s'_eq ss'_eq ts
      have l_le: "length laws \<le> length laws'" and ne_ss: "ss \<noteq> []"
        and l2_ss: "list_all2 (sym_scalar_has_type (length laws')) ss \<alpha>s" by simp_all
      from l_le ne_ss l2_ss dl wft1 all_\<zeta>'
      show ?thesis by (intro conjI exI[of _ "[a1]"] exI[of _ \<Sigma>1])
    next
      case False
      have list_upd_fresh:
        "\<And>laws \<alpha>s ss laws'.
           sym_eval_ast_list vm laws es' = Some (\<alpha>s, ss, laws') \<Longrightarrow>
           \<zeta>1 \<notin> dom vm \<Longrightarrow>
           sym_eval_ast_list (vm(\<zeta>1 \<mapsto> v)) laws es' = Some (\<alpha>s, ss, laws')" for \<zeta>1 v
      proof (induction es')
        case Nil thus ?case by simp
      next
        case (Cons e0 es0)
        from Cons.prems(1) obtain \<alpha>0 s0 laws0 \<alpha>s0 ss0 where
          re0: "sym_eval_ast_expr vm laws e0 = Some (TScalar \<alpha>0, SymScalar s0, laws0)" and
          rest0: "sym_eval_ast_list vm laws0 es0 = Some (\<alpha>s0, ss0, laws')" and
          eq0: "\<alpha>s = \<alpha>0 # \<alpha>s0" "ss = s0 # ss0"
          by (auto split: option.splits prod.splits ty.splits sym_val.splits)
        from sym_eval_ast_expr_upd_fresh[OF re0 Cons.prems(2), of v]
             Cons.IH[OF rest0 Cons.prems(2)] eq0
        show ?case by (auto simp: fun_upd_def)
      qed
      have list_names:
        "\<And>laws \<alpha>s ss laws'.
           sym_eval_ast_list vm laws es' = Some (\<alpha>s, ss, laws') \<Longrightarrow>
           (\<Union>e \<in> set es'. expr_names (interp_expr L e)) \<subseteq> dom vm"
      proof (induction es')
        case Nil thus ?case by simp
      next
        case (Cons e0 es0)
        from Cons.prems obtain \<alpha>0 s0 laws0 \<alpha>s0 ss0 where
          re0: "sym_eval_ast_expr vm laws e0 = Some (TScalar \<alpha>0, SymScalar s0, laws0)" and
          rest0: "sym_eval_ast_list vm laws0 es0 = Some (\<alpha>s0, ss0, laws')"
          by (auto split: option.splits prod.splits ty.splits sym_val.splits)
        from sym_eval_ast_expr_names[OF re0, of L] Cons.IH[OF rest0]
        show ?case by auto
      qed
      have step_for:
        "\<exists>as'' \<Sigma>''.
           denote_e_list (sem_sym_vmap id vm) \<Sigma>1 (map (interp_expr L) es') = Some (as'', \<Sigma>'') \<and>
           wf_table \<Sigma>'' \<and>
           (\<forall>\<zeta>. \<zeta> \<notin> insert \<zeta>1 (dom vm) \<longrightarrow>
                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as'')), \<Sigma>'') \<approx>
                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss')), table_of_laws L laws') \<and>
                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as''))) \<Sigma>'' \<and>
                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss'))) (table_of_laws L laws')) \<and>
           length laws1 \<le> length laws' \<and> ss' \<noteq> [] \<and> list_all2 (sym_scalar_has_type (length laws')) ss' \<alpha>s'"
        if z1n: "\<zeta>1 \<notin> dom vm" for \<zeta>1
      proof -
        let ?vm1 = "vm(\<zeta>1 \<mapsto> (TScalar \<alpha>, SymScalar s))"
        from vm1 ts fin_vm have wfv1: "sym_vmap_wf (length laws1) ?vm1"
          unfolding sym_vmap_wf_def by auto
        from list_upd_fresh[OF r2 z1n]
        have r2_1: "sym_eval_ast_list ?vm1 laws1 es' = Some (\<alpha>s', ss', laws')" .
        have ih_pre: "\<forall>e \<in> set es'. \<forall>vm laws \<tau> sv laws'. sym_vmap_wf (length laws) vm \<longrightarrow>
              sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws') \<longrightarrow>
              length laws \<le> length laws' \<and> sym_val_has_type (length laws') sv \<tau> \<and>
              (\<exists>v \<Sigma>'. denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L e) = Some (v, \<Sigma>') \<and>
                       wf_table \<Sigma>' \<and>
                       (\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
                            ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>') \<approx>
                            ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
                            wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>' \<and>
                            wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')))"
        proof (intro ballI)
          fix e0 assume "e0 \<in> set es'"
          then have "e0 \<in> set (e # es')" by simp
          from Cons.prems(1)[THEN bspec, OF this]
          show "\<forall>vm laws \<tau> sv laws'. sym_vmap_wf (length laws) vm \<longrightarrow>
                  sym_eval_ast_expr vm laws e0 = Some (\<tau>, sv, laws') \<longrightarrow>
                  length laws \<le> length laws' \<and> sym_val_has_type (length laws') sv \<tau> \<and>
                  (\<exists>v \<Sigma>'. denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L e0) = Some (v, \<Sigma>') \<and>
                           wf_table \<Sigma>' \<and>
                           (\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
                                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>') \<approx>
                                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
                                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>' \<and>
                                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')))" .
        qed
        from Cons.IH[OF ih_pre False wfv1 r2_1]
        have l2: "length laws1 \<le> length laws'" and ne_ss': "ss' \<noteq> []"
          and l2_ss': "list_all2 (sym_scalar_has_type (length laws')) ss' \<alpha>s'"
          and ex_rest: "\<exists>as' \<Sigma>2'. denote_e_list (sem_sym_vmap id ?vm1) (table_of_laws L laws1) (map (interp_expr L) es') = Some (as', \<Sigma>2') \<and>
                                   wf_table \<Sigma>2' \<and>
                                   (\<forall>\<zeta>. \<zeta> \<notin> dom ?vm1 \<longrightarrow>
                                        ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> VVec as'), \<Sigma>2') \<approx>
                                        ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss')), table_of_laws L laws') \<and>
                                        wf_state ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> VVec as')) \<Sigma>2' \<and>
                                        wf_state ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss'))) (table_of_laws L laws'))"
          by blast+
        from ex_rest obtain as' \<Sigma>2' where
          dl1: "denote_e_list (sem_sym_vmap id ?vm1) (table_of_laws L laws1) (map (interp_expr L) es') = Some (as', \<Sigma>2')"
          and all_rest: "\<forall>\<zeta>. \<zeta> \<notin> dom ?vm1 \<longrightarrow>
            ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> VVec as'), \<Sigma>2') \<approx>
            ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss')), table_of_laws L laws') \<and>
            wf_state ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> VVec as')) \<Sigma>2' \<and>
            wf_state ((sem_sym_vmap id ?vm1)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss'))) (table_of_laws L laws')"
          by blast
        have sem_vm1: "sem_sym_vmap id ?vm1 = (sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar (sem_sym_scalar id s))"
          by (intro ext) (auto simp: sem_sym_vmap_def fun_upd_def)
        from all1[rule_format, OF z1n] v1_eq sem_vm1
        have eq_h: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1), \<Sigma>1) \<approx> (sem_sym_vmap id ?vm1, table_of_laws L laws1)"
          and wf_h1: "wf_state ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1"
          and wf_h2: "wf_state (sem_sym_vmap id ?vm1) (table_of_laws L laws1)"
          by simp_all
        let ?vec_es = "EVec (map (interp_expr L) es')"
        from False dl1 have de_vec1: "denote_e (sem_sym_vmap id ?vm1) (table_of_laws L laws1) ?vec_es = Some (VVec as', \<Sigma>2')"
          by simp
        from A3_expr_abstraction(1)[OF wf_h1 wf_h2 eq_h, of ?vec_es] de_vec1
        obtain v_vec \<Sigma>'' where de_vec0: "denote_e ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1 ?vec_es = Some (v_vec, \<Sigma>'')"
          by auto
        from False de_vec0 obtain as'' where dl_a': "denote_e_list ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1 (map (interp_expr L) es') = Some (as'', \<Sigma>'')"
          and v_vec_eq: "v_vec = VVec as''"
          by (auto split: option.splits prod.splits)
        have names_agree: "denote_e ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1 ?vec_es =
                           denote_e (sem_sym_vmap id vm) \<Sigma>1 ?vec_es"
        proof -
          have req: "restrict_env (dom vm) ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1)) = restrict_env (dom vm) (sem_sym_vmap id vm)"
            using z1n by (intro ext) (auto simp: restrict_env_def)
          have rnames: "expr_names ?vec_es \<subseteq> dom vm" using list_names[OF r2] by auto
          from denote_e_restrict_env[OF rnames, of "(sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1)" \<Sigma>1]
               denote_e_restrict_env[OF rnames, of "sem_sym_vmap id vm" \<Sigma>1] req
          show ?thesis by simp
        qed
        from de_vec0 names_agree v_vec_eq False
        have dl_base: "denote_e_list (sem_sym_vmap id vm) \<Sigma>1 (map (interp_expr L) es') = Some (as'', \<Sigma>'')"
          by (cases "denote_e_list (sem_sym_vmap id vm) \<Sigma>1 (map (interp_expr L) es')") auto
        have wft_full: "wf_table \<Sigma>''"
        proof -
          from fin_vm have "finite (insert \<zeta>1 (dom vm))" by simp
          from ex_fresh_vname[OF this] obtain \<zeta>2 where z2n: "\<zeta>2 \<notin> dom ?vm1" by auto
          have z2n_a': "\<zeta>2 \<notin> dom ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1))" using z2n by simp
          from A3_expr_abstraction(2)[OF wf_h1 wf_h2 eq_h de_vec0 de_vec1 z2n_a']
          show ?thesis unfolding wf_state_def by blast
        qed
        have all_sub: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as'')), \<Sigma>'') \<approx>
                       ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss')), table_of_laws L laws') \<and>
                       wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as''))) \<Sigma>'' \<and>
                       wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss'))) (table_of_laws L laws')"
          if zn: "\<zeta> \<notin> insert \<zeta>1 (dom vm)" for \<zeta>
        proof -
          from fin_vm have "finite (insert \<zeta> (insert \<zeta>1 (dom vm)))" by simp
          from ex_fresh_vname[OF this] obtain \<zeta>2 where
            z2n: "\<zeta>2 \<notin> dom ?vm1" and z2z: "\<zeta>2 \<noteq> \<zeta>" and z21: "\<zeta>2 \<noteq> \<zeta>1" by auto
          have z2n_a': "\<zeta>2 \<notin> dom ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1))" using z2n by simp
          from A3_expr_abstraction(2)[OF wf_h1 wf_h2 eq_h de_vec0 de_vec1 z2n_a'] v_vec_eq
          have eq_step1: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as''), \<Sigma>'') \<approx>
                          ((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec as'), \<Sigma>2')"
            and wf1_s1: "wf_state ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'')) \<Sigma>''"
            and wf2_s1: "wf_state ((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec as')) \<Sigma>2'" by blast+
          from all_rest[rule_format, OF z2n]
          have eq_step2: "((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec as'), \<Sigma>2') \<approx>
                          ((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec (map (sem_sym_scalar id) ss')), table_of_laws L laws')"
            and wf2_s2: "wf_state ((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec (map (sem_sym_scalar id) ss'))) (table_of_laws L laws')"
            by blast+
          from eq_step1 eq_step2
          have eq_comb: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as''), \<Sigma>'') \<approx>
                         ((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec (map (sem_sym_scalar id) ss')), table_of_laws L laws')"
            by (simp add: obs_equiv_def)
          from zn z2z have z_dom: "\<zeta> \<notin> dom ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as''))"
            by simp
          have h1a: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'')) \<zeta>1 = Some (VScalar a1)"
            and h2a: "((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec (map (sem_sym_scalar id) ss'))) \<zeta>1 = Some (VScalar (sem_sym_scalar id s))"
            and h1b: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'')) \<zeta>2 = Some (VVec as'')"
            and h2b: "((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec (map (sem_sym_scalar id) ss'))) \<zeta>2 = Some (VVec (map (sem_sym_scalar id) ss'))"
            using z21 sem_vm1 by simp_all
          from A2_cons_vec[OF wf1_s1 wf2_s2 eq_comb h1a h2a h1b h2b z_dom]
          have eq_c: "((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'', \<zeta> \<mapsto> VVec (a1 # as'')), \<Sigma>'') \<approx>
                      ((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec (map (sem_sym_scalar id) ss'), \<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss')), table_of_laws L laws')"
            and wf1_c: "wf_state ((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'', \<zeta> \<mapsto> VVec (a1 # as''))) \<Sigma>''"
            and wf2_c: "wf_state ((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec (map (sem_sym_scalar id) ss'), \<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss'))) (table_of_laws L laws')"
            by blast+
          from A2_forgetting[OF wf1_c wf2_c eq_c, of \<zeta>2]
          have eq_f1: "(((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'', \<zeta> \<mapsto> VVec (a1 # as'')))(\<zeta>2 := None), \<Sigma>'') \<approx>
                       (((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec (map (sem_sym_scalar id) ss'), \<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss')))(\<zeta>2 := None), table_of_laws L laws')"
            and wf1_f1: "wf_state (((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'', \<zeta> \<mapsto> VVec (a1 # as'')))(\<zeta>2 := None)) \<Sigma>''"
            and wf2_f1: "wf_state (((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec (map (sem_sym_scalar id) ss'), \<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss')))(\<zeta>2 := None)) (table_of_laws L laws')"
            by blast+
          have vm_z1: "vm \<zeta>1 = None" and vm_z2: "vm \<zeta>2 = None"
            using z1n z2n by (cases "vm \<zeta>1"; cases "vm \<zeta>2"; auto)+
          have r1: "((((sem_sym_vmap id vm)(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VVec as'', \<zeta> \<mapsto> VVec (a1 # as'')))(\<zeta>2 := None))(\<zeta>1 := None)) =
                    (sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as''))"
            and r2: "((((sem_sym_vmap id ?vm1)(\<zeta>2 \<mapsto> VVec (map (sem_sym_scalar id) ss'), \<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss')))(\<zeta>2 := None))(\<zeta>1 := None)) =
                     (sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss'))"
            using vm_z1 vm_z2 z21 z2z zn sem_vm1 by (intro ext; auto simp: fun_upd_def sem_sym_vmap_def)+
          from A2_forgetting[OF wf1_f1 wf2_f1 eq_f1, of \<zeta>1, unfolded r1 r2]
          show ?thesis .
        qed
        have all_sub': "\<forall>\<zeta>. \<zeta> \<notin> insert \<zeta>1 (dom vm) \<longrightarrow>
                    ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as'')), \<Sigma>'') \<approx>
                    ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss')), table_of_laws L laws') \<and>
                    wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as''))) \<Sigma>'' \<and>
                    wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss'))) (table_of_laws L laws')"
          using all_sub by blast
        from dl_base wft_full all_sub' l2 ne_ss' l2_ss'
        show ?thesis by (intro conjI exI[of _ as''] exI[of _ \<Sigma>''])
      qed
      from ex_fresh_vname[OF fin_vm] obtain \<zeta>0 where z0n: "\<zeta>0 \<notin> dom vm" by blast
      from step_for[OF z0n] obtain as_r \<Sigma>_r where
        dl_base: "denote_e_list (sem_sym_vmap id vm) \<Sigma>1 (map (interp_expr L) es') = Some (as_r, \<Sigma>_r)"
        and wft_r: "wf_table \<Sigma>_r" and l2: "length laws1 \<le> length laws'"
        and ne_ss': "ss' \<noteq> []" and l2_ss': "list_all2 (sym_scalar_has_type (length laws')) ss' \<alpha>s'"
        by blast
      from de1 v1_eq dl_base
      have dl_full: "denote_e_list (sem_sym_vmap id vm) (table_of_laws L laws) (map (interp_expr L) (e # es')) = Some (a1 # as_r, \<Sigma>_r)"
        by simp
      have all_\<zeta>: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as_r)), \<Sigma>_r) \<approx>
                   ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss)), table_of_laws L laws') \<and>
                   wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as_r))) \<Sigma>_r \<and>
                   wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss))) (table_of_laws L laws')"
        if zn: "\<zeta> \<notin> dom vm" for \<zeta>
      proof -
        from fin_vm have "finite (insert \<zeta> (dom vm))" by simp
        from ex_fresh_vname[OF this] obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom vm" and z1z: "\<zeta>1 \<noteq> \<zeta>" by auto
        from step_for[OF z1n] obtain as'' \<Sigma>'' where
          dl1: "denote_e_list (sem_sym_vmap id vm) \<Sigma>1 (map (interp_expr L) es') = Some (as'', \<Sigma>'')"
          and all_sub: "\<forall>\<zeta>. \<zeta> \<notin> insert \<zeta>1 (dom vm) \<longrightarrow>
                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as'')), \<Sigma>'') \<approx>
                ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss')), table_of_laws L laws') \<and>
                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as''))) \<Sigma>'' \<and>
                wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (sem_sym_scalar id s # map (sem_sym_scalar id) ss'))) (table_of_laws L laws')"
          by blast
        from dl1 dl_base have "as'' = as_r" "\<Sigma>'' = \<Sigma>_r" by simp_all
        with all_sub[rule_format, of \<zeta>] zn z1z eqs show ?thesis by simp
      qed
      have all_\<zeta>': "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
                    ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as_r)), \<Sigma>_r) \<approx>
                    ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss)), table_of_laws L laws') \<and>
                    wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (a1 # as_r))) \<Sigma>_r \<and>
                    wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss))) (table_of_laws L laws')"
        using all_\<zeta> by blast
      from l1 l2 sym_scalar_has_type_mono[OF ts l2] l2_ss' eqs ne_ss'
      have l_le: "length laws \<le> length laws'" and ne_ss: "ss \<noteq> []"
        and l2_ss: "list_all2 (sym_scalar_has_type (length laws')) ss \<alpha>s" by simp_all
      from l_le ne_ss l2_ss dl_full wft_r all_\<zeta>'
      show ?thesis by (intro conjI exI[of _ "a1 # as_r"] exI[of _ \<Sigma>_r])
    qed
  qed
  from list_ok[OF _ ne AEVec.prems(1) rl] AEVec.IH
  obtain as \<Sigma>' where
    l_le: "length laws \<le> length laws'" and
    ness: "ss \<noteq> []" and
    l2ss: "list_all2 (sym_scalar_has_type (length laws')) ss \<alpha>s" and
    dl: "denote_e_list (sem_sym_vmap id vm) (table_of_laws L laws) (map (interp_expr L) es) = Some (as, \<Sigma>')" and
    wft: "wf_table \<Sigma>'" and
    all_\<zeta>: "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
             ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec as), \<Sigma>') \<approx>
             ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss)), table_of_laws L laws') \<and>
             wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec as)) \<Sigma>' \<and>
             wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VVec (map (sem_sym_scalar id) ss))) (table_of_laws L laws')"
    by blast
  from out ness l2ss have t_vec: "sym_val_has_type (length laws') sv \<tau>" by simp
  from out have sem_vec: "sem_sym_val id sv = VVec (map (sem_sym_scalar id) ss)" by simp
  from ne dl have de_vec: "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L (AEVec es)) = Some (VVec as, \<Sigma>')"
    by simp
  from l_le t_vec de_vec wft all_\<zeta>[folded sem_vec]
  show ?case by (intro conjI exI[of _ "VVec as"] exI[of _ \<Sigma>'])
qed

lemma obs_equiv_fresh_to_x:
  assumes fin: "finite (dom \<eta>)"
    and all_\<zeta>: "\<forall>\<zeta>. \<zeta> \<notin> dom \<eta> \<longrightarrow>
          (\<eta>(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>(\<zeta> \<mapsto> v2), \<Sigma>2) \<and>
          wf_state (\<eta>(\<zeta> \<mapsto> v1)) \<Sigma>1 \<and> wf_state (\<eta>(\<zeta> \<mapsto> v2)) \<Sigma>2"
    and nev: "v1 \<noteq> VVec []"
  shows "(\<eta>(x \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>(x \<mapsto> v2), \<Sigma>2) \<and>
         wf_state (\<eta>(x \<mapsto> v1)) \<Sigma>1 \<and> wf_state (\<eta>(x \<mapsto> v2)) \<Sigma>2"
proof (cases "x \<in> dom \<eta>")
  case False
  from all_\<zeta>[rule_format, OF False] show ?thesis .
next
  case True
  from ex_fresh_vname[OF fin] obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>" by blast
  from all_\<zeta>[rule_format, OF zn]
  have eqz: "(\<eta>(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>(\<zeta> \<mapsto> v2), \<Sigma>2)"
    and wf1z: "wf_state (\<eta>(\<zeta> \<mapsto> v1)) \<Sigma>1"
    and wf2z: "wf_state (\<eta>(\<zeta> \<mapsto> v2)) \<Sigma>2"
    by blast+
  have zne: "\<zeta> \<noteq> x" using zn True by auto
  have u1: "(\<eta>(\<zeta> \<mapsto> v1))(x := None) = (\<eta>(x := None))(\<zeta> \<mapsto> v1)"
    and u2: "(\<eta>(\<zeta> \<mapsto> v2))(x := None) = (\<eta>(x := None))(\<zeta> \<mapsto> v2)"
    using zne by (intro ext; auto simp: fun_upd_def)+
  from A2_forgetting[OF wf1z wf2z eqz, of x, unfolded u1 u2]
  have eq_fx: "((\<eta>(x := None))(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> ((\<eta>(x := None))(\<zeta> \<mapsto> v2), \<Sigma>2)"
    and wf1_fx: "wf_state ((\<eta>(x := None))(\<zeta> \<mapsto> v1)) \<Sigma>1"
    and wf2_fx: "wf_state ((\<eta>(x := None))(\<zeta> \<mapsto> v2)) \<Sigma>2"
    by blast+
  have z_none: "\<And>v. ((\<eta>(x := None))(\<zeta> \<mapsto> v))(\<zeta> := None) = \<eta>(x := None)"
    using zn by (intro ext) (auto simp: fun_upd_def domIff)
  from A2_forgetting[OF wf1_fx wf2_fx eq_fx, of \<zeta>, unfolded z_none]
  have wf1_base: "wf_state (\<eta>(x := None)) \<Sigma>1"
    and wf2_base: "wf_state (\<eta>(x := None)) \<Sigma>2" by blast+
  have rep_x: "\<And>v. (\<eta>(x := None))(x \<mapsto> v) = \<eta>(x \<mapsto> v)"
    by (intro ext) (auto simp: fun_upd_def)
  have zn_fx: "\<zeta> \<notin> dom (\<eta>(x := None))" using zn by simp
  from A2_replace_var[OF wf1_base wf2_base eq_fx wf1_fx wf2_fx zn_fx zn_fx zne nev, unfolded rep_x]
  show ?thesis .
qed

lemma sym_eval_ast_stmt_sound:
  assumes wfl: "wf_law_env L"
    and wfv: "sym_vmap_wf (length laws) vm"
    and re: "region_equiv (dom vm) (\<eta>, \<Sigma>) (sem_sym_vmap id vm, table_of_laws L laws)"
    and st_ok: "sym_eval_ast_stmt vm laws st = Some (vm', laws')"
  shows "length laws \<le> length laws' \<and>
         sym_vmap_wf (length laws') vm' \<and>
         (\<exists>\<eta>' \<Sigma>'. denote_s \<eta> \<Sigma> (interp_stmt L st) = Some (\<eta>', \<Sigma>') \<and>
                  region_equiv (dom vm') (\<eta>', \<Sigma>') (sem_sym_vmap id vm', table_of_laws L laws'))"
proof -
  from wfv have fin_vm: "finite (dom vm)" unfolding sym_vmap_wf_def by simp
  have wf_sym: "wf_state (sem_sym_vmap id vm) (table_of_laws L laws)"
    by (rule wf_state_sem_sym_vmap[OF wfl wfv])
  from re have wf1: "wf_state (restrict_env (dom vm) \<eta>) \<Sigma>"
    and wf2: "wf_state (restrict_env (dom vm) (sem_sym_vmap id vm)) (table_of_laws L laws)"
    and eq_base: "(restrict_env (dom vm) \<eta>, \<Sigma>) \<approx> (restrict_env (dom vm) (sem_sym_vmap id vm), table_of_laws L laws)"
    unfolding region_equiv_def by simp_all
  have r_self: "restrict_env (dom vm) (sem_sym_vmap id vm) = sem_sym_vmap id vm"
    by (intro ext) (auto simp: restrict_env_def sem_sym_vmap_def)
  from eq_base wf2 r_self have eq_base': "(restrict_env (dom vm) \<eta>, \<Sigma>) \<approx> (sem_sym_vmap id vm, table_of_laws L laws)"
    by simp
  have lift_stmt:
    "\<And>vm' laws' \<eta>1' \<Sigma>1'.
       length laws \<le> length laws' \<Longrightarrow> sym_vmap_wf (length laws') vm' \<Longrightarrow>
       stmt_read_vars (interp_stmt L st) \<subseteq> dom vm \<Longrightarrow>
       dom vm' = dom vm \<union> (case interp_stmt L st of SAssign x _ \<Rightarrow> {x} | SUpdate x _ _ \<Rightarrow> {x} | SExpr _ \<Rightarrow> {}) \<Longrightarrow>
       denote_s (sem_sym_vmap id vm) (table_of_laws L laws) (interp_stmt L st) = Some (\<eta>1', \<Sigma>1') \<Longrightarrow>
       wf_state \<eta>1' \<Sigma>1' \<and> (\<eta>1', \<Sigma>1') \<approx> (sem_sym_vmap id vm', table_of_laws L laws') \<Longrightarrow>
       length laws \<le> length laws' \<and> sym_vmap_wf (length laws') vm' \<and>
       (\<exists>\<eta>' \<Sigma>'. denote_s \<eta> \<Sigma> (interp_stmt L st) = Some (\<eta>', \<Sigma>') \<and>
                region_equiv (dom vm') (\<eta>', \<Sigma>') (sem_sym_vmap id vm', table_of_laws L laws'))"
  proof -
    fix vm' laws' \<eta>1' \<Sigma>1'
    assume ll: "length laws \<le> length laws'" and wfv': "sym_vmap_wf (length laws') vm'"
      and rvars: "stmt_read_vars (interp_stmt L st) \<subseteq> dom vm"
      and dvm': "dom vm' = dom vm \<union> (case interp_stmt L st of SAssign x _ \<Rightarrow> {x} | SUpdate x _ _ \<Rightarrow> {x} | SExpr _ \<Rightarrow> {})"
      and ds1: "denote_s (sem_sym_vmap id vm) (table_of_laws L laws) (interp_stmt L st) = Some (\<eta>1', \<Sigma>1')"
      and eq1': "wf_state \<eta>1' \<Sigma>1' \<and> (\<eta>1', \<Sigma>1') \<approx> (sem_sym_vmap id vm', table_of_laws L laws')"
    from A4_stmt_abstraction(1)[OF wf1 wf_sym eq_base', of "interp_stmt L st"] ds1
    obtain \<eta>0' \<Sigma>0' where ds0: "denote_s (restrict_env (dom vm) \<eta>) \<Sigma> (interp_stmt L st) = Some (\<eta>0', \<Sigma>0')" by auto
    from ds0 denote_s_restrict_env[OF rvars, of \<eta> \<Sigma>] obtain \<eta>' \<Sigma>' where
      ds: "denote_s \<eta> \<Sigma> (interp_stmt L st) = Some (\<eta>', \<Sigma>')" and
      eta0': "\<eta>0' = restrict_env (dom vm') \<eta>'" and sig0': "\<Sigma>0' = \<Sigma>'"
      using dvm' by (cases "denote_s \<eta> \<Sigma> (interp_stmt L st)") auto
    from A4_stmt_abstraction(2)[OF wf1 wf_sym eq_base' ds0 ds1]
    have eq01: "(\<eta>0', \<Sigma>0') \<approx> (\<eta>1', \<Sigma>1')" and wf0': "wf_state \<eta>0' \<Sigma>0'" by blast+
    have r_self': "restrict_env (dom vm') (sem_sym_vmap id vm') = sem_sym_vmap id vm'"
      by (intro ext) (auto simp: restrict_env_def sem_sym_vmap_def)
    from wf0' eta0' sig0' eq01 eq1' wf_state_sem_sym_vmap[OF wfl wfv'] r_self'
    have "region_equiv (dom vm') (\<eta>', \<Sigma>') (sem_sym_vmap id vm', table_of_laws L laws')"
      unfolding region_equiv_def by (simp add: obs_equiv_def)
    with ll wfv' ds show "length laws \<le> length laws' \<and> sym_vmap_wf (length laws') vm' \<and>
                          (\<exists>\<eta>' \<Sigma>'. denote_s \<eta> \<Sigma> (interp_stmt L st) = Some (\<eta>', \<Sigma>') \<and>
                                   region_equiv (dom vm') (\<eta>', \<Sigma>') (sem_sym_vmap id vm', table_of_laws L laws'))"
      by blast
  qed
  show ?thesis
  proof (cases st)
    case (ASAssign x e)
    with st_ok obtain \<tau> sv where
      re: "sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws')" and
      vm'_eq: "vm' = vm(x \<mapsto> (\<tau>, sv))"
      by (auto split: option.splits prod.splits)
    from sym_eval_ast_expr_sound[OF wfl wfv re] obtain v \<Sigma>1' where
      ll: "length laws \<le> length laws'" and
      tsv: "sym_val_has_type (length laws') sv \<tau>" and
      de: "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L e) = Some (v, \<Sigma>1')" and
      all_\<zeta>: "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>1') \<approx>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>1' \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
      by blast
    from vm'_eq fin_vm wfv ll tsv
    have wfv': "sym_vmap_wf (length laws') vm'"
      by (auto simp: sym_vmap_wf_def intro: sym_val_has_type_mono[OF _ ll])
    have sem_vm': "sem_sym_vmap id vm' = (sem_sym_vmap id vm)(x \<mapsto> sem_sym_val id sv)"
      using vm'_eq by (intro ext) (auto simp: sem_sym_vmap_def fun_upd_def)
    from ASAssign de
    have ds1: "denote_s (sem_sym_vmap id vm) (table_of_laws L laws) (interp_stmt L st) =
               Some ((sem_sym_vmap id vm)(x \<mapsto> v), \<Sigma>1')" by simp
    have rvars: "stmt_read_vars (interp_stmt L st) \<subseteq> dom vm"
      using ASAssign sym_eval_ast_expr_names[OF re, of L] by simp
    have dvm': "dom vm' = dom vm \<union> {x}" using vm'_eq by auto
    have nev: "v \<noteq> VVec []"
    proof -
      from ex_fresh_vname[OF fin_vm] obtain \<zeta> where zn: "\<zeta> \<notin> dom vm" by blast
      from all_\<zeta>[rule_format, OF zn]
      have "wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>1'" by blast
      then show ?thesis by (auto simp: wf_state_def dest!: spec[where x=\<zeta>])
    qed
    have all_\<zeta>': "\<forall>\<zeta>. \<zeta> \<notin> dom (sem_sym_vmap id vm) \<longrightarrow>
            ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>1') \<approx>
            ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
            wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>1' \<and>
            wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
      using all_\<zeta> by simp
    from obs_equiv_fresh_to_x[OF _ all_\<zeta>' nev, of x] fin_vm sem_vm'
    have eq1': "wf_state ((sem_sym_vmap id vm)(x \<mapsto> v)) \<Sigma>1' \<and>
                ((sem_sym_vmap id vm)(x \<mapsto> v), \<Sigma>1') \<approx> (sem_sym_vmap id vm', table_of_laws L laws')"
      by auto
    from lift_stmt[OF ll wfv' rvars _ ds1 eq1'] ASAssign dvm' show ?thesis by simp
  next
    case (ASUpdate x bop e)
    with st_ok obtain \<tau>x svx \<tau>e sve laws1 \<tau>' sv' where
      vx: "vm x = Some (\<tau>x, svx)" and
      re: "sym_eval_ast_expr vm laws e = Some (\<tau>e, sve, laws1)" and
      sop: "sym_op_val \<tau>x svx bop \<tau>e sve = Some (\<tau>', sv')" and
      vm'_eq: "vm' = vm(x \<mapsto> (\<tau>', sv'))" and l1_eq: "laws' = laws1"
      by (auto split: option.splits prod.splits if_splits)
    from vx wfv have tsx: "sym_val_has_type (length laws) svx \<tau>x" unfolding sym_vmap_wf_def by blast
    from sym_eval_ast_expr_sound[OF wfl wfv re] l1_eq obtain ve \<Sigma>1' where
      ll: "length laws \<le> length laws'" and tse: "sym_val_has_type (length laws') sve \<tau>e" and
      de: "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L e) = Some (ve, \<Sigma>1')" and
      all_\<zeta>: "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ve), \<Sigma>1') \<approx>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sve), table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ve)) \<Sigma>1' \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sve)) (table_of_laws L laws')"
      by blast
    from tsx ll have tsx': "sym_val_has_type (length laws') svx \<tau>x"
      using sym_val_has_type_mono by blast
    from sym_op_val_sound[OF sop tsx' tse, of id]
    have ts': "sym_val_has_type (length laws') sv' \<tau>'"
      and opv2: "op_val (sem_sym_val id svx) bop (sem_sym_val id sve) = Some (sem_sym_val id sv')"
      by blast+
    from vm'_eq fin_vm wfv ll ts'
    have wfv': "sym_vmap_wf (length laws') vm'"
      by (auto simp: sym_vmap_wf_def intro: sym_val_has_type_mono[OF _ ll])
    have sem_vm': "sem_sym_vmap id vm' = (sem_sym_vmap id vm)(x \<mapsto> sem_sym_val id sv')"
      using vm'_eq by (intro ext) (auto simp: sem_sym_vmap_def fun_upd_def)
    have step_upd:
      "\<exists>u. op_val (sem_sym_val id svx) bop ve = Some u \<and>
           (\<forall>\<zeta>'. \<zeta>' \<notin> insert \<zeta> (dom vm) \<longrightarrow>
                 ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> u), \<Sigma>1') \<approx>
                 ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> sem_sym_val id sv'), table_of_laws L laws') \<and>
                 wf_state ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> u)) \<Sigma>1' \<and>
                 wf_state ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> sem_sym_val id sv')) (table_of_laws L laws'))"
      if zn: "\<zeta> \<notin> dom vm" and zx: "\<zeta> \<noteq> x" for \<zeta>
    proof -
      from all_\<zeta>[rule_format, OF zn]
      have eq_e: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> ve), \<Sigma>1') \<approx>
                  ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sve), table_of_laws L laws')"
        and wfa1: "wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ve)) \<Sigma>1'"
        and wfa2: "wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sve)) (table_of_laws L laws')"
        by blast+
      have h1x: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> ve)) x = Some (sem_sym_val id svx)"
        and h2x: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sve)) x = Some (sem_sym_val id svx)"
        using vx zx by (simp_all add: sem_sym_vmap_def)
      have h1z: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> ve)) \<zeta> = Some ve"
        and h2z: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sve)) \<zeta> = Some (sem_sym_val id sve)"
        by simp_all
      from fin_vm have "finite (insert \<zeta> (dom vm))" by simp
      from ex_fresh_vname[OF this] obtain \<zeta>0 where z0n: "\<zeta>0 \<notin> dom ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ve))" by auto
      from A3_op_val_computing(1)[OF wfa1 wfa2 eq_e h1x h2x h1z h2z z0n, of bop] opv2
      obtain u where opv1: "op_val (sem_sym_val id svx) bop ve = Some u" by auto
      have all_sub: "((sem_sym_vmap id vm)(\<zeta>' \<mapsto> u), \<Sigma>1') \<approx>
                     ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> sem_sym_val id sv'), table_of_laws L laws') \<and>
                     wf_state ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> u)) \<Sigma>1' \<and>
                     wf_state ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> sem_sym_val id sv')) (table_of_laws L laws')"
        if z'n: "\<zeta>' \<notin> insert \<zeta> (dom vm)" for \<zeta>'
      proof -
        from z'n have z'n1: "\<zeta>' \<notin> dom ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ve))" by simp
        from A3_op_val_computing(2)[OF wfa1 wfa2 eq_e h1x h2x h1z h2z z'n1 opv1 opv2]
        have eq_c: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> ve, \<zeta>' \<mapsto> u), \<Sigma>1') \<approx>
                    ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sve, \<zeta>' \<mapsto> sem_sym_val id sv'), table_of_laws L laws')"
          and wf1_c: "wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> ve, \<zeta>' \<mapsto> u)) \<Sigma>1'"
          and wf2_c: "wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sve, \<zeta>' \<mapsto> sem_sym_val id sv')) (table_of_laws L laws')"
          by blast+
        have vm_z: "vm \<zeta> = None" using zn by (cases "vm \<zeta>") auto
        have u1: "(((sem_sym_vmap id vm)(\<zeta> \<mapsto> ve, \<zeta>' \<mapsto> u))(\<zeta> := None)) = (sem_sym_vmap id vm)(\<zeta>' \<mapsto> u)"
          and u2: "(((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sve, \<zeta>' \<mapsto> sem_sym_val id sv'))(\<zeta> := None)) =
                   (sem_sym_vmap id vm)(\<zeta>' \<mapsto> sem_sym_val id sv')"
          using vm_z z'n by (intro ext; auto simp: fun_upd_def sem_sym_vmap_def)+
        from A2_forgetting[OF wf1_c wf2_c eq_c, of \<zeta>, unfolded u1 u2]
        show ?thesis .
      qed
      from opv1 all_sub show ?thesis by blast
    qed
    from fin_vm have "finite (insert x (dom vm))" by simp
    from ex_fresh_vname[OF this] obtain \<zeta>0 where z0n: "\<zeta>0 \<notin> dom vm" and z0x: "\<zeta>0 \<noteq> x" by auto
    from step_upd[OF z0n z0x] obtain u where
      opv1: "op_val (sem_sym_val id svx) bop ve = Some u" and
      sub0: "\<forall>\<zeta>'. \<zeta>' \<notin> insert \<zeta>0 (dom vm) \<longrightarrow> wf_state ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> u)) \<Sigma>1'"
      by blast
    have all_\<zeta>': "\<forall>\<zeta>'. \<zeta>' \<notin> dom (sem_sym_vmap id vm) \<longrightarrow>
            ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> u), \<Sigma>1') \<approx>
            ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> sem_sym_val id sv'), table_of_laws L laws') \<and>
            wf_state ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> u)) \<Sigma>1' \<and>
            wf_state ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> sem_sym_val id sv')) (table_of_laws L laws')"
    proof (intro allI impI)
      fix \<zeta>' assume z'n: "\<zeta>' \<notin> dom (sem_sym_vmap id vm)"
      from fin_vm have "finite ({x, \<zeta>'} \<union> dom vm)" by simp
      from ex_fresh_vname[OF this] obtain \<zeta> where zn: "\<zeta> \<notin> dom vm" and zx: "\<zeta> \<noteq> x" and zz': "\<zeta> \<noteq> \<zeta>'" by auto
      from step_upd[OF zn zx] obtain u' where
        opv1': "op_val (sem_sym_val id svx) bop ve = Some u'" and
        all_sub: "\<forall>\<zeta>'. \<zeta>' \<notin> insert \<zeta> (dom vm) \<longrightarrow>
                    ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> u'), \<Sigma>1') \<approx>
                    ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> sem_sym_val id sv'), table_of_laws L laws') \<and>
                    wf_state ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> u')) \<Sigma>1' \<and>
                    wf_state ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> sem_sym_val id sv')) (table_of_laws L laws')"
        by blast
      from opv1 opv1' have "u' = u" by simp
      with all_sub[rule_format, of \<zeta>'] z'n zz' show "((sem_sym_vmap id vm)(\<zeta>' \<mapsto> u), \<Sigma>1') \<approx>
            ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> sem_sym_val id sv'), table_of_laws L laws') \<and>
            wf_state ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> u)) \<Sigma>1' \<and>
            wf_state ((sem_sym_vmap id vm)(\<zeta>' \<mapsto> sem_sym_val id sv')) (table_of_laws L laws')" by simp
    qed
    have nev: "u \<noteq> VVec []"
    proof -
      from fin_vm have "finite (insert \<zeta>0 (dom vm))" by simp
      from ex_fresh_vname[OF this] obtain \<zeta>' where z'n: "\<zeta>' \<notin> insert \<zeta>0 (dom vm)" by auto
      from sub0[rule_format, OF z'n]
      show ?thesis by (auto simp: wf_state_def dest!: spec[where x=\<zeta>'])
    qed
    from obs_equiv_fresh_to_x[OF _ all_\<zeta>' nev, of x] fin_vm sem_vm'
    have eq1': "wf_state ((sem_sym_vmap id vm)(x \<mapsto> u)) \<Sigma>1' \<and>
                ((sem_sym_vmap id vm)(x \<mapsto> u), \<Sigma>1') \<approx> (sem_sym_vmap id vm', table_of_laws L laws')"
      by auto
    from ASUpdate vx de opv1
    have ds1: "denote_s (sem_sym_vmap id vm) (table_of_laws L laws) (interp_stmt L st) =
               Some ((sem_sym_vmap id vm)(x \<mapsto> u), \<Sigma>1')"
      by (simp add: sem_sym_vmap_def)
    have rvars: "stmt_read_vars (interp_stmt L st) \<subseteq> dom vm"
      using ASUpdate vx sym_eval_ast_expr_names[OF re, of L] by auto
    have dvm': "dom vm' = dom vm \<union> {x}" using vm'_eq vx by auto
    from lift_stmt[OF ll wfv' rvars _ ds1 eq1'] ASUpdate dvm' show ?thesis by simp
  next
    case (ASExpr e)
    with st_ok obtain \<tau> sv where
      re: "sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws')" and vm'_eq: "vm' = vm"
      by (cases "sym_eval_ast_expr vm laws e") auto
    from sym_eval_ast_expr_sound[OF wfl wfv re] obtain v \<Sigma>1' where
      ll: "length laws \<le> length laws'" and
      de: "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L e) = Some (v, \<Sigma>1')" and
      all_\<zeta>: "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>1') \<approx>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws') \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>1' \<and>
               wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
      by blast
    from vm'_eq wfv ll have wfv': "sym_vmap_wf (length laws') vm'"
      unfolding sym_vmap_wf_def using sym_val_has_type_mono by blast
    from ASExpr de vm'_eq
    have ds1': "denote_s (sem_sym_vmap id vm) (table_of_laws L laws) (interp_stmt L st) =
                Some (sem_sym_vmap id vm', \<Sigma>1')"
      by simp
    have rvars: "stmt_read_vars (interp_stmt L st) \<subseteq> dom vm"
      using ASExpr sym_eval_ast_expr_names[OF re, of L] by simp
    have dvm': "dom vm' = dom vm \<union> {}" using vm'_eq by simp
    from ex_fresh_vname[OF fin_vm] obtain \<zeta> where zn: "\<zeta> \<notin> dom vm" by blast
    from all_\<zeta>[rule_format, OF zn]
    have eqz: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>1') \<approx>
               ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv), table_of_laws L laws')"
      and wf1z: "wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>1'"
      and wf2z: "wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv)) (table_of_laws L laws')"
      by blast+
    have vm_z: "vm \<zeta> = None" using zn by (cases "vm \<zeta>") auto
    have u1: "(((sem_sym_vmap id vm)(\<zeta> \<mapsto> v))(\<zeta> := None)) = sem_sym_vmap id vm'"
      and u2: "(((sem_sym_vmap id vm)(\<zeta> \<mapsto> sem_sym_val id sv))(\<zeta> := None)) = sem_sym_vmap id vm'"
      using vm_z vm'_eq by (intro ext; auto simp: fun_upd_def sem_sym_vmap_def)+
    from A2_forgetting[OF wf1z wf2z eqz, of \<zeta>, unfolded u1 u2]
    have eq1': "wf_state (sem_sym_vmap id vm') \<Sigma>1' \<and>
                (sem_sym_vmap id vm', \<Sigma>1') \<approx> (sem_sym_vmap id vm', table_of_laws L laws')"
      by blast
    from lift_stmt[OF ll wfv' rvars _ ds1' eq1'] ASExpr dvm' show ?thesis by simp
  qed
qed

lemma sym_eval_ast_list_sound:
  assumes wfl: "wf_law_env L"
  shows "sym_vmap_wf (length laws) vm \<Longrightarrow>
         region_equiv (dom vm) (\<eta>, \<Sigma>) (sem_sym_vmap id vm, table_of_laws L laws) \<Longrightarrow>
         sym_eval_ast_stmts vm laws ss = Some (vm', laws') \<Longrightarrow>
         sym_eval_ast_expr vm' laws' ret = Some (TScalar \<alpha>, SymScalar s, laws'') \<Longrightarrow>
         sym_leaves s \<subseteq> {..<length laws''} \<and>
         denote_p \<eta> \<Sigma> (interp_prog_list L ss ret) =
           Some (out_law (table_of_laws L laws'') (sem_sym_scalar id s))"
proof (induction ss arbitrary: vm laws \<eta> \<Sigma>)
  case Nil
  then have vm'_eq: "vm' = vm" and l'_eq: "laws' = laws" by simp_all
  have wfv': "sym_vmap_wf (length laws) vm" using Nil.prems(1) .
  have re: "region_equiv (dom vm) (\<eta>, \<Sigma>) (sem_sym_vmap id vm, table_of_laws L laws)"
    using Nil.prems(2) .
  have ret_ok: "sym_eval_ast_expr vm laws ret = Some (TScalar \<alpha>, SymScalar s, laws'')"
    using Nil.prems(4) vm'_eq l'_eq by simp
  from sym_eval_ast_expr_sound[OF wfl wfv' ret_ok] obtain v \<Sigma>1'' where
    ts_v: "sym_val_has_type (length laws'') (SymScalar s) (TScalar \<alpha>)" and
    de1: "denote_e (sem_sym_vmap id vm) (table_of_laws L laws) (interp_expr L ret) = Some (v, \<Sigma>1'')" and
    all_\<zeta>: "\<forall>\<zeta>. \<zeta> \<notin> dom vm \<longrightarrow>
             ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>1'') \<approx>
             ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar id s)), table_of_laws L laws'') \<and>
             wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>1'' \<and>
             wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar id s))) (table_of_laws L laws'')"
    by auto
  from ts_v have ts: "sym_scalar_has_type (length laws'') s \<alpha>" by simp
  from ts have sub_s: "sym_leaves s \<subseteq> {..<length laws''}"
    by (cases \<alpha>) (auto simp: sym_has_leaf_iff)
  from wfv' have fin_vm: "finite (dom vm)" unfolding sym_vmap_wf_def by simp
  from ex_fresh_vname[OF fin_vm] obtain \<zeta> where zn: "\<zeta> \<notin> dom vm" by blast
  from all_\<zeta>[rule_format, OF zn]
  have eq_\<zeta>: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> v), \<Sigma>1'') \<approx>
              ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar id s)), table_of_laws L laws'')"
    and wf1_\<zeta>: "wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<Sigma>1''"
    and wf2_\<zeta>: "wf_state ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar id s))) (table_of_laws L laws'')"
    by blast+
  from eq_\<zeta> have "sh ((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<zeta> = sh ((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar id s))) \<zeta>"
    by (simp add: obs_equiv_def obs_def)
  then have shv: "shape_val v = shape_val (VScalar (sem_sym_scalar id s))" by (simp add: sh_def)
  then obtain a where v_eq: "v = VScalar a" and sha: "shape_scalar a = shape_scalar (sem_sym_scalar id s)"
    by (cases v) simp_all
  have out_eq: "out_law \<Sigma>1'' a = out_law (table_of_laws L laws'') (sem_sym_scalar id s)"
  proof (cases a)
    case (SReal r)
    with sha have "sem_sym_scalar id s = SReal r" by (cases "sem_sym_scalar id s") simp_all
    with SReal show ?thesis by simp
  next
    case (SRV X1)
    with sha obtain X2 where s2e: "sem_sym_scalar id s = SRV X2" by (cases "sem_sym_scalar id s") simp_all
    have h1: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> v)) \<zeta> = Some (VScalar (SRV X1))" using v_eq SRV by simp
    have h2: "((sem_sym_vmap id vm)(\<zeta> \<mapsto> VScalar (sem_sym_scalar id s))) \<zeta> = Some (VScalar (SRV X2))"
      using s2e by simp
    from out_law_eq_of_obs_equiv[OF wf1_\<zeta> wf2_\<zeta> eq_\<zeta> h1 h2] SRV s2e show ?thesis by simp
  qed
  from re have wf1: "wf_state (restrict_env (dom vm) \<eta>) \<Sigma>"
    and wf2: "wf_state (restrict_env (dom vm) (sem_sym_vmap id vm)) (table_of_laws L laws)"
    and eq: "(restrict_env (dom vm) \<eta>, \<Sigma>) \<approx> (restrict_env (dom vm) (sem_sym_vmap id vm), table_of_laws L laws)"
    unfolding region_equiv_def by simp_all
  have r_self: "restrict_env (dom vm) (sem_sym_vmap id vm) = sem_sym_vmap id vm"
    by (intro ext) (auto simp: restrict_env_def sem_sym_vmap_def)
  from de1 v_eq out_eq
  have dp1: "denote_p (restrict_env (dom vm) (sem_sym_vmap id vm)) (table_of_laws L laws) (PReturn (interp_expr L ret)) =
             Some (out_law (table_of_laws L laws'') (sem_sym_scalar id s))"
    by (simp add: r_self)
  from A4_prog_abstraction[OF wf1 wf2 eq, of "PReturn (interp_expr L ret)"] dp1
  have dp0: "denote_p (restrict_env (dom vm) \<eta>) \<Sigma> (PReturn (interp_expr L ret)) =
             Some (out_law (table_of_laws L laws'') (sem_sym_scalar id s))"
    by simp
  have rvars: "prog_vars (PReturn (interp_expr L ret)) \<subseteq> dom vm"
    using sym_eval_ast_expr_names[OF ret_ok, of L] by simp
  from dp0[unfolded denote_p_restrict_env[OF rvars, of \<eta> \<Sigma>]] sub_s
  show ?case by (simp add: id_def)
next
  case (Cons st ss)
  from Cons.prems(3) obtain vm1 laws1 where
    st_ok: "sym_eval_ast_stmt vm laws st = Some (vm1, laws1)" and
    rest: "sym_eval_ast_stmts vm1 laws1 ss = Some (vm', laws')"
    by (auto split: option.splits prod.splits)
  from sym_eval_ast_stmt_sound[OF wfl Cons.prems(1,2) st_ok]
  obtain \<eta>1 \<Sigma>1 where
    wfv1: "sym_vmap_wf (length laws1) vm1" and
    ds: "denote_s \<eta> \<Sigma> (interp_stmt L st) = Some (\<eta>1, \<Sigma>1)" and
    re1: "region_equiv (dom vm1) (\<eta>1, \<Sigma>1) (sem_sym_vmap id vm1, table_of_laws L laws1)"
    by blast
  from Cons.IH[OF wfv1 re1 rest Cons.prems(4)] ds
  show ?case by simp
qed

theorem sym_eval_ast_sound:
  assumes wfl: "wf_law_env L"
    and ast_ok: "sym_eval_ast p = Some (s, laws)"
  shows "sym_leaves s \<subseteq> {..<length laws} \<and>
         denote_p Map.empty Map.empty (interp_prog L p) =
           Some (out_law (table_of_laws L laws) (sem_sym_scalar id s))"
proof -
  obtain ss ret where p_eq: "p = AProg ss ret" by (cases p) auto
  with ast_ok obtain vm laws0 \<alpha> where
    stmts_ok: "sym_eval_ast_stmts Map.empty [] ss = Some (vm, laws0)" and
    ret_ok: "sym_eval_ast_expr vm laws0 ret = Some (TScalar \<alpha>, SymScalar s, laws)"
    by (auto simp: sym_eval_ast_def split: option.splits prod.splits ty.splits sym_val.splits)
  have wf0: "sym_vmap_wf (length ([]::string list)) Map.empty"
    by (simp add: sym_vmap_wf_def)
  have r1: "restrict_env {} Map.empty = Map.empty"
    and r2: "restrict_env {} (sem_sym_vmap id Map.empty) = Map.empty"
    and t0: "table_of_laws L [] = Map.empty"
    by (intro ext; auto simp: restrict_env_def sem_sym_vmap_def table_of_laws_def)+
  have re0: "region_equiv (dom (Map.empty::sym_vmap)) (Map.empty, Map.empty) (sem_sym_vmap id Map.empty, table_of_laws L [])"
    unfolding region_equiv_def using r1 r2 t0
    by (simp add: obs_equiv_def wf_state_def wf_table_def)
  from sym_eval_ast_list_sound[OF wfl wf0 re0 stmts_ok ret_ok] p_eq
  show ?thesis by (simp add: interp_prog_def)
qed

section \<open>Symbolic Value-Dist IR Evaluator and Soundness\<close>

type_synonym sym_slot_env = "ssa \<Rightarrow> (ty \<times> sym_val option) option"
type_synonym sym_ir_state = "sym_vmap \<times> sym_slot_env \<times> string list"

fun sym_lookup_scalars :: "sym_vmap \<Rightarrow> ssa list \<Rightarrow> (scalar_ty list \<times> sym_scalar list) option" where
  "sym_lookup_scalars _ [] = Some ([], [])"
| "sym_lookup_scalars ssa (x # xs) =
    (case ssa x of
       Some (TScalar \<alpha>, SymScalar s) \<Rightarrow>
         map_option (\<lambda>(\<alpha>s, ss). (\<alpha> # \<alpha>s, s # ss)) (sym_lookup_scalars ssa xs)
     | _ \<Rightarrow> None)"

definition sym_eval_ir_op :: "sym_ir_state \<Rightarrow> ir_op \<Rightarrow> sym_ir_state option" where
  "sym_eval_ir_op st op = (let (ssa, slots, laws) = st in
    case op of
      IRAlloca slot \<tau> \<Rightarrow>
        if slot \<notin> dom ssa \<and> slot \<notin> dom slots \<and> wf_ty \<tau>
        then Some (ssa, slots(slot \<mapsto> (\<tau>, None)), laws)
        else None
    | IRStore v_ssa slot \<Rightarrow>
        (case (ssa v_ssa, slots slot) of
           (Some (\<tau>v, sv), Some (\<tau>, _)) \<Rightarrow>
             if \<tau>v = \<tau>
             then Some (ssa, slots(slot \<mapsto> (\<tau>, Some sv)), laws)
             else None
         | _ \<Rightarrow> None)
    | IRLoad dst slot \<tau> \<Rightarrow>
        if dst \<notin> dom ssa \<and> dst \<notin> dom slots
        then (case slots slot of
                Some (\<tau>', Some sv) \<Rightarrow>
                  if \<tau>' = \<tau>
                  then Some (ssa(dst \<mapsto> (\<tau>, sv)), slots, laws)
                  else None
              | _ \<Rightarrow> None)
        else None
    | IRConst dst r \<Rightarrow>
        if dst \<notin> dom ssa \<and> dst \<notin> dom slots
        then Some (ssa(dst \<mapsto> (TScalar TReal, SymScalar (SymRat r))), slots, laws)
        else None
    | IRDist dst k \<Rightarrow>
        if dst \<notin> dom ssa \<and> dst \<notin> dom slots
        then Some (ssa(dst \<mapsto> (TScalar TDist, SymScalar (SymLeaf (length laws)))), slots, laws @ [k])
        else None
    | IROp dst bop lhs rhs res_\<tau> \<Rightarrow>
        if dst \<notin> dom ssa \<and> dst \<notin> dom slots
        then (case (ssa lhs, ssa rhs) of
                (Some (\<tau>1, sv1), Some (\<tau>2, sv2)) \<Rightarrow>
                  if \<not> (bop = Mul \<and> \<not> is_scalar_ty \<tau>1 \<and> \<not> is_scalar_ty \<tau>2)
                  then (case sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 of
                          Some (\<tau>', sv') \<Rightarrow>
                            if \<tau>' = res_\<tau>
                            then Some (ssa(dst \<mapsto> (res_\<tau>, sv')), slots, laws)
                            else None
                        | None \<Rightarrow> None)
                  else None
              | _ \<Rightarrow> None)
        else None
    | IRDot dst lhs rhs res_\<tau> \<Rightarrow>
        if dst \<notin> dom ssa \<and> dst \<notin> dom slots
        then (case (ssa lhs, ssa rhs) of
                (Some (TVec \<alpha>s, SymVec vs), Some (TVec \<beta>s, SymVec ws)) \<Rightarrow>
                  (case sym_op_val (TVec \<alpha>s) (SymVec vs) Mul (TVec \<beta>s) (SymVec ws) of
                     Some (\<tau>', sv') \<Rightarrow>
                       if \<tau>' = res_\<tau>
                       then Some (ssa(dst \<mapsto> (res_\<tau>, sv')), slots, laws)
                       else None
                   | None \<Rightarrow> None)
              | _ \<Rightarrow> None)
        else None
    | IRVec dst elems res_\<tau> \<Rightarrow>
        if dst \<notin> dom ssa \<and> dst \<notin> dom slots \<and> elems \<noteq> []
        then (case sym_lookup_scalars ssa elems of
                Some (\<alpha>s, ss) \<Rightarrow>
                  if res_\<tau> = TVec \<alpha>s
                  then Some (ssa(dst \<mapsto> (res_\<tau>, SymVec ss)), slots, laws)
                  else None
              | None \<Rightarrow> None)
        else None
    | IRExtract dst v_ssa idx res_\<tau> \<Rightarrow>
        if dst \<notin> dom ssa \<and> dst \<notin> dom slots
        then (case ssa v_ssa of
                Some (TVec \<alpha>s, SymVec ss) \<Rightarrow>
                  if idx < length ss \<and> res_\<tau> = TScalar (\<alpha>s ! idx)
                  then Some (ssa(dst \<mapsto> (res_\<tau>, SymScalar (ss ! idx))), slots, laws)
                  else None
              | _ \<Rightarrow> None)
        else None
    | IRInstance dst src \<Rightarrow>
        if dst \<notin> dom ssa \<and> dst \<notin> dom slots
        then (case ssa src of
                Some (TScalar TDist, SymScalar s) \<Rightarrow>
                  let (s', laws') = sym_reprep_scalar s laws in
                  Some (ssa(dst \<mapsto> (TScalar TDist, SymScalar s')), slots, laws')
              | _ \<Rightarrow> None)
        else None)"

fun sym_eval_ir_ops :: "sym_ir_state \<Rightarrow> ir_op list \<Rightarrow> sym_ir_state option" where
  "sym_eval_ir_ops st [] = Some st"
| "sym_eval_ir_ops st (op # ops) =
    (case sym_eval_ir_op st op of
       None \<Rightarrow> None
     | Some st' \<Rightarrow> sym_eval_ir_ops st' ops)"

definition sym_eval_ir :: "ir_prog \<Rightarrow> (sym_scalar \<times> string list) option" where
  "sym_eval_ir ir = (case ir of IRProg ops ret_ssa ret_\<tau> \<Rightarrow>
    (case sym_eval_ir_ops (Map.empty, Map.empty, []) ops of
       None \<Rightarrow> None
     | Some (ssa, _, laws) \<Rightarrow>
         (case ssa ret_ssa of
            Some (\<tau>, SymScalar s) \<Rightarrow>
              if is_scalar_ty ret_\<tau> \<and> \<tau> = ret_\<tau>
              then Some (s, laws)
              else None
          | _ \<Rightarrow> None)))"

lemma obs_equiv_scalar_has_type:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 z = Some (VScalar a1)" and h2: "\<eta>2 z = Some (VScalar a2)"
    and st2: "scalar_has_type \<Sigma>2 a2 \<alpha>"
  shows "scalar_has_type \<Sigma>1 a1 \<alpha>"
proof -
  from eq have sh_eq: "sh \<eta>1 z = sh \<eta>2 z" by (simp add: obs_equiv_def obs_def)
  with h1 h2 have sha: "shape_scalar a1 = shape_scalar a2" by (simp add: sh_def)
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
  from eq have sh_eq: "sh \<eta>1 z = sh \<eta>2 z" by (simp add: obs_equiv_def obs_def)
  with h1 h2 have shv: "shape_val v1 = shape_val v2" by (simp add: sh_def)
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

lemma A2_extract_vec:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 z = Some (VVec vs1)" and h2: "\<eta>2 z = Some (VVec vs2)"
    and idx: "idx < length vs1" and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "(\<eta>1(\<zeta> \<mapsto> VScalar (vs1 ! idx)), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> VScalar (vs2 ! idx)), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VScalar (vs1 ! idx))) \<Sigma>1 \<and>
         wf_state (\<eta>2(\<zeta> \<mapsto> VScalar (vs2 ! idx))) \<Sigma>2"
proof -
  from eq have sh_eq: "sh \<eta>1 z = sh \<eta>2 z" by (simp add: obs_equiv_def obs_def)
  with h1 h2 have shv: "map shape_scalar vs1 = map shape_scalar vs2" by (simp add: sh_def)
  then have len_eq: "length vs1 = length vs2" by (rule map_eq_imp_length_eq)
  from shv idx len_eq have sha: "shape_scalar (vs1 ! idx) = shape_scalar (vs2 ! idx)"
    by (metis nth_map)
  show ?thesis
  proof (cases "vs1 ! idx")
    case (SReal r)
    with sha have "vs2 ! idx = SReal r" by (cases "vs2 ! idx") simp_all
    with SReal have ok: "\<forall>j \<in> val_rv_pos (VScalar (vs1 ! idx)).
        (\<lambda>_. r) \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
        (\<forall>\<omega>. at_val (val_at_pos (VScalar (vs1 ! idx)) j) \<omega> = (\<lambda>_. r) (env_rv_tuple \<eta>1 \<omega>)) \<and>
        (\<forall>\<omega>. at_val (val_at_pos (VScalar (vs2 ! idx)) j) \<omega> = (\<lambda>_. r) (env_rv_tuple \<eta>2 \<omega>))"
      by simp
    from A2_computing[OF wf1 wf2 eq nmem _ _ ok] sha SReal \<open>vs2 ! idx = SReal r\<close>
    show ?thesis by simp
  next
    case (SRV X)
    with sha obtain Y where y_eq: "vs2 ! idx = SRV Y" and ns2: "\<not> is_sreal (vs2 ! idx)"
      by (cases "vs2 ! idx") simp_all
    let ?h = "\<lambda>(_::nat) (y::pos \<Rightarrow> real_err). y (z, idx)"
    have q1: "(z, idx) \<in> rv_pos \<eta>1" using h1 idx SRV by (auto simp: rv_pos_def)
    have q2: "(z, idx) \<in> rv_pos \<eta>2" using h2 idx len_eq y_eq by (auto simp: rv_pos_def)
    have ok: "\<forall>j \<in> val_rv_pos (VScalar (vs1 ! idx)).
        ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
        (\<forall>\<omega>. at_val (val_at_pos (VScalar (vs1 ! idx)) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
        (\<forall>\<omega>. at_val (val_at_pos (VScalar (vs2 ! idx)) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
      using SRV y_eq h1 h2 q1 q2 measurable_component_singleton[OF q1]
      by (auto simp: env_rv_tuple_def)
    from A2_computing[OF wf1 wf2 eq nmem _ _ ok] sha SRV y_eq
    show ?thesis by simp
  qed
qed

definition vkey :: "ssa \<Rightarrow> vname" where "vkey x = CHR ''V'' # x"
definition skey :: "ssa \<Rightarrow> vname" where "skey x = CHR ''S'' # x"

lemma key_inj[simp]:
  "vkey x = vkey y \<longleftrightarrow> x = y"
  "skey x = skey y \<longleftrightarrow> x = y"
  "vkey x \<noteq> skey y"
  "skey y \<noteq> vkey x"
  by (auto simp: vkey_def skey_def)

definition lift_ir_env :: "ssa_env \<Rightarrow> slot_env \<Rightarrow> val_env" where
  "lift_ir_env ssa slots k =
     (case k of
        c # rest \<Rightarrow>
          if c = CHR ''V'' then ssa rest
          else if c = CHR ''S'' then (case slots rest of Some (_, Some v) \<Rightarrow> Some v | _ \<Rightarrow> None)
          else None
      | [] \<Rightarrow> None)"

definition lift_sym_ir :: "sym_vmap \<Rightarrow> sym_slot_env \<Rightarrow> sym_vmap" where
  "lift_sym_ir ssa slots k =
     (case k of
        c # rest \<Rightarrow>
          if c = CHR ''V'' then ssa rest
          else if c = CHR ''S'' then (case slots rest of Some (\<tau>, Some sv) \<Rightarrow> Some (\<tau>, sv) | _ \<Rightarrow> None)
          else None
      | [] \<Rightarrow> None)"

lemma lift_ir_simps[simp]:
  "lift_ir_env ssa slots (vkey x) = ssa x"
  "lift_ir_env ssa slots (skey slot) = (case slots slot of Some (_, Some v) \<Rightarrow> Some v | _ \<Rightarrow> None)"
  "lift_sym_ir ssa_s slots_s (vkey x) = ssa_s x"
  "lift_sym_ir ssa_s slots_s (skey slot) = (case slots_s slot of Some (\<tau>, Some sv) \<Rightarrow> Some (\<tau>, sv) | _ \<Rightarrow> None)"
  by (simp_all add: lift_ir_env_def lift_sym_ir_def vkey_def skey_def)

lemma lift_ir_upd[simp]:
  "lift_ir_env (ssa(x \<mapsto> v)) slots = (lift_ir_env ssa slots)(vkey x \<mapsto> v)"
  "lift_ir_env ssa (slots(slot \<mapsto> (\<tau>, Some v))) = (lift_ir_env ssa slots)(skey slot \<mapsto> v)"
  "slots slot = None \<Longrightarrow> lift_ir_env ssa (slots(slot \<mapsto> (\<tau>, None))) = lift_ir_env ssa slots"
  "lift_sym_ir (ssa_s(x \<mapsto> p)) slots_s = (lift_sym_ir ssa_s slots_s)(vkey x \<mapsto> p)"
  "lift_sym_ir ssa_s (slots_s(slot \<mapsto> (\<tau>, Some sv))) = (lift_sym_ir ssa_s slots_s)(skey slot \<mapsto> (\<tau>, sv))"
  "slots_s slot = None \<Longrightarrow> lift_sym_ir ssa_s (slots_s(slot \<mapsto> (\<tau>, None))) = lift_sym_ir ssa_s slots_s"
  by (intro ext; auto simp: lift_ir_env_def lift_sym_ir_def vkey_def skey_def split: list.splits if_splits)+

lemma vkey_dom_lift_ir[simp]:
  "vkey x \<in> dom (lift_ir_env ssa slots) \<longleftrightarrow> x \<in> dom ssa"
  "vkey x \<in> dom (lift_sym_ir ssa_s slots_s) \<longleftrightarrow> x \<in> dom ssa_s"
  by (auto simp: domIff)

lemma denote_e_list_vars:
  "denote_e_list \<eta> \<Sigma> (map (\<lambda>e. EVar (vkey e)) xs) =
   map_option (\<lambda>as. (as, \<Sigma>)) (lookup_scalars (\<lambda>k. \<eta> (vkey k)) xs)"
  by (induction xs) (auto split: option.splits val.splits)

lemma sym_lookup_scalars_sound:
  assumes "\<forall>x \<tau> sv. ssa_s x = Some (\<tau>, sv) \<longrightarrow> sym_val_has_type n sv \<tau>"
    and "sym_lookup_scalars ssa_s xs = Some (\<alpha>s, ss)"
  shows "length ss = length xs \<and> list_all2 (sym_scalar_has_type n) ss \<alpha>s \<and>
         lookup_scalars (sem_sym_vmap alloc ssa_s) xs = Some (map (sem_sym_scalar alloc) ss)"
  using assms(2)
proof (induction xs arbitrary: \<alpha>s ss)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  from Cons.prems obtain \<alpha> s \<alpha>s' ss' where
    hx: "ssa_s x = Some (TScalar \<alpha>, SymScalar s)" and
    rest: "sym_lookup_scalars ssa_s xs = Some (\<alpha>s', ss')" and
    eqs: "\<alpha>s = \<alpha> # \<alpha>s'" "ss = s # ss'"
    by (auto split: option.splits prod.splits ty.splits sym_val.splits)
  from assms(1) hx have ts: "sym_scalar_has_type n s \<alpha>" by fastforce
  from Cons.IH[OF rest] hx ts eqs show ?case by (simp add: sem_sym_vmap_def)
qed

definition ir_sym_wf :: "nat \<Rightarrow> sym_vmap \<Rightarrow> sym_slot_env \<Rightarrow> bool" where
  "ir_sym_wf n ssa_s slots_s \<longleftrightarrow>
     finite (dom ssa_s) \<and> finite (dom slots_s) \<and>
     (\<forall>x \<tau> sv. ssa_s x = Some (\<tau>, sv) \<longrightarrow> sym_val_has_type n sv \<tau>) \<and>
     (\<forall>slot \<tau> opt. slots_s slot = Some (\<tau>, opt) \<longrightarrow>
        wf_ty \<tau> \<and> (\<forall>sv. opt = Some sv \<longrightarrow> sym_val_has_type n sv \<tau>))"

lemma sym_vmap_wf_lift_sym_ir:
  assumes "ir_sym_wf n ssa_s slots_s"
  shows "sym_vmap_wf n (lift_sym_ir ssa_s slots_s)"
proof -
  have "dom (lift_sym_ir ssa_s slots_s) \<subseteq> vkey ` dom ssa_s \<union> skey ` dom slots_s"
  proof
    fix k assume "k \<in> dom (lift_sym_ir ssa_s slots_s)"
    then obtain p where kp: "lift_sym_ir ssa_s slots_s k = Some p" by blast
    show "k \<in> vkey ` dom ssa_s \<union> skey ` dom slots_s"
      using kp
      by (cases k rule: list.exhaust)
         (auto simp: lift_sym_ir_def vkey_def skey_def split: if_splits option.splits prod.splits)
  qed
  moreover from assms have "finite (vkey ` dom ssa_s \<union> skey ` dom slots_s)"
    by (simp add: ir_sym_wf_def)
  ultimately have fin: "finite (dom (lift_sym_ir ssa_s slots_s))" by (rule finite_subset)
  moreover have wt: "\<forall>k \<tau> sv. lift_sym_ir ssa_s slots_s k = Some (\<tau>, sv) \<longrightarrow> sym_val_has_type n sv \<tau>"
    using assms unfolding ir_sym_wf_def lift_sym_ir_def
    by (auto split: list.splits if_splits option.splits prod.splits)
  ultimately show ?thesis unfolding sym_vmap_wf_def by blast
qed

definition slots_compat :: "slot_env \<Rightarrow> sym_slot_env \<Rightarrow> bool" where
  "slots_compat slots slots_s \<longleftrightarrow>
     (\<forall>slot. case slots_s slot of
               None \<Rightarrow> slots slot = None
             | Some (\<tau>, opt) \<Rightarrow> (\<exists>vopt. slots slot = Some (\<tau>, vopt) \<and> (opt = None \<longleftrightarrow> vopt = None)))"

lemma slots_compat_dom:
  "slots_compat slots slots_s \<Longrightarrow> dom slots = dom slots_s"
  by (auto simp: slots_compat_def domIff split: option.splits prod.splits) (metis option.exhaust)

lemma slots_compat_upd_none:
  assumes "slots_compat slots slots_s"
  shows "slots_compat (slots(slot \<mapsto> (\<tau>, None))) (slots_s(slot \<mapsto> (\<tau>, None)))"
  unfolding slots_compat_def
proof (intro allI)
  fix s show "case (slots_s(slot \<mapsto> (\<tau>, None))) s of
                None \<Rightarrow> (slots(slot \<mapsto> (\<tau>, None))) s = None
              | Some (\<tau>', opt) \<Rightarrow> \<exists>vopt. (slots(slot \<mapsto> (\<tau>, None))) s = Some (\<tau>', vopt) \<and> (opt = None \<longleftrightarrow> vopt = None)"
    using assms[unfolded slots_compat_def, rule_format, of s]
    by (cases "s = slot"; cases "slots_s s") auto
qed

lemma slots_compat_upd_some:
  assumes "slots_compat slots slots_s"
  shows "slots_compat (slots(slot \<mapsto> (\<tau>, Some v))) (slots_s(slot \<mapsto> (\<tau>, Some sv)))"
  unfolding slots_compat_def
proof (intro allI)
  fix s show "case (slots_s(slot \<mapsto> (\<tau>, Some sv))) s of
                None \<Rightarrow> (slots(slot \<mapsto> (\<tau>, Some v))) s = None
              | Some (\<tau>', opt) \<Rightarrow> \<exists>vopt. (slots(slot \<mapsto> (\<tau>, Some v))) s = Some (\<tau>', vopt) \<and> (opt = None \<longleftrightarrow> vopt = None)"
    using assms[unfolded slots_compat_def, rule_format, of s]
    by (cases "s = slot"; cases "slots_s s") auto
qed

definition ir_state_equiv :: "law_env \<Rightarrow> ir_state \<Rightarrow> sym_ir_state \<Rightarrow> bool" where
  "ir_state_equiv L st st_s \<longleftrightarrow>
     (let (ssa, slots, \<Sigma>) = st; (ssa_s, slots_s, laws) = st_s in
      ir_sym_wf (length laws) ssa_s slots_s \<and>
      slots_compat slots slots_s \<and>
      wf_state (lift_ir_env ssa slots) \<Sigma> \<and>
      (lift_ir_env ssa slots, \<Sigma>) \<approx> (sem_sym_vmap id (lift_sym_ir ssa_s slots_s), table_of_laws L laws))"

lemma ir_state_equiv_dom_ssa:
  assumes "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
  shows "dom ssa = dom ssa_s"
proof -
  from assms have eq: "(lift_ir_env ssa slots, \<Sigma>) \<approx> (sem_sym_vmap id (lift_sym_ir ssa_s slots_s), table_of_laws L laws)"
    by (simp add: ir_state_equiv_def)
  then have sh_eq: "sh (lift_ir_env ssa slots) = sh (sem_sym_vmap id (lift_sym_ir ssa_s slots_s))"
    by (simp add: obs_equiv_def obs_def)
  from sh_eq_dom[OF sh_eq] have "dom (lift_ir_env ssa slots) = dom (lift_sym_ir ssa_s slots_s)" by simp
  then have "vkey x \<in> dom (lift_ir_env ssa slots) \<longleftrightarrow> vkey x \<in> dom (lift_sym_ir ssa_s slots_s)" for x by simp
  then show ?thesis by (auto simp: set_eq_iff)
qed

lemma ir_sym_wf_mono:
  assumes "ir_sym_wf n ssa_s slots_s" "n \<le> m"
  shows "ir_sym_wf m ssa_s slots_s"
  using assms sym_val_has_type_mono[OF _ assms(2)]
  by (auto simp: ir_sym_wf_def)

lemma sym_eval_ir_op_sound:
  assumes wfl: "wf_law_env L"
    and eq_st: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    and op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) op = Some (ssa_s', slots_s', laws')"
  shows "\<exists>ssa' slots' \<Sigma>'.
           denote_ir_op L (ssa, slots, \<Sigma>) op = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof -
  from eq_st have
    wfs: "ir_sym_wf (length laws) ssa_s slots_s" and
    sc: "slots_compat slots slots_s" and
    wf1: "wf_state (lift_ir_env ssa slots) \<Sigma>" and
    eq: "(lift_ir_env ssa slots, \<Sigma>) \<approx> (sem_sym_vmap id (lift_sym_ir ssa_s slots_s), table_of_laws L laws)"
    by (simp_all add: ir_state_equiv_def)
  have wfv_s: "sym_vmap_wf (length laws) (lift_sym_ir ssa_s slots_s)"
    by (rule sym_vmap_wf_lift_sym_ir[OF wfs])
  have wf2: "wf_state (sem_sym_vmap id (lift_sym_ir ssa_s slots_s)) (table_of_laws L laws)"
    by (rule wf_state_sem_sym_vmap[OF wfl wfv_s])
  have dssa: "dom ssa = dom ssa_s" by (rule ir_state_equiv_dom_ssa[OF eq_st])
  have dslots: "dom slots = dom slots_s" by (rule slots_compat_dom[OF sc])
  let ?\<eta>1 = "lift_ir_env ssa slots"
  let ?\<eta>2 = "sem_sym_vmap id (lift_sym_ir ssa_s slots_s)"
  let ?\<Sigma>2 = "table_of_laws L laws"
  show ?thesis
  proof (cases op)
    case (IRAlloca slot \<tau>)
    with op_ok have nmem: "slot \<notin> dom ssa_s" "slot \<notin> dom slots_s" and wt: "wf_ty \<tau>"
      and out: "ssa_s' = ssa_s" "slots_s' = slots_s(slot \<mapsto> (\<tau>, None))" "laws' = laws"
      by (auto simp: sym_eval_ir_op_def split: if_splits)
    from nmem dslots have sn1: "slots slot = None" and sn2: "slots_s slot = None"
      by (cases "slots slot"; cases "slots_s slot"; auto)+
    from IRAlloca nmem dssa dslots wt out sn1 sn2 wfs sc wf1 eq
    show ?thesis
      by (intro exI[of _ ssa] exI[of _ "slots(slot \<mapsto> (\<tau>, None))"] exI[of _ \<Sigma>])
         (auto simp: denote_ir_op_def ir_state_equiv_def ir_sym_wf_def slots_compat_upd_none)
  next
    case (IRStore v_ssa slot)
    with op_ok obtain \<tau> sv where
      vs_s: "ssa_s v_ssa = Some (\<tau>, sv)" and
      sl_s: "\<exists>opt. slots_s slot = Some (\<tau>, opt)" and
      out: "ssa_s' = ssa_s" "slots_s' = slots_s(slot \<mapsto> (\<tau>, Some sv))" "laws' = laws"
      by (auto simp: sym_eval_ir_op_def split: option.splits prod.splits if_splits)
    from sl_s obtain opt where sl_s': "slots_s slot = Some (\<tau>, opt)" by blast
    from sc[unfolded slots_compat_def, rule_format, of slot] sl_s' obtain vopt where sl_1: "slots slot = Some (\<tau>, vopt)"
      by auto
    from eq have sh_eq: "sh ?\<eta>1 = sh ?\<eta>2" by (simp add: obs_equiv_def obs_def)
    from vs_s have h2v: "?\<eta>2 (vkey v_ssa) = Some (sem_sym_val id sv)" by (simp add: sem_sym_vmap_def)
    from vs_s dssa obtain v where vs_1: "ssa v_ssa = Some v" by (auto simp: domIff)
    then have h1v: "?\<eta>1 (vkey v_ssa) = Some v" by simp
    from wfs vs_s have tsv: "sym_val_has_type (length laws) sv \<tau>" unfolding ir_sym_wf_def by blast
    from sym_val_has_type_val_has_type[OF tsv]
    have vt2: "val_has_type ?\<Sigma>2 (sem_sym_val id sv) \<tau>" .
    from obs_equiv_val_has_type[OF wf1 wf2 eq h1v h2v vt2]
    have vt1: "val_has_type \<Sigma> v \<tau>" .
    let ?stmt = "SAssign (skey slot) (EVar (vkey v_ssa))"
    from vs_1 h2v have
      ds1: "denote_s ?\<eta>1 \<Sigma> ?stmt = Some (?\<eta>1(skey slot \<mapsto> v), \<Sigma>)" and
      ds2: "denote_s ?\<eta>2 ?\<Sigma>2 ?stmt = Some (?\<eta>2(skey slot \<mapsto> sem_sym_val id sv), ?\<Sigma>2)"
      by simp_all
    from A4_stmt_abstraction(2)[OF wf1 wf2 eq ds1 ds2]
    have eq': "(?\<eta>1(skey slot \<mapsto> v), \<Sigma>) \<approx> (?\<eta>2(skey slot \<mapsto> sem_sym_val id sv), ?\<Sigma>2)"
      and wf1': "wf_state (?\<eta>1(skey slot \<mapsto> v)) \<Sigma>" by blast+
    have sem': "sem_sym_vmap id (lift_sym_ir ssa_s (slots_s(slot \<mapsto> (\<tau>, Some sv)))) = ?\<eta>2(skey slot \<mapsto> sem_sym_val id sv)"
      by (intro ext) (simp add: sem_sym_vmap_def)
    from wfs sl_s' tsv out have wfs': "ir_sym_wf (length laws') ssa_s' slots_s'"
      unfolding ir_sym_wf_def by auto
    from IRStore vs_1 sl_1 vt1 out wfs' slots_compat_upd_some[OF sc] wf1' eq' sem'
    show ?thesis
      by (intro exI[of _ ssa] exI[of _ "slots(slot \<mapsto> (\<tau>, Some v))"] exI[of _ \<Sigma>])
         (simp add: denote_ir_op_def ir_state_equiv_def)
  next
    case (IRLoad dst slot \<tau>)
    with op_ok obtain sv where
      nmem: "dst \<notin> dom ssa_s" "dst \<notin> dom slots_s" and
      sl_s: "slots_s slot = Some (\<tau>, Some sv)" and
      out: "ssa_s' = ssa_s(dst \<mapsto> (\<tau>, sv))" "slots_s' = slots_s" "laws' = laws"
      by (auto simp: sym_eval_ir_op_def split: if_splits option.splits prod.splits)
    from sc[unfolded slots_compat_def, rule_format, of slot] sl_s obtain v where sl_1: "slots slot = Some (\<tau>, Some v)"
      by auto
    then have h1s: "?\<eta>1 (skey slot) = Some v" by simp
    from sl_s have h2s: "?\<eta>2 (skey slot) = Some (sem_sym_val id sv)" by (simp add: sem_sym_vmap_def)
    from wfs sl_s have tsv: "sym_val_has_type (length laws) sv \<tau>" unfolding ir_sym_wf_def by blast
    from obs_equiv_val_has_type[OF wf1 wf2 eq h1s h2s sym_val_has_type_val_has_type[OF tsv]]
    have vt1: "val_has_type \<Sigma> v \<tau>" .
    let ?stmt = "SAssign (vkey dst) (EVar (skey slot))"
    from h1s h2s have
      ds1: "denote_s ?\<eta>1 \<Sigma> ?stmt = Some (?\<eta>1(vkey dst \<mapsto> v), \<Sigma>)" and
      ds2: "denote_s ?\<eta>2 ?\<Sigma>2 ?stmt = Some (?\<eta>2(vkey dst \<mapsto> sem_sym_val id sv), ?\<Sigma>2)"
      by simp_all
    from A4_stmt_abstraction(2)[OF wf1 wf2 eq ds1 ds2]
    have eq': "(?\<eta>1(vkey dst \<mapsto> v), \<Sigma>) \<approx> (?\<eta>2(vkey dst \<mapsto> sem_sym_val id sv), ?\<Sigma>2)"
      and wf1': "wf_state (?\<eta>1(vkey dst \<mapsto> v)) \<Sigma>" by blast+
    have sem': "sem_sym_vmap id (lift_sym_ir (ssa_s(dst \<mapsto> (\<tau>, sv))) slots_s) = ?\<eta>2(vkey dst \<mapsto> sem_sym_val id sv)"
      by (intro ext) (simp add: sem_sym_vmap_def)
    from wfs tsv out have wfs': "ir_sym_wf (length laws') ssa_s' slots_s'"
      unfolding ir_sym_wf_def by auto
    from IRLoad nmem dssa dslots sl_1 vt1 out wfs' sc wf1' eq' sem'
    show ?thesis
      by (intro exI[of _ "ssa(dst \<mapsto> v)"] exI[of _ slots] exI[of _ \<Sigma>])
         (simp add: denote_ir_op_def ir_state_equiv_def)
  next
    case (IRConst dst r)
    with op_ok have nmem: "dst \<notin> dom ssa_s" "dst \<notin> dom slots_s"
      and out: "ssa_s' = ssa_s(dst \<mapsto> (TScalar TReal, SymScalar (SymRat r)))" "slots_s' = slots_s" "laws' = laws"
      by (auto simp: sym_eval_ir_op_def split: if_splits)
    let ?v = "VScalar (SReal (Some (of_rat r)))"
    let ?stmt = "SAssign (vkey dst) (EReal (of_rat r))"
    have ds1: "denote_s ?\<eta>1 \<Sigma> ?stmt = Some (?\<eta>1(vkey dst \<mapsto> ?v), \<Sigma>)"
      and ds2: "denote_s ?\<eta>2 ?\<Sigma>2 ?stmt = Some (?\<eta>2(vkey dst \<mapsto> ?v), ?\<Sigma>2)" by simp_all
    from A4_stmt_abstraction(2)[OF wf1 wf2 eq ds1 ds2]
    have eq': "(?\<eta>1(vkey dst \<mapsto> ?v), \<Sigma>) \<approx> (?\<eta>2(vkey dst \<mapsto> ?v), ?\<Sigma>2)"
      and wf1': "wf_state (?\<eta>1(vkey dst \<mapsto> ?v)) \<Sigma>" by blast+
    have sem': "sem_sym_vmap id (lift_sym_ir (ssa_s(dst \<mapsto> (TScalar TReal, SymScalar (SymRat r)))) slots_s) = ?\<eta>2(vkey dst \<mapsto> ?v)"
      by (intro ext) (simp add: sem_sym_vmap_def sem_sym_scalar_def)
    from wfs out have wfs': "ir_sym_wf (length laws') ssa_s' slots_s'"
      unfolding ir_sym_wf_def by auto
    from IRConst nmem dssa dslots out wfs' sc wf1' eq' sem'
    show ?thesis
      by (intro exI[of _ "ssa(dst \<mapsto> ?v)"] exI[of _ slots] exI[of _ \<Sigma>])
         (simp add: denote_ir_op_def ir_state_equiv_def)
  next
    case (IRDist dst k)
    with op_ok have nmem: "dst \<notin> dom ssa_s" "dst \<notin> dom slots_s"
      and out: "ssa_s' = ssa_s(dst \<mapsto> (TScalar TDist, SymScalar (SymLeaf (length laws))))"
               "slots_s' = slots_s" "laws' = laws @ [k]"
      by (auto simp: sym_eval_ir_op_def split: if_splits)
    from wfl have isk: "is_real_law (L k)" unfolding wf_law_env_def by simp
    let ?s1 = "fresh_inst \<Sigma>"
    let ?s2 = "fresh_inst ?\<Sigma>2"
    let ?v1 = "VScalar (SRV (proj_inst ?s1))"
    let ?v2 = "VScalar (SRV (proj_inst ?s2))"
    let ?stmt = "SAssign (vkey dst) (EDist (L k))"
    from isk have
      ds1: "denote_s ?\<eta>1 \<Sigma> ?stmt = Some (?\<eta>1(vkey dst \<mapsto> ?v1), \<Sigma>(?s1 \<mapsto> embed_real_law (L k)))" and
      ds2: "denote_s ?\<eta>2 ?\<Sigma>2 ?stmt = Some (?\<eta>2(vkey dst \<mapsto> ?v2), ?\<Sigma>2(?s2 \<mapsto> embed_real_law (L k)))"
      by (simp_all add: Let_def)
    from A4_stmt_abstraction(2)[OF wf1 wf2 eq ds1 ds2]
    have eq': "(?\<eta>1(vkey dst \<mapsto> ?v1), \<Sigma>(?s1 \<mapsto> embed_real_law (L k))) \<approx>
               (?\<eta>2(vkey dst \<mapsto> ?v2), ?\<Sigma>2(?s2 \<mapsto> embed_real_law (L k)))"
      and wf1': "wf_state (?\<eta>1(vkey dst \<mapsto> ?v1)) (\<Sigma>(?s1 \<mapsto> embed_real_law (L k)))" by blast+
    have sem': "sem_sym_vmap id (lift_sym_ir (ssa_s(dst \<mapsto> (TScalar TDist, SymScalar (SymLeaf (length laws))))) slots_s) = ?\<eta>2(vkey dst \<mapsto> ?v2)"
      by (intro ext) (simp add: sem_sym_vmap_def sem_sym_scalar_def fun_eq_iff proj_inst_def)
    from wfs out have wfs': "ir_sym_wf (length laws') ssa_s' slots_s'"
      by (auto simp: ir_sym_wf_def intro: sym_val_has_type_mono[where n="length laws"])
    from IRDist nmem dssa dslots isk out wfs' sc wf1' eq' sem'
    show ?thesis
      by (intro exI[of _ "ssa(dst \<mapsto> ?v1)"] exI[of _ slots] exI[of _ "\<Sigma>(?s1 \<mapsto> embed_real_law (L k))"])
         (simp add: denote_ir_op_def ir_state_equiv_def Let_def)
  next
    case (IROp dst bop lhs rhs res_\<tau>)
    with op_ok obtain \<tau>1 sv1 \<tau>2 sv2 \<tau>' sv' where
      nmem: "dst \<notin> dom ssa_s" "dst \<notin> dom slots_s" and
      hl: "ssa_s lhs = Some (\<tau>1, sv1)" and hr: "ssa_s rhs = Some (\<tau>2, sv2)" and
      nvv: "\<not> (bop = Mul \<and> \<not> is_scalar_ty \<tau>1 \<and> \<not> is_scalar_ty \<tau>2)" and
      sop: "sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 = Some (\<tau>', sv')" and
      tau_eq: "\<tau>' = res_\<tau>" and
      out: "ssa_s' = ssa_s(dst \<mapsto> (res_\<tau>, sv'))" "slots_s' = slots_s" "laws' = laws"
      by (auto simp: sym_eval_ir_op_def split: if_splits option.splits prod.splits)
    from hl dssa obtain v1 where hl1: "ssa lhs = Some v1" by (auto simp: domIff)
    from hr dssa obtain v2 where hr1: "ssa rhs = Some v2" by (auto simp: domIff)
    from wfs hl hr have t1: "sym_val_has_type (length laws) sv1 \<tau>1"
      and t2: "sym_val_has_type (length laws) sv2 \<tau>2" unfolding ir_sym_wf_def by blast+
    from sym_op_val_sound[OF sop t1 t2, of id]
    have t': "sym_val_has_type (length laws) sv' res_\<tau>"
      and opv2: "op_val (sem_sym_val id sv1) bop (sem_sym_val id sv2) = Some (sem_sym_val id sv')"
      using tau_eq by blast+
    have h11: "?\<eta>1 (vkey lhs) = Some v1" and h12: "?\<eta>2 (vkey lhs) = Some (sem_sym_val id sv1)"
      and h21: "?\<eta>1 (vkey rhs) = Some v2" and h22: "?\<eta>2 (vkey rhs) = Some (sem_sym_val id sv2)"
      using hl1 hr1 hl hr by (simp_all add: sem_sym_vmap_def)
    from nmem dssa have nmem': "vkey dst \<notin> dom ?\<eta>1" by simp
    from A3_op_val_computing(1)[OF wf1 wf2 eq h11 h12 h21 h22 nmem', of bop] opv2
    obtain v where opv1: "op_val v1 bop v2 = Some v" by auto
    from A3_op_val_computing(2)[OF wf1 wf2 eq h11 h12 h21 h22 nmem' opv1 opv2]
    have eq': "(?\<eta>1(vkey dst \<mapsto> v), \<Sigma>) \<approx> (?\<eta>2(vkey dst \<mapsto> sem_sym_val id sv'), ?\<Sigma>2)"
      and wf1': "wf_state (?\<eta>1(vkey dst \<mapsto> v)) \<Sigma>"
      and wf2': "wf_state (?\<eta>2(vkey dst \<mapsto> sem_sym_val id sv')) ?\<Sigma>2" by blast+
    have vt1: "val_has_type \<Sigma> v res_\<tau>"
      using obs_equiv_val_has_type[OF wf1' wf2' eq', of "vkey dst" v "sem_sym_val id sv'" res_\<tau>]
            sym_val_has_type_val_has_type[OF t']
      by simp
    from obs_equiv_val_has_type[OF wf1 wf2 eq h11 h12 sym_val_has_type_val_has_type[OF t1]]
         obs_equiv_val_has_type[OF wf1 wf2 eq h21 h22 sym_val_has_type_val_has_type[OF t2]] nvv
    have nvv1: "\<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2)"
      by (cases v1; cases v2; cases \<tau>1; cases \<tau>2) auto
    have sem': "sem_sym_vmap id (lift_sym_ir (ssa_s(dst \<mapsto> (res_\<tau>, sv'))) slots_s) = ?\<eta>2(vkey dst \<mapsto> sem_sym_val id sv')"
      by (intro ext) (simp add: sem_sym_vmap_def)
    from wfs t' out have wfs': "ir_sym_wf (length laws') ssa_s' slots_s'"
      unfolding ir_sym_wf_def by auto
    from IROp nmem dssa dslots hl1 hr1 nvv1 opv1 vt1 out wfs' sc wf1' eq' sem'
    show ?thesis
      by (intro exI[of _ "ssa(dst \<mapsto> v)"] exI[of _ slots] exI[of _ \<Sigma>])
         (simp add: denote_ir_op_def ir_state_equiv_def)
  next
    case (IRDot dst lhs rhs res_\<tau>)
    with op_ok obtain \<alpha>s vs \<beta>s ws \<tau>' sv' where
      nmem: "dst \<notin> dom ssa_s" "dst \<notin> dom slots_s" and
      hl: "ssa_s lhs = Some (TVec \<alpha>s, SymVec vs)" and hr: "ssa_s rhs = Some (TVec \<beta>s, SymVec ws)" and
      sop: "sym_op_val (TVec \<alpha>s) (SymVec vs) Mul (TVec \<beta>s) (SymVec ws) = Some (\<tau>', sv')" and
      tau_eq: "\<tau>' = res_\<tau>" and
      out: "ssa_s' = ssa_s(dst \<mapsto> (res_\<tau>, sv'))" "slots_s' = slots_s" "laws' = laws"
      by (auto simp: sym_eval_ir_op_def Let_def simp del: sym_reprep_scalar.simps
               split: if_splits option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
    from hl dssa obtain v1 where hl1: "ssa lhs = Some v1" by (auto simp: domIff)
    from hr dssa obtain v2 where hr1: "ssa rhs = Some v2" by (auto simp: domIff)
    from wfs hl hr have t1: "sym_val_has_type (length laws) (SymVec vs) (TVec \<alpha>s)"
      and t2: "sym_val_has_type (length laws) (SymVec ws) (TVec \<beta>s)" unfolding ir_sym_wf_def by blast+
    from sym_op_val_sound[OF sop t1 t2, of id]
    have t': "sym_val_has_type (length laws) sv' res_\<tau>"
      and opv2: "op_val (VVec (map (sem_sym_scalar id) vs)) Mul (VVec (map (sem_sym_scalar id) ws)) = Some (sem_sym_val id sv')"
      using tau_eq by auto
    have h11: "?\<eta>1 (vkey lhs) = Some v1" and h12: "?\<eta>2 (vkey lhs) = Some (VVec (map (sem_sym_scalar id) vs))"
      and h21: "?\<eta>1 (vkey rhs) = Some v2" and h22: "?\<eta>2 (vkey rhs) = Some (VVec (map (sem_sym_scalar id) ws))"
      using hl1 hr1 hl hr by (simp_all add: sem_sym_vmap_def)
    have vt1_lhs: "val_has_type ?\<Sigma>2 (VVec (map (sem_sym_scalar id) vs)) (TVec \<alpha>s)"
      using sym_val_has_type_val_has_type[OF t1, of L] by simp
    have vt1_rhs: "val_has_type ?\<Sigma>2 (VVec (map (sem_sym_scalar id) ws)) (TVec \<beta>s)"
      using sym_val_has_type_val_has_type[OF t2, of L] by simp
    from obs_equiv_val_has_type[OF wf1 wf2 eq h11 h12 vt1_lhs]
    obtain xs where xs_eq: "v1 = VVec xs" by (cases v1) auto
    from obs_equiv_val_has_type[OF wf1 wf2 eq h21 h22 vt1_rhs]
    obtain ys where ys_eq: "v2 = VVec ys" by (cases v2) auto
    from nmem dssa have nmem': "vkey dst \<notin> dom ?\<eta>1" by simp
    from A3_op_val_computing(1)[OF wf1 wf2 eq h11 h12 h21 h22 nmem', of Mul] opv2
    obtain v where opv1: "op_val v1 Mul v2 = Some v" by auto
    from A3_op_val_computing(2)[OF wf1 wf2 eq h11 h12 h21 h22 nmem' opv1 opv2]
    have eq': "(?\<eta>1(vkey dst \<mapsto> v), \<Sigma>) \<approx> (?\<eta>2(vkey dst \<mapsto> sem_sym_val id sv'), ?\<Sigma>2)"
      and wf1': "wf_state (?\<eta>1(vkey dst \<mapsto> v)) \<Sigma>"
      and wf2': "wf_state (?\<eta>2(vkey dst \<mapsto> sem_sym_val id sv')) ?\<Sigma>2" by blast+
    have vt1: "val_has_type \<Sigma> v res_\<tau>"
      using obs_equiv_val_has_type[OF wf1' wf2' eq', of "vkey dst" v "sem_sym_val id sv'" res_\<tau>]
            sym_val_has_type_val_has_type[OF t']
      by simp
    have sem': "sem_sym_vmap id (lift_sym_ir (ssa_s(dst \<mapsto> (res_\<tau>, sv'))) slots_s) = ?\<eta>2(vkey dst \<mapsto> sem_sym_val id sv')"
      by (intro ext) (simp add: sem_sym_vmap_def)
    from wfs t' out have wfs': "ir_sym_wf (length laws') ssa_s' slots_s'"
      unfolding ir_sym_wf_def by auto
    from IRDot nmem dssa dslots hl1 hr1 xs_eq ys_eq opv1 vt1 out wfs' sc wf1' eq' sem'
    show ?thesis
      by (intro exI[of _ "ssa(dst \<mapsto> v)"] exI[of _ slots] exI[of _ \<Sigma>])
         (simp add: denote_ir_op_def ir_state_equiv_def)
  next
    case (IRVec dst elems res_\<tau>)
    with op_ok obtain \<alpha>s ss where
      nmem: "dst \<notin> dom ssa_s" "dst \<notin> dom slots_s" and
      ne: "elems \<noteq> []" and
      lk: "sym_lookup_scalars ssa_s elems = Some (\<alpha>s, ss)" and
      tau_eq: "res_\<tau> = TVec \<alpha>s" and
      out: "ssa_s' = ssa_s(dst \<mapsto> (res_\<tau>, SymVec ss))" "slots_s' = slots_s" "laws' = laws"
      by (auto simp: sym_eval_ir_op_def split: if_splits option.splits prod.splits)
    from sym_lookup_scalars_sound[OF _ lk, of "length laws" id] wfs
    have len_ss: "length ss = length elems"
      and l2ss: "list_all2 (sym_scalar_has_type (length laws)) ss \<alpha>s"
      and lk2: "lookup_scalars (sem_sym_vmap id ssa_s) elems = Some (map (sem_sym_scalar id) ss)"
      by (auto simp: ir_sym_wf_def)
    from len_ss ne have ness: "ss \<noteq> []" by auto
    let ?stmt = "SAssign (vkey dst) (EVec (map (\<lambda>e. EVar (vkey e)) elems))"
    have map_eq: "(\<lambda>k. ?\<eta>2 (vkey k)) = sem_sym_vmap id ssa_s"
      by (intro ext) (simp add: sem_sym_vmap_def)
    have lk2': "lookup_scalars (\<lambda>k. ?\<eta>2 (vkey k)) elems = Some (map (sem_sym_scalar id) ss)"
      unfolding map_eq using lk2 .
    from ne lk2' have ds2: "denote_s ?\<eta>2 ?\<Sigma>2 ?stmt = Some (?\<eta>2(vkey dst \<mapsto> VVec (map (sem_sym_scalar id) ss)), ?\<Sigma>2)"
      by (simp add: denote_e_list_vars)
    from A4_stmt_abstraction(1)[OF wf1 wf2 eq, of ?stmt] ds2
    obtain \<eta>1' \<Sigma>1' where ds1: "denote_s ?\<eta>1 \<Sigma> ?stmt = Some (\<eta>1', \<Sigma>1')" by auto
    from ds1 ne obtain as where lk1: "lookup_scalars ssa elems = Some as"
      and e1': "\<eta>1' = ?\<eta>1(vkey dst \<mapsto> VVec as)" and s1': "\<Sigma>1' = \<Sigma>"
      by (auto simp: denote_e_list_vars split: if_splits option.splits prod.splits)
    from A4_stmt_abstraction(2)[OF wf1 wf2 eq ds1 ds2] e1' s1'
    have eq': "(?\<eta>1(vkey dst \<mapsto> VVec as), \<Sigma>) \<approx> (?\<eta>2(vkey dst \<mapsto> VVec (map (sem_sym_scalar id) ss)), ?\<Sigma>2)"
      and wf1': "wf_state (?\<eta>1(vkey dst \<mapsto> VVec as)) \<Sigma>"
      and wf2': "wf_state (?\<eta>2(vkey dst \<mapsto> VVec (map (sem_sym_scalar id) ss))) ?\<Sigma>2" by blast+
    have t_vec: "sym_val_has_type (length laws) (SymVec ss) res_\<tau>"
      using tau_eq ness l2ss by simp
    have vt1: "val_has_type \<Sigma> (VVec as) res_\<tau>"
      using obs_equiv_val_has_type[OF wf1' wf2' eq', of "vkey dst" "VVec as" "VVec (map (sem_sym_scalar id) ss)" res_\<tau>]
            sym_val_has_type_val_has_type[OF t_vec]
      by simp
    have sem': "sem_sym_vmap id (lift_sym_ir (ssa_s(dst \<mapsto> (res_\<tau>, SymVec ss))) slots_s) = ?\<eta>2(vkey dst \<mapsto> VVec (map (sem_sym_scalar id) ss))"
      by (intro ext) (simp add: sem_sym_vmap_def)
    from wfs t_vec out have wfs': "ir_sym_wf (length laws') ssa_s' slots_s'"
      unfolding ir_sym_wf_def by auto
    from IRVec nmem dssa dslots ne lk1 vt1 out wfs' sc wf1' eq' sem'
    show ?thesis
      by (intro exI[of _ "ssa(dst \<mapsto> VVec as)"] exI[of _ slots] exI[of _ \<Sigma>])
         (simp add: denote_ir_op_def ir_state_equiv_def)
  next
    case (IRExtract dst v_ssa idx res_\<tau>)
    with op_ok obtain \<alpha>s ss where
      nmem: "dst \<notin> dom ssa_s" "dst \<notin> dom slots_s" and
      hv_s: "ssa_s v_ssa = Some (TVec \<alpha>s, SymVec ss)" and
      idx_lt: "idx < length ss" and
      tau_eq: "res_\<tau> = TScalar (\<alpha>s ! idx)" and
      out: "ssa_s' = ssa_s(dst \<mapsto> (res_\<tau>, SymScalar (ss ! idx)))" "slots_s' = slots_s" "laws' = laws"
      by (auto simp: sym_eval_ir_op_def Let_def simp del: sym_reprep_scalar.simps
               split: if_splits option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
    from hv_s dssa obtain vv where hv_1: "ssa v_ssa = Some vv" by (auto simp: domIff)
    from wfs hv_s have t_vec: "sym_val_has_type (length laws) (SymVec ss) (TVec \<alpha>s)"
      unfolding ir_sym_wf_def by blast
    have h1v: "?\<eta>1 (vkey v_ssa) = Some vv"
      and h2v: "?\<eta>2 (vkey v_ssa) = Some (VVec (map (sem_sym_scalar id) ss))"
      using hv_1 hv_s by (simp_all add: sem_sym_vmap_def)
    have vt_vec: "val_has_type ?\<Sigma>2 (VVec (map (sem_sym_scalar id) ss)) (TVec \<alpha>s)"
      using sym_val_has_type_val_has_type[OF t_vec, of L] by simp
    from obs_equiv_val_has_type[OF wf1 wf2 eq h1v h2v vt_vec]
    obtain vs where vv_eq: "vv = VVec vs" by (cases vv) auto
    from eq have sh_eq: "sh ?\<eta>1 (vkey v_ssa) = sh ?\<eta>2 (vkey v_ssa)" by (simp add: obs_equiv_def obs_def)
    with h1v h2v vv_eq idx_lt have idx_vs: "idx < length vs" by (simp add: sh_def) (metis length_map map_eq_imp_length_eq)
    from nmem dssa have nmem': "vkey dst \<notin> dom ?\<eta>1" by simp
    from A2_extract_vec[OF wf1 wf2 eq h1v[unfolded vv_eq] h2v idx_vs nmem']
    have eq': "(?\<eta>1(vkey dst \<mapsto> VScalar (vs ! idx)), \<Sigma>) \<approx>
               (?\<eta>2(vkey dst \<mapsto> VScalar (sem_sym_scalar id (ss ! idx))), ?\<Sigma>2)"
      and wf1': "wf_state (?\<eta>1(vkey dst \<mapsto> VScalar (vs ! idx))) \<Sigma>"
      and wf2': "wf_state (?\<eta>2(vkey dst \<mapsto> VScalar (sem_sym_scalar id (ss ! idx)))) ?\<Sigma>2"
      using idx_lt by (simp_all add: id_def)
    from t_vec idx_lt tau_eq have t_el: "sym_val_has_type (length laws) (SymScalar (ss ! idx)) res_\<tau>"
      by (auto simp: list_all2_conv_all_nth)
    have vt1: "val_has_type \<Sigma> (VScalar (vs ! idx)) res_\<tau>"
      using obs_equiv_val_has_type[OF wf1' wf2' eq', of "vkey dst" "VScalar (vs ! idx)" "VScalar (sem_sym_scalar id (ss ! idx))" res_\<tau>]
            sym_val_has_type_val_has_type[OF t_el]
      by simp
    have sem': "sem_sym_vmap id (lift_sym_ir (ssa_s(dst \<mapsto> (res_\<tau>, SymScalar (ss ! idx)))) slots_s) =
                ?\<eta>2(vkey dst \<mapsto> VScalar (sem_sym_scalar id (ss ! idx)))"
      by (intro ext) (simp add: sem_sym_vmap_def)
    from wfs t_el out have wfs': "ir_sym_wf (length laws') ssa_s' slots_s'"
      unfolding ir_sym_wf_def by auto
    from IRExtract nmem dssa dslots hv_1 vv_eq idx_vs vt1 out wfs' sc wf1' eq' sem'
    show ?thesis
      by (intro exI[of _ "ssa(dst \<mapsto> VScalar (vs ! idx))"] exI[of _ slots] exI[of _ \<Sigma>])
         (simp add: denote_ir_op_def ir_state_equiv_def)
  next
    case (IRInstance dst src)
    with op_ok obtain s s' where
      nmem: "dst \<notin> dom ssa_s" "dst \<notin> dom slots_s" and
      hs_s: "ssa_s src = Some (TScalar TDist, SymScalar s)" and
      srep: "sym_reprep_scalar s laws = (s', laws')" and
      out: "ssa_s' = ssa_s(dst \<mapsto> (TScalar TDist, SymScalar s'))" "slots_s' = slots_s"
      by (auto simp: sym_eval_ir_op_def Let_def simp del: sym_reprep_scalar.simps
               split: if_splits option.splits prod.splits ty.splits sym_val.splits scalar_ty.splits)
    from hs_s dssa obtain v where hs_1: "ssa src = Some v" by (auto simp: domIff)
    from wfs hs_s have "sym_val_has_type (length laws) (SymScalar s) (TScalar TDist)"
      unfolding ir_sym_wf_def by blast
    then have t_s: "sym_scalar_has_type (length laws) s TDist" by simp
    have h1s: "?\<eta>1 (vkey src) = Some v"
      and h2s: "?\<eta>2 (vkey src) = Some (VScalar (sem_sym_scalar id s))"
      using hs_1 hs_s by (simp_all add: sem_sym_vmap_def)
    have vt_s: "val_has_type ?\<Sigma>2 (VScalar (sem_sym_scalar id s)) (TScalar TDist)"
      using sym_val_has_type_val_has_type[of laws "SymScalar s" "TScalar TDist" L] t_s by simp
    from obs_equiv_val_has_type[OF wf1 wf2 eq h1s h2s vt_s]
    obtain a where v_eq: "v = VScalar a" and st_a: "scalar_has_type \<Sigma> a TDist"
      by (cases v) auto
    from st_a obtain X1 where a_eq: "a = SRV X1" by (cases a) auto
    from t_s have hl_s: "sym_has_leaf s" by simp
    from hl_s have sem_s: "sem_sym_scalar id s = SRV (eval_sym_err id s)"
      by (simp add: sem_sym_scalar_def)
    obtain a' \<Sigma>' where rep1: "fresh_scalar_inst \<Sigma> a = (a', \<Sigma>')" by (cases "fresh_scalar_inst \<Sigma> a") auto
    obtain a2 \<Sigma>2' where rep2: "fresh_scalar_inst ?\<Sigma>2 (sem_sym_scalar id s) = (a2, \<Sigma>2')"
      by (cases "fresh_scalar_inst ?\<Sigma>2 (sem_sym_scalar id s)") auto
    from a_eq rep1 have a'_eq: "a' = SRV (proj_inst (fresh_inst \<Sigma>))"
      and sig'_eq: "\<Sigma>' = \<Sigma>(fresh_inst \<Sigma> \<mapsto> out_law \<Sigma> (SRV X1))"
      by (auto simp: Let_def)
    from sem_s rep2 have a2_eq: "a2 = SRV (proj_inst (fresh_inst ?\<Sigma>2))"
      and sig2'_eq: "\<Sigma>2' = ?\<Sigma>2(fresh_inst ?\<Sigma>2 \<mapsto> out_law ?\<Sigma>2 (SRV (eval_sym_err id s)))"
      by (auto simp: Let_def)
    from nmem dssa have nmem': "vkey dst \<notin> dom ?\<eta>1" by simp
    from A3_dist_indep_step[OF wf1 wf2 eq h1s[unfolded v_eq a_eq] h2s[unfolded sem_s] nmem' refl sig'_eq refl sig2'_eq]
         a'_eq a2_eq
    have eq12: "(?\<eta>1(vkey dst \<mapsto> VScalar a'), \<Sigma>') \<approx> (?\<eta>2(vkey dst \<mapsto> VScalar a2), \<Sigma>2')"
      and wf1': "wf_state (?\<eta>1(vkey dst \<mapsto> VScalar a')) \<Sigma>'" by blast+
    from t_s have sub_s: "sym_leaves s \<subseteq> {..<length laws}" by (auto simp: sym_has_leaf_iff)
    from sym_reprep_scalar_sound[OF wfl wf2 sub_s srep rep2, of "vkey dst"]
    have eq23: "(?\<eta>2(vkey dst \<mapsto> VScalar (sem_sym_scalar id s')), table_of_laws L laws') \<approx>
                (?\<eta>2(vkey dst \<mapsto> VScalar a2), \<Sigma>2')" by blast
    from eq12 eq23 have eq': "(?\<eta>1(vkey dst \<mapsto> VScalar a'), \<Sigma>') \<approx>
                             (?\<eta>2(vkey dst \<mapsto> VScalar (sem_sym_scalar id s')), table_of_laws L laws')"
      by (auto simp: obs_equiv_def)
    from sym_reprep_scalar_type[OF t_s srep]
    have ll: "length laws \<le> length laws'" and ts': "sym_scalar_has_type (length laws') s' TDist" by blast+
    from ir_sym_wf_mono[OF wfs ll] ts' out
    have wfs': "ir_sym_wf (length laws') ssa_s' slots_s'" unfolding ir_sym_wf_def by auto
    have sem': "sem_sym_vmap id (lift_sym_ir (ssa_s(dst \<mapsto> (TScalar TDist, SymScalar s'))) slots_s) =
                ?\<eta>2(vkey dst \<mapsto> VScalar (sem_sym_scalar id s'))"
      by (intro ext) (simp add: sem_sym_vmap_def)
    from IRInstance nmem dssa dslots hs_1 v_eq st_a rep1 out wfs' sc wf1' eq' sem'
    show ?thesis
      by (intro exI[of _ "ssa(dst \<mapsto> VScalar a')"] exI[of _ slots] exI[of _ \<Sigma>'])
         (simp add: denote_ir_op_def ir_state_equiv_def Let_def)
  qed
qed

lemma sym_eval_ir_ops_sound:
  assumes wfl: "wf_law_env L"
  shows "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws) \<Longrightarrow>
         sym_eval_ir_ops (ssa_s, slots_s, laws) ops = Some (ssa_s', slots_s', laws') \<Longrightarrow>
         \<exists>ssa' slots' \<Sigma>'.
           denote_ir_ops L (ssa, slots, \<Sigma>) ops = Some (ssa', slots', \<Sigma>') \<and>
           ir_state_equiv L (ssa', slots', \<Sigma>') (ssa_s', slots_s', laws')"
proof (induction ops arbitrary: ssa slots \<Sigma> ssa_s slots_s laws)
  case Nil
  then show ?case by simp
next
  case (Cons op ops)
  from Cons.prems(2) obtain ssa_s1 slots_s1 laws1 where
    op_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) op = Some (ssa_s1, slots_s1, laws1)" and
    rest: "sym_eval_ir_ops (ssa_s1, slots_s1, laws1) ops = Some (ssa_s', slots_s', laws')"
    by (auto split: option.splits prod.splits)
  from sym_eval_ir_op_sound[OF wfl Cons.prems(1) op_ok] obtain ssa1 slots1 \<Sigma>1 where
    dop: "denote_ir_op L (ssa, slots, \<Sigma>) op = Some (ssa1, slots1, \<Sigma>1)" and
    eq1: "ir_state_equiv L (ssa1, slots1, \<Sigma>1) (ssa_s1, slots_s1, laws1)"
    by blast
  from Cons.IH[OF eq1 rest] dop show ?case by simp
qed

theorem sym_eval_ir_sound:
  assumes wfl: "wf_law_env L"
    and ir_ok: "sym_eval_ir ir = Some (s, laws)"
  shows "sym_leaves s \<subseteq> {..<length laws} \<and>
         denote_ir L ir = Some (out_law (table_of_laws L laws) (sem_sym_scalar id s))"
proof -
  obtain ops ret_ssa ret_\<tau> where ir_eq: "ir = IRProg ops ret_ssa ret_\<tau>" by (cases ir) auto
  with ir_ok obtain ssa_s slots_s \<tau> where
    ops_ok: "sym_eval_ir_ops (Map.empty, Map.empty, []) ops = Some (ssa_s, slots_s, laws)" and
    ret_lookup: "ssa_s ret_ssa = Some (\<tau>, SymScalar s)" and
    ret_ty: "is_scalar_ty ret_\<tau>" "\<tau> = ret_\<tau>"
    by (auto simp: sym_eval_ir_def split: option.splits prod.splits ty.splits sym_val.splits if_splits)
  have l_emp: "lift_ir_env Map.empty Map.empty = Map.empty"
    and ls_emp: "sem_sym_vmap id (lift_sym_ir Map.empty Map.empty) = Map.empty"
    and t_emp: "table_of_laws L [] = Map.empty"
    by (intro ext; auto simp: lift_ir_env_def lift_sym_ir_def sem_sym_vmap_def table_of_laws_def split: list.splits if_splits)+
  have eq0: "ir_state_equiv L (Map.empty, Map.empty, Map.empty) (Map.empty, Map.empty, [])"
    using l_emp ls_emp t_emp
    by (simp add: ir_state_equiv_def ir_sym_wf_def slots_compat_def obs_equiv_def)
  from sym_eval_ir_ops_sound[OF wfl eq0 ops_ok] obtain ssa slots \<Sigma> where
    dops: "denote_ir_ops L (Map.empty, Map.empty, Map.empty) ops = Some (ssa, slots, \<Sigma>)" and
    eq_end: "ir_state_equiv L (ssa, slots, \<Sigma>) (ssa_s, slots_s, laws)"
    by blast
  from eq_end have
    wfs: "ir_sym_wf (length laws) ssa_s slots_s" and
    wf1: "wf_state (lift_ir_env ssa slots) \<Sigma>" and
    eq: "(lift_ir_env ssa slots, \<Sigma>) \<approx> (sem_sym_vmap id (lift_sym_ir ssa_s slots_s), table_of_laws L laws)"
    by (simp_all add: ir_state_equiv_def)
  have wf2: "wf_state (sem_sym_vmap id (lift_sym_ir ssa_s slots_s)) (table_of_laws L laws)"
    by (rule wf_state_sem_sym_vmap[OF wfl sym_vmap_wf_lift_sym_ir[OF wfs]])
  from ir_state_equiv_dom_ssa[OF eq_end] ret_lookup obtain v where
    ret1: "ssa ret_ssa = Some v" by (auto simp: domIff)
  from ret_ty obtain \<alpha> where a_eq: "ret_\<tau> = TScalar \<alpha>" by (cases ret_\<tau>) auto
  from wfs have ssa_wf: "\<forall>x \<tau> sv. ssa_s x = Some (\<tau>, sv) \<longrightarrow> sym_val_has_type (length laws) sv \<tau>"
    unfolding ir_sym_wf_def by blast
  from ssa_wf[rule_format, OF ret_lookup] a_eq ret_ty(2)
  have ts: "sym_scalar_has_type (length laws) s \<alpha>" by simp
  from ts have sub_s: "sym_leaves s \<subseteq> {..<length laws}"
    by (cases \<alpha>) (auto simp: sym_has_leaf_iff)
  have h1r: "(lift_ir_env ssa slots) (vkey ret_ssa) = Some v"
    and h2r: "(sem_sym_vmap id (lift_sym_ir ssa_s slots_s)) (vkey ret_ssa) = Some (VScalar (sem_sym_scalar id s))"
    using ret1 ret_lookup by (simp_all add: sem_sym_vmap_def)
  have vt_r: "val_has_type (table_of_laws L laws) (VScalar (sem_sym_scalar id s)) ret_\<tau>"
    using sym_val_has_type_val_has_type[of laws "SymScalar s" "TScalar \<alpha>" L] ts a_eq by simp
  from obs_equiv_val_has_type[OF wf1 wf2 eq h1r h2r vt_r] a_eq
  obtain a where v_eq: "v = VScalar a" and vt_a: "val_has_type \<Sigma> (VScalar a) ret_\<tau>"
    by (cases v) auto
  have out_eq: "out_law \<Sigma> a = out_law (table_of_laws L laws) (sem_sym_scalar id s)"
  proof (cases a)
    case (SReal r)
    from eq have "sh (lift_ir_env ssa slots) (vkey ret_ssa) = sh (sem_sym_vmap id (lift_sym_ir ssa_s slots_s)) (vkey ret_ssa)"
      by (simp add: obs_equiv_def obs_def)
    with h1r h2r v_eq SReal have "sem_sym_scalar id s = SReal r"
      by (cases "sem_sym_scalar id s") (simp_all add: sh_def)
    with SReal show ?thesis by simp
  next
    case (SRV X)
    from eq have "sh (lift_ir_env ssa slots) (vkey ret_ssa) = sh (sem_sym_vmap id (lift_sym_ir ssa_s slots_s)) (vkey ret_ssa)"
      by (simp add: obs_equiv_def obs_def)
    with h1r h2r v_eq SRV obtain Y where s_eq: "sem_sym_scalar id s = SRV Y"
      by (cases "sem_sym_scalar id s") (simp_all add: sh_def)
    from out_law_eq_of_obs_equiv[OF wf1 wf2 eq h1r[unfolded v_eq SRV] h2r[unfolded s_eq]] s_eq SRV
    show ?thesis by simp
  qed
  from ir_eq dops ret1 v_eq ret_ty(1) vt_a out_eq sub_s
  show ?thesis by (simp add: denote_ir_def)
qed

section \<open>Leaf-Instance Bijection Matching, Executable Checker, and Universal Soundness\<close>

fun match_leaf :: "string list \<Rightarrow> string list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list option" where
  "match_leaf laws1 laws2 i j env =
     (if i < length laws1 \<and> j < length laws2 \<and> laws1 ! i = laws2 ! j then
        (case map_of env i of
           Some j' \<Rightarrow> if j' = j then Some env else None
         | None \<Rightarrow>
             if j \<in> set (map snd env) then None
             else Some ((i, j) # env))
      else None)"

fun match_sym_dag :: "string list \<Rightarrow> string list \<Rightarrow> sym_scalar \<Rightarrow> sym_scalar \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list option"
  and match_sym_dags :: "string list \<Rightarrow> string list \<Rightarrow> sym_scalar list \<Rightarrow> sym_scalar list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list option" where
  "match_sym_dag _ _ (SymRat r1) (SymRat r2) env = (if r1 = r2 then Some env else None)"
| "match_sym_dag laws1 laws2 (SymLeaf i) (SymLeaf j) env = match_leaf laws1 laws2 i j env"
| "match_sym_dag laws1 laws2 (SymOp op1 a1 b1) (SymOp op2 a2 b2) env =
    (if op1 = op2 then
       (case match_sym_dag laws1 laws2 a1 a2 env of
          Some env' \<Rightarrow> match_sym_dag laws1 laws2 b1 b2 env'
        | None \<Rightarrow> None)
     else None)"
| "match_sym_dag laws1 laws2 (SymDot xs1 ys1) (SymDot xs2 ys2) env =
    (case match_sym_dags laws1 laws2 xs1 xs2 env of
       Some env' \<Rightarrow> match_sym_dags laws1 laws2 ys1 ys2 env'
     | None \<Rightarrow> None)"
| "match_sym_dag _ _ _ _ _ = None"
| "match_sym_dags _ _ [] [] env = Some env"
| "match_sym_dags laws1 laws2 (x # xs) (y # ys) env =
    (case match_sym_dag laws1 laws2 x y env of
       Some env' \<Rightarrow> match_sym_dags laws1 laws2 xs ys env'
     | None \<Rightarrow> None)"
| "match_sym_dags _ _ _ _ _ = None"

definition match_sym_scalar :: "string list \<Rightarrow> string list \<Rightarrow> sym_scalar \<Rightarrow> sym_scalar \<Rightarrow> bool" where
  "match_sym_scalar laws1 laws2 s1 s2 \<longleftrightarrow> (match_sym_dag laws1 laws2 s1 s2 [] \<noteq> None)"

definition match_env_wf :: "string list \<Rightarrow> string list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> bool" where
  "match_env_wf laws1 laws2 env \<longleftrightarrow>
     distinct (map fst env) \<and> distinct (map snd env) \<and>
     (\<forall>p \<in> set env. fst p < length laws1 \<and> snd p < length laws2 \<and> laws1 ! (fst p) = laws2 ! (snd p))"

lemma match_leaf_wf:
  assumes "match_env_wf laws1 laws2 env"
    and "match_leaf laws1 laws2 i j env = Some env'"
  shows "match_env_wf laws1 laws2 env' \<and> set env \<subseteq> set env' \<and> (i, j) \<in> set env'"
  using assms
  by (auto simp: match_env_wf_def domIff dest: map_of_SomeD split: if_splits option.splits)

lemma match_sym_dag_wf:
  shows "match_sym_dag laws1 laws2 s1 s2 env = Some env' \<Longrightarrow>
         match_env_wf laws1 laws2 env \<Longrightarrow>
         match_env_wf laws1 laws2 env' \<and> set env \<subseteq> set env'"
    and "match_sym_dags laws1 laws2 xs1 xs2 env = Some env' \<Longrightarrow>
         match_env_wf laws1 laws2 env \<Longrightarrow>
         match_env_wf laws1 laws2 env' \<and> set env \<subseteq> set env'"
proof (induction laws1 laws2 s1 s2 env and laws1 laws2 xs1 xs2 env
       arbitrary: env' and env' rule: match_sym_dag_match_sym_dags.induct)
  case (2 laws1 laws2 i j env)
  from match_leaf_wf[OF "2.prems"(2) "2.prems"(1)[unfolded match_sym_dag.simps]] show ?case by blast
next
  case (3 laws1 laws2 op1 a1 b1 op2 a2 b2 env)
  from "3.prems"(1) obtain env1 where
    op_eq: "op1 = op2" and
    ra: "match_sym_dag laws1 laws2 a1 a2 env = Some env1" and
    rb: "match_sym_dag laws1 laws2 b1 b2 env1 = Some env'"
    by (auto split: if_splits option.splits)
  from "3.IH"(1)[OF op_eq ra "3.prems"(2)]
  have wf1: "match_env_wf laws1 laws2 env1" and sub1: "set env \<subseteq> set env1" by blast+
  from "3.IH"(2)[OF op_eq ra rb wf1] sub1 show ?case by blast
next
  case (4 laws1 laws2 xs1 ys1 xs2 ys2 env)
  from "4.prems"(1) obtain env1 where
    rx: "match_sym_dags laws1 laws2 xs1 xs2 env = Some env1" and
    ry: "match_sym_dags laws1 laws2 ys1 ys2 env1 = Some env'"
    by (auto split: option.splits)
  from "4.IH"(1)[OF rx "4.prems"(2)]
  have wf1: "match_env_wf laws1 laws2 env1" and sub1: "set env \<subseteq> set env1" by blast+
  from "4.IH"(2)[OF rx ry wf1] sub1 show ?case by blast
next
  case (7 laws1 laws2 x xs y ys env)
  from "7.prems"(1) obtain env1 where
    rx: "match_sym_dag laws1 laws2 x y env = Some env1" and
    rxs: "match_sym_dags laws1 laws2 xs ys env1 = Some env'"
    by (auto split: option.splits)
  from "7.IH"(1)[OF rx "7.prems"(2)]
  have wf1: "match_env_wf laws1 laws2 env1" and sub1: "set env \<subseteq> set env1" by blast+
  from "7.IH"(2)[OF rx rxs wf1] sub1 show ?case by blast
qed (auto split: if_splits)

lemma match_sym_dag_rel:
  shows "match_sym_dag laws1 laws2 s1 s2 env = Some env' \<Longrightarrow>
         match_env_wf laws1 laws2 env \<Longrightarrow>
         match_env_wf laws1 laws2 env_full \<Longrightarrow>
         set env' \<subseteq> set env_full \<Longrightarrow>
         sym_leaves s1 \<subseteq> fst ` set env' \<and>
         s2 = sym_rename (\<lambda>i. case map_of env_full i of Some j \<Rightarrow> j | None \<Rightarrow> 0) s1"
    and "match_sym_dags laws1 laws2 xs1 xs2 env = Some env' \<Longrightarrow>
         match_env_wf laws1 laws2 env \<Longrightarrow>
         match_env_wf laws1 laws2 env_full \<Longrightarrow>
         set env' \<subseteq> set env_full \<Longrightarrow>
         (\<Union>x \<in> set xs1. sym_leaves x) \<subseteq> fst ` set env' \<and>
         xs2 = map (sym_rename (\<lambda>i. case map_of env_full i of Some j \<Rightarrow> j | None \<Rightarrow> 0)) xs1"
proof (induction laws1 laws2 s1 s2 env and laws1 laws2 xs1 xs2 env
       arbitrary: env' and env' rule: match_sym_dag_match_sym_dags.induct)
  case (2 laws1 laws2 i j env)
  from match_leaf_wf[OF "2.prems"(2) "2.prems"(1)[unfolded match_sym_dag.simps]]
  have ij: "(i, j) \<in> set env'" by blast
  with "2.prems"(4) have ij_f: "(i, j) \<in> set env_full" by blast
  from "2.prems"(3) have df: "distinct (map fst env_full)" by (simp add: match_env_wf_def)
  from map_of_is_SomeI[OF df ij_f] have "map_of env_full i = Some j" .
  with ij show ?case by force
next
  case (3 laws1 laws2 op1 a1 b1 op2 a2 b2 env)
  from "3.prems"(1) obtain env1 where
    op_eq: "op1 = op2" and
    ra: "match_sym_dag laws1 laws2 a1 a2 env = Some env1" and
    rb: "match_sym_dag laws1 laws2 b1 b2 env1 = Some env'"
    by (auto split: if_splits option.splits)
  from match_sym_dag_wf(1)[OF ra "3.prems"(2)]
  have wf1: "match_env_wf laws1 laws2 env1" by blast
  from match_sym_dag_wf(1)[OF rb wf1] have sub1: "set env1 \<subseteq> set env'" by blast
  with "3.prems"(4) have sub1f: "set env1 \<subseteq> set env_full" by blast
  from "3.IH"(1)[OF op_eq ra "3.prems"(2,3) sub1f]
       "3.IH"(2)[OF op_eq ra rb wf1 "3.prems"(3,4)] op_eq image_mono[OF sub1, of fst]
  show ?case by (auto; blast)
next
  case (4 laws1 laws2 xs1 ys1 xs2 ys2 env)
  from "4.prems"(1) obtain env1 where
    rx: "match_sym_dags laws1 laws2 xs1 xs2 env = Some env1" and
    ry: "match_sym_dags laws1 laws2 ys1 ys2 env1 = Some env'"
    by (auto split: option.splits)
  from match_sym_dag_wf(2)[OF rx "4.prems"(2)]
  have wf1: "match_env_wf laws1 laws2 env1" by blast
  from match_sym_dag_wf(2)[OF ry wf1] have sub1: "set env1 \<subseteq> set env'" by blast
  with "4.prems"(4) have sub1f: "set env1 \<subseteq> set env_full" by blast
  from "4.IH"(1)[OF rx "4.prems"(2,3) sub1f]
       "4.IH"(2)[OF rx ry wf1 "4.prems"(3,4)] image_mono[OF sub1, of fst]
  show ?case by (auto; blast)
next
  case (7 laws1 laws2 x xs y ys env)
  from "7.prems"(1) obtain env1 where
    rx: "match_sym_dag laws1 laws2 x y env = Some env1" and
    rxs: "match_sym_dags laws1 laws2 xs ys env1 = Some env'"
    by (auto split: option.splits)
  from match_sym_dag_wf(1)[OF rx "7.prems"(2)]
  have wf1: "match_env_wf laws1 laws2 env1" by blast
  from match_sym_dag_wf(2)[OF rxs wf1] have sub1: "set env1 \<subseteq> set env'" by blast
  with "7.prems"(4) have sub1f: "set env1 \<subseteq> set env_full" by blast
  from "7.IH"(1)[OF rx "7.prems"(2,3) sub1f]
       "7.IH"(2)[OF rx rxs wf1 "7.prems"(3,4)] image_mono[OF sub1, of fst]
  show ?case by (auto; blast)
qed (auto split: if_splits)

lemma match_sym_scalar_sound:
  assumes wfl: "wf_law_env L"
    and sub1: "sym_leaves s1 \<subseteq> {..<length laws1}"
    and sub2: "sym_leaves s2 \<subseteq> {..<length laws2}"
    and m: "match_sym_scalar laws1 laws2 s1 s2"
  shows "out_law (table_of_laws L laws1) (sem_sym_scalar id s1) =
         out_law (table_of_laws L laws2) (sem_sym_scalar id s2)"
proof -
  from m obtain env where
    dag: "match_sym_dag laws1 laws2 s1 s2 [] = Some env"
    by (auto simp: match_sym_scalar_def)
  have wf0: "match_env_wf laws1 laws2 []" by (simp add: match_env_wf_def)
  from match_sym_dag_wf(1)[OF dag wf0]
  have wfe: "match_env_wf laws1 laws2 env" by blast
  let ?\<pi> = "\<lambda>i. case map_of env i of Some j \<Rightarrow> j | None \<Rightarrow> 0"
  from match_sym_dag_rel(1)[OF dag wf0 wfe subset_refl]
  have sub_env: "sym_leaves s1 \<subseteq> fst ` set env" and s2_eq: "s2 = sym_rename ?\<pi> s1" by blast+
  show ?thesis
  proof (cases "sym_has_leaf s1")
    case False
    with s2_eq have nl2: "\<not> sym_has_leaf s2" by simp
    from s2_eq eval_sym_err_rename[of ?\<pi> s1 "\<lambda>_. None"]
    have eq_err: "eval_sym_err id s2 (\<lambda>_. None) = eval_sym_err id s1 (\<lambda>_. None)" by simp
    from False nl2 eq_err show ?thesis by (simp add: sem_sym_scalar_def)
  next
    case True
    with s2_eq have hl2: "sym_has_leaf s2" by simp
    have wft1: "wf_table (table_of_laws L laws1)" and wft2: "wf_table (table_of_laws L laws2)"
      using wfl by simp_all
    from wf_eval_sym_err[of id s1]
    have rv: "is_rv (eval_sym_err id s1)" and ro: "reads_only_rv (sym_leaves s1) (eval_sym_err id s1)"
      by simp_all
    from wfe have df: "distinct (map fst env)" and ds: "distinct (map snd env)"
      and ok_env: "\<forall>p \<in> set env. fst p < length laws1 \<and> snd p < length laws2 \<and> laws1 ! (fst p) = laws2 ! (snd p)"
      by (simp_all add: match_env_wf_def)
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
    have "out_law (table_of_laws L laws2) (SRV (replay_rv ?\<pi> (eval_sym_err id s1))) =
          out_law (table_of_laws L laws1) (SRV (eval_sym_err id s1))" .
    moreover from True sem_sym_scalar_rename[of ?\<pi> s1] s2_eq
    have "sem_sym_scalar id s2 = SRV (replay_rv ?\<pi> (eval_sym_err id s1))"
      by (simp add: sem_sym_scalar_def)
    moreover from True
    have "sem_sym_scalar id s1 = SRV (eval_sym_err id s1)"
      by (simp add: sem_sym_scalar_def)
    ultimately show ?thesis by simp
  qed
qed

definition check_prog_eq_result :: "ast_prog \<Rightarrow> ir_prog \<Rightarrow> ir_prog \<Rightarrow> string option" where
  "check_prog_eq_result ast ir_pre ir_post =
     (case sym_eval_ast ast of
        None \<Rightarrow> Some ''AST evaluation or typing failed''
      | Some (s_ast, laws_ast) \<Rightarrow>
          (case sym_eval_ir ir_pre of
             None \<Rightarrow> Some ''pre-IR evaluation or typing failed''
           | Some (s_pre, laws_pre) \<Rightarrow>
               (case sym_eval_ir ir_post of
                  None \<Rightarrow> Some ''post-IR evaluation or typing failed''
                | Some (s_post, laws_post) \<Rightarrow>
                    if \<not> match_sym_scalar laws_ast laws_pre s_ast s_pre then
                      Some ''AST and pre-IR symbolic RV DAGs do not match''
                    else if \<not> match_sym_scalar laws_pre laws_post s_pre s_post then
                      Some ''pre-IR and post-IR symbolic RV DAGs do not match''
                    else None)))"

definition check_prog_eq :: "ast_prog \<Rightarrow> ir_prog \<Rightarrow> ir_prog \<Rightarrow> bool" where
  "check_prog_eq ast ir_pre ir_post \<longleftrightarrow> (check_prog_eq_result ast ir_pre ir_post = None)"

theorem check_prog_eq_sound:
  assumes wfl: "wf_law_env L"
    and chk: "check_prog_eq ast ir_pre ir_post"
  shows "\<exists>\<mu>. denote_p Map.empty Map.empty (interp_prog L ast) = Some \<mu> \<and>
             denote_ir L ir_pre = Some \<mu> \<and>
             denote_ir L ir_post = Some \<mu> \<and>
             eval_p Map.empty Map.empty (interp_prog L ast) \<mu> \<and>
             eval_ir L ir_pre \<mu> \<and>
             eval_ir L ir_post \<mu>"
proof -
  from chk obtain s_ast laws_ast s_pre laws_pre s_post laws_post where
    ok_ast: "sym_eval_ast ast = Some (s_ast, laws_ast)" and
    ok_pre: "sym_eval_ir ir_pre = Some (s_pre, laws_pre)" and
    ok_post: "sym_eval_ir ir_post = Some (s_post, laws_post)" and
    m1: "match_sym_scalar laws_ast laws_pre s_ast s_pre" and
    m2: "match_sym_scalar laws_pre laws_post s_pre s_post"
    by (auto simp: check_prog_eq_def check_prog_eq_result_def split: option.splits prod.splits if_splits)
  from sym_eval_ast_sound[OF wfl ok_ast]
  have sub_ast: "sym_leaves s_ast \<subseteq> {..<length laws_ast}"
    and dp_ast: "denote_p Map.empty Map.empty (interp_prog L ast) =
                 Some (out_law (table_of_laws L laws_ast) (sem_sym_scalar id s_ast))" by blast+
  from sym_eval_ir_sound[OF wfl ok_pre]
  have sub_pre: "sym_leaves s_pre \<subseteq> {..<length laws_pre}"
    and di_pre: "denote_ir L ir_pre =
                 Some (out_law (table_of_laws L laws_pre) (sem_sym_scalar id s_pre))" by blast+
  from sym_eval_ir_sound[OF wfl ok_post]
  have sub_post: "sym_leaves s_post \<subseteq> {..<length laws_post}"
    and di_post: "denote_ir L ir_post =
                  Some (out_law (table_of_laws L laws_post) (sem_sym_scalar id s_post))" by blast+
  from match_sym_scalar_sound[OF wfl sub_ast sub_pre m1]
       match_sym_scalar_sound[OF wfl sub_pre sub_post m2]
  have eq_law:
    "out_law (table_of_laws L laws_pre) (sem_sym_scalar id s_pre) =
     out_law (table_of_laws L laws_ast) (sem_sym_scalar id s_ast)"
    "out_law (table_of_laws L laws_post) (sem_sym_scalar id s_post) =
     out_law (table_of_laws L laws_ast) (sem_sym_scalar id s_ast)"
    by simp_all
  let ?\<mu> = "out_law (table_of_laws L laws_ast) (sem_sym_scalar id s_ast)"
  from dp_ast di_pre di_post eq_law
  show ?thesis
    by (intro exI[of _ ?\<mu>]) (simp add: A1_adequacy_p eval_ir_iff_denote_ir)
qed

end
