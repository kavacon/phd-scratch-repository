theory RegIR
  imports DistIR SyntaxCommon
begin

section \<open>Finite-Width Linear Register IR and Reversibility-Checked Semantics\<close>

text \<open>
  Defines the \<open>vreg\<close> register IR (\<open>reg_op\<close>, \<open>reg_prog\<close>), two's-complement
  signed bitwidth helpers (\<open>in_sbits\<close>, \<open>smod_bits\<close>), physical qubit pool
  cleanliness/disjointness invariants, mutation epochs, writer stacks,
  causal origins, strict reversibility-checked \<open>vreg.release\<close>, and the
  big-step denotational semantics \<open>denote_reg\<close> over \<open>wf_int_range_law_env\<close>.
\<close>

type_synonym reg_id = nat
type_synonym qubit_id = nat

datatype reg_binop = RAdd | RSub | RMul
datatype reg_inplace_op = RIAdd | RISub

fun binop_of_reg :: "reg_binop \<Rightarrow> binop" where
  "binop_of_reg RAdd = Add"
| "binop_of_reg RSub = Sub"
| "binop_of_reg RMul = Mul"

fun binop_of_inplace :: "reg_inplace_op \<Rightarrow> binop" where
  "binop_of_inplace RIAdd = Add"
| "binop_of_inplace RISub = Sub"

fun reg_binop_of_inplace :: "reg_inplace_op \<Rightarrow> reg_binop" where
  "reg_binop_of_inplace RIAdd = RAdd"
| "reg_binop_of_inplace RISub = RSub"

fun eval_int_binop :: "reg_binop \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "eval_int_binop RAdd a b = a + b"
| "eval_int_binop RSub a b = a - b"
| "eval_int_binop RMul a b = a * b"

lemma eval_int_binop_of_int:
  "strict_op (binop_of_reg bop) (Some (of_int a :: real)) (Some (of_int b)) =
   Some (of_int (eval_int_binop bop a b))"
  by (cases bop) (simp_all add: of_int_add of_int_diff of_int_mult)

lemma binop_of_inplace_eq:
  "binop_of_reg (reg_binop_of_inplace iop) = binop_of_inplace iop"
  by (cases iop) simp_all

datatype reg_op =
  VRPrepConst reg_id "qubit_id list" int nat
| VRPrepDist reg_id "qubit_id list" int int nat
| VRBinOp reg_binop reg_id "qubit_id list" reg_id reg_id nat
| VRInplace reg_inplace_op reg_id reg_id nat
| VRConstInplace reg_inplace_op reg_id int nat
| VRRelease reg_id

datatype reg_prog =
  RegProg nat "reg_op list" reg_id

section \<open>Signed Two's-Complement Bitwidth Arithmetic\<close>

definition smin_bits :: "nat \<Rightarrow> int" where
  "smin_bits w = - (2 ^ (w - 1))"

definition smax_bits :: "nat \<Rightarrow> int" where
  "smax_bits w = 2 ^ (w - 1) - 1"

definition in_sbits :: "nat \<Rightarrow> int \<Rightarrow> bool" where
  "in_sbits w x \<longleftrightarrow> w \<ge> 1 \<and> smin_bits w \<le> x \<and> x \<le> smax_bits w"

definition smod_bits :: "nat \<Rightarrow> int \<Rightarrow> int" where
  "smod_bits w x = ((x + 2 ^ (w - 1)) mod (2 ^ w)) - 2 ^ (w - 1)"

lemma two_pow_pred_twice:
  assumes "w \<ge> 1"
  shows "(2 :: int) ^ w = 2 * 2 ^ (w - 1)"
proof -
  from assms obtain k where "w = Suc k" by (cases w) auto
  then show ?thesis by simp
qed

lemma in_sbits_smod_bits[simp]:
  assumes "in_sbits w x"
  shows "smod_bits w x = x"
proof -
  from assms have w: "w \<ge> 1" and lo: "- (2 ^ (w - 1)) \<le> x" and hi: "x \<le> 2 ^ (w - 1) - 1"
    by (simp_all add: in_sbits_def smin_bits_def smax_bits_def)
  have "0 \<le> x + 2 ^ (w - 1)" and "x + 2 ^ (w - 1) < 2 ^ w"
    using lo hi two_pow_pred_twice[OF w] by linarith+
  then have "(x + 2 ^ (w - 1)) mod (2 ^ w) = x + 2 ^ (w - 1)"
    by (rule mod_pos_pos_trivial)
  then show ?thesis by (simp add: smod_bits_def)
qed

lemma smod_bits_in_sbits:
  assumes "w \<ge> 1"
  shows "in_sbits w (smod_bits w x)"
proof -
  have pos: "(2 :: int) ^ w > 0" by simp
  have "0 \<le> (x + 2 ^ (w - 1)) mod (2 ^ w)"
    and "(x + 2 ^ (w - 1)) mod (2 ^ w) < 2 ^ w"
    using pos by simp_all
  with assms two_pow_pred_twice[OF assms] show ?thesis
    by (auto simp: in_sbits_def smin_bits_def smax_bits_def smod_bits_def)
qed

lemma in_sbits_interval:
  assumes "in_sbits w lo" "in_sbits w hi" "lo \<le> x" "x \<le> hi"
  shows "in_sbits w x"
  using assms by (simp add: in_sbits_def)

section \<open>Integer-Domain Law Environments and Measurability Helpers\<close>

definition range_law_key :: "int \<Rightarrow> int \<Rightarrow> string" where
  "range_law_key lo hi = print_int lo @ ''..'' @ print_int hi"

definition wf_int_range_law_env :: "law_env \<Rightarrow> bool" where
  "wf_int_range_law_env L \<longleftrightarrow>
     wf_law_env L \<and>
     (\<forall>lo hi :: int. lo < hi \<longrightarrow>
        (AE x in L (range_law_key lo hi). \<exists>k :: int. lo \<le> k \<and> k < hi \<and> x = of_int k))"

lemma wf_int_range_law_env_imp_wf:
  "wf_int_range_law_env L \<Longrightarrow> wf_law_env L"
  by (simp add: wf_int_range_law_env_def)

lemma is_real_law_distr_pmf_of_int:
  assumes "AE k in measure_pmf p. lo \<le> (k :: int) \<and> k < hi"
    and "lo < hi"
  defines "\<nu> \<equiv> distr (measure_pmf p) borel of_int"
  shows "is_real_law \<nu>"
    and "AE x in \<nu>. \<exists>k :: int. lo \<le> k \<and> k < hi \<and> x = of_int k"
proof -
  have meas: "of_int \<in> measurable (measure_pmf p) borel" by simp
  have "prob_space (distr (measure_pmf p) borel of_int)"
    by (rule prob_space.prob_space_distr[OF prob_space_measure_pmf meas])
  then show "is_real_law \<nu>"
    unfolding is_real_law_def \<nu>_def by simp
  show "AE x in \<nu>. \<exists>k :: int. lo \<le> k \<and> k < hi \<and> x = of_int k"
    unfolding \<nu>_def
    by (subst AE_distr_iff[OF meas])
       (use assms(1) in \<open>auto simp: sets_measure_pmf_count_space intro: AE_mp\<close>)
qed

definition to_int_opt :: "real_err \<Rightarrow> int option" where
  "to_int_opt r =
     (case r of
        Some x \<Rightarrow> if \<exists>k::int. x = of_int k then Some (THE k. x = of_int k) else None
      | None \<Rightarrow> None)"

lemma to_int_opt_of_int[simp]:
  "to_int_opt (Some (of_int k)) = Some k"
  by (auto simp: to_int_opt_def)

lemma to_int_opt_None[simp]:
  "to_int_opt None = None"
  by (simp add: to_int_opt_def)

lemma range_of_int_borel:
  "(range (of_int :: int \<Rightarrow> real)) \<in> sets borel"
proof -
  have "countable (range (of_int :: int \<Rightarrow> real))" by simp
  then show ?thesis
    by (simp add: sets.countable)
qed

lemma measurable_to_int_opt[measurable]:
  "to_int_opt \<in> measurable real_err_M (count_space UNIV)"
proof (rule measurableI)
  fix x :: real_err
  show "to_int_opt x \<in> space (count_space UNIV)" by simp
next
  fix A :: "int option set"
  assume "A \<in> sets (count_space UNIV)"
  have pre_eq: "Some -` (to_int_opt -` A) =
    (\<Union>k \<in> {k. Some k \<in> A}. {of_int k}) \<union>
    (if None \<in> A then UNIV - range (of_int :: int \<Rightarrow> real) else {})"
  proof (intro set_eqI iffI)
    fix x :: real
    assume "x \<in> Some -` (to_int_opt -` A)"
    then have h: "to_int_opt (Some x) \<in> A" by simp
    show "x \<in> (\<Union>k \<in> {k. Some k \<in> A}. {of_int k}) \<union>
               (if None \<in> A then UNIV - range (of_int :: int \<Rightarrow> real) else {})"
    proof (cases "\<exists>k :: int. x = of_int k")
      case True
      then obtain k where "x = of_int k" by blast
      with h show ?thesis by simp
    next
      case False
      with h show ?thesis by (auto simp: to_int_opt_def)
    qed
  next
    fix x :: real
    assume "x \<in> (\<Union>k \<in> {k. Some k \<in> A}. {of_int k}) \<union>
                (if None \<in> A then UNIV - range (of_int :: int \<Rightarrow> real) else {})"
    then show "x \<in> Some -` (to_int_opt -` A)"
    proof
      assume "x \<in> (\<Union>k \<in> {k. Some k \<in> A}. {of_int k})"
      then obtain k where "Some k \<in> A" "x = of_int k" by blast
      then show ?thesis by simp
    next
      assume "x \<in> (if None \<in> A then UNIV - range (of_int :: int \<Rightarrow> real) else {})"
      then have "None \<in> A" "x \<notin> range (of_int :: int \<Rightarrow> real)"
        by (auto split: if_splits)
      then show ?thesis by (auto simp: to_int_opt_def)
    qed
  qed
  have c_part: "(\<Union>k \<in> {k. Some k \<in> A}. ({of_int k} :: real set)) \<in> sets borel"
    by (rule sets.countable_UN) (auto intro: borel_closed finite_imp_closed)
  have n_part: "(if None \<in> A then UNIV - range (of_int :: int \<Rightarrow> real) else {}) \<in> sets borel"
    using range_of_int_borel by (auto simp: sets.compl_sets)
  from c_part n_part pre_eq
  have "Some -` (to_int_opt -` A) \<in> sets borel" by (simp add: sets.Un)
  then show "to_int_opt -` A \<inter> space real_err_M \<in> sets real_err_M"
    by simp
qed

lemma measurable_map_option_of_int[measurable]:
  "map_option of_int \<in> measurable (count_space UNIV) real_err_M"
  by (rule measurableI) simp_all

lemma measurable_count_space_unary:
  assumes "g \<in> measurable M (count_space UNIV)"
  shows "(\<lambda>x. h (g x)) \<in> measurable M (count_space UNIV)"
  by (rule measurable_comp[OF assms, of h, unfolded comp_def]) simp

lemma measurable_count_space_binary:
  fixes g1 g2 :: "'a \<Rightarrow> int option"
    and h :: "int option \<Rightarrow> int option \<Rightarrow> int option"
  assumes g1: "g1 \<in> measurable M (count_space UNIV)"
    and g2: "g2 \<in> measurable M (count_space UNIV)"
  shows "(\<lambda>x. h (g1 x) (g2 x)) \<in> measurable M (count_space UNIV)"
proof (rule measurableI)
  fix x show "h (g1 x) (g2 x) \<in> space (count_space UNIV)" by simp
next
  fix A :: "int option set"
  let ?S = "{p :: int option \<times> int option. h (fst p) (snd p) \<in> A}"
  have pre: "(\<lambda>x. h (g1 x) (g2 x)) -` A \<inter> space M =
             (\<Union>p \<in> ?S. (g1 -` {fst p} \<inter> space M) \<inter> (g2 -` {snd p} \<inter> space M))"
    by auto
  have cs: "countable ?S" by simp
  have mem: "\<And>p. p \<in> ?S \<Longrightarrow> (g1 -` {fst p} \<inter> space M) \<inter> (g2 -` {snd p} \<inter> space M) \<in> sets M"
    using measurable_sets[OF g1, of "{_}"] measurable_sets[OF g2, of "{_}"]
    by (simp add: sets.Int)
  have u_sets: "(\<Union>p \<in> ?S. (g1 -` {fst p} \<inter> space M) \<inter> (g2 -` {snd p} \<inter> space M)) \<in> sets M"
    using cs mem by (intro sets.countable_UN) auto
  with pre show "(\<lambda>x. h (g1 x) (g2 x)) -` A \<inter> space M \<in> sets M" by simp
qed

section \<open>Physical Qubit Pool, Ownership, Mutation Epochs, and \<open>denote_reg\<close>\<close>

datatype reg_entry =
  RegEntry
    (re_qubits: "qubit_id list")
    (re_width: nat)
    (re_val: "outcome \<Rightarrow> int option")
    (re_is_rv: bool)
    (re_epoch: nat)
    (re_writers: "(reg_id \<times> nat) list")
    (re_prepared: bool)
    (re_origins: "reg_id set")

datatype reg_state =
  RegState
    (rs_pool: nat)
    (rs_free: "qubit_id set")
    (rs_regs: "reg_id \<Rightarrow> reg_entry option")
    (rs_released: "reg_id set")
    (rs_table: law_table)

definition init_reg_state :: "nat \<Rightarrow> reg_state" where
  "init_reg_state pool = RegState pool {..<pool} Map.empty {} Map.empty"

definition reg_entry_scalar :: "reg_entry \<Rightarrow> scalar_val" where
  "reg_entry_scalar e =
     (if re_is_rv e then SRV (\<lambda>\<omega>. map_option of_int (re_val e \<omega>))
      else SReal (map_option of_int (re_val e (\<lambda>_. None))))"

definition reg_qubits_ok :: "reg_state \<Rightarrow> qubit_id list \<Rightarrow> nat \<Rightarrow> bool" where
  "reg_qubits_ok st qs w \<longleftrightarrow>
     w \<ge> 1 \<and> length qs = w \<and> distinct qs \<and> set qs \<subseteq> rs_free st \<and> set qs \<subseteq> {..<rs_pool st}"

definition reg_fresh :: "reg_state \<Rightarrow> reg_id \<Rightarrow> bool" where
  "reg_fresh st r \<longleftrightarrow> r \<notin> dom (rs_regs st) \<and> r \<notin> rs_released st"

definition reg_writers_intact :: "(reg_id \<Rightarrow> reg_entry option) \<Rightarrow> (reg_id \<times> nat) list \<Rightarrow> bool" where
  "reg_writers_intact regs ws \<longleftrightarrow>
     (\<forall>(inp, ep) \<in> set ws. \<exists>ei. regs inp = Some ei \<and> re_epoch ei = ep)"

definition reg_no_live_dependents :: "(reg_id \<Rightarrow> reg_entry option) \<Rightarrow> reg_id \<Rightarrow> bool" where
  "reg_no_live_dependents regs r \<longleftrightarrow>
     (\<forall>d ed. d \<noteq> r \<longrightarrow> regs d = Some ed \<longrightarrow> r \<notin> re_origins ed)"

definition reg_release_ok :: "reg_state \<Rightarrow> reg_id \<Rightarrow> reg_id \<Rightarrow> reg_entry \<Rightarrow> bool" where
  "reg_release_ok st ret_reg r er \<longleftrightarrow>
     r \<noteq> ret_reg \<and>
     reg_writers_intact (rs_regs st) (re_writers er) \<and>
     (re_prepared er \<longrightarrow> reg_no_live_dependents (rs_regs st) r)"

definition apply_int_binop :: "reg_binop \<Rightarrow> nat \<Rightarrow> (outcome \<Rightarrow> int option) \<Rightarrow> (outcome \<Rightarrow> int option) \<Rightarrow> (outcome \<Rightarrow> int option)" where
  "apply_int_binop bop w f1 f2 \<omega> =
     (case (f1 \<omega>, f2 \<omega>) of
        (Some a, Some b) \<Rightarrow> Some (smod_bits w (eval_int_binop bop a b))
      | _ \<Rightarrow> None)"

definition denote_reg_op :: "law_env \<Rightarrow> reg_id \<Rightarrow> reg_state \<Rightarrow> reg_op \<Rightarrow> reg_state option" where
  "denote_reg_op L ret_reg st op =
     (case op of
        VRPrepConst r qs v w \<Rightarrow>
          if reg_fresh st r \<and> reg_qubits_ok st qs w
          then Some (RegState (rs_pool st) (rs_free st - set qs)
                              ((rs_regs st)(r \<mapsto> RegEntry qs w (\<lambda>_. Some (smod_bits w v)) False 0 [] False {}))
                              (rs_released st) (rs_table st))
          else None
      | VRPrepDist r qs lo hi w \<Rightarrow>
          if reg_fresh st r \<and> reg_qubits_ok st qs w \<and> lo < hi \<and> is_real_law (L (range_law_key lo hi))
          then let s = fresh_inst (rs_table st);
                   val_f = (\<lambda>\<omega>. map_option (smod_bits w) (to_int_opt (\<omega> s)));
                   \<Sigma>' = (rs_table st)(s \<mapsto> embed_real_law (L (range_law_key lo hi)))
               in Some (RegState (rs_pool st) (rs_free st - set qs)
                                 ((rs_regs st)(r \<mapsto> RegEntry qs w val_f True 0 [] True {r}))
                                 (rs_released st) \<Sigma>')
          else None
      | VRBinOp bop dst qs lhs rhs w \<Rightarrow>
          if reg_fresh st dst \<and> reg_qubits_ok st qs w
          then (case (rs_regs st lhs, rs_regs st rhs) of
                  (Some el, Some er) \<Rightarrow>
                    let val_f = apply_int_binop bop w (re_val el) (re_val er);
                        ws = [(lhs, re_epoch el), (rhs, re_epoch er)];
                        orgs = re_origins el \<union> re_origins er
                    in Some (RegState (rs_pool st) (rs_free st - set qs)
                                      ((rs_regs st)(dst \<mapsto> RegEntry qs w val_f (re_is_rv el \<or> re_is_rv er) 0 ws False orgs))
                                      (rs_released st) (rs_table st))
                | _ \<Rightarrow> None)
          else None
      | VRInplace iop target amount w \<Rightarrow>
          if w \<ge> 1 \<and> target \<noteq> amount
          then (case (rs_regs st target, rs_regs st amount) of
                  (Some et, Some ea) \<Rightarrow>
                    if re_width et = w
                    then let val_f = apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea);
                             ws = (amount, re_epoch ea) # re_writers et;
                             orgs = re_origins et \<union> re_origins ea;
                             et' = RegEntry (re_qubits et) w val_f (re_is_rv et \<or> re_is_rv ea)
                                            (re_epoch et + 1) ws (re_prepared et) orgs
                         in Some (RegState (rs_pool st) (rs_free st) ((rs_regs st)(target \<mapsto> et'))
                                           (rs_released st) (rs_table st))
                    else None
                | _ \<Rightarrow> None)
          else None
      | VRConstInplace iop target c w \<Rightarrow>
          if w \<ge> 1
          then (case rs_regs st target of
                  Some et \<Rightarrow>
                    if re_width et = w
                    then let val_f = apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c);
                             et' = RegEntry (re_qubits et) w val_f (re_is_rv et)
                                            (re_epoch et + 1) (re_writers et) (re_prepared et) (re_origins et)
                         in Some (RegState (rs_pool st) (rs_free st) ((rs_regs st)(target \<mapsto> et'))
                                           (rs_released st) (rs_table st))
                    else None
                | None \<Rightarrow> None)
          else None
      | VRRelease r \<Rightarrow>
          (case rs_regs st r of
             Some er \<Rightarrow>
               if reg_release_ok st ret_reg r er
               then Some (RegState (rs_pool st) (rs_free st \<union> set (re_qubits er))
                                   ((rs_regs st)(r := None)) (insert r (rs_released st)) (rs_table st))
               else None
           | None \<Rightarrow> None))"

fun denote_reg_ops :: "law_env \<Rightarrow> reg_id \<Rightarrow> reg_state \<Rightarrow> reg_op list \<Rightarrow> reg_state option" where
  "denote_reg_ops _ _ st [] = Some st"
| "denote_reg_ops L ret_reg st (op # ops) =
     (case denote_reg_op L ret_reg st op of
        None \<Rightarrow> None
      | Some st' \<Rightarrow> denote_reg_ops L ret_reg st' ops)"

definition denote_reg :: "law_env \<Rightarrow> reg_prog \<Rightarrow> real_err measure option" where
  "denote_reg L p =
     (case p of
        RegProg pool ops ret_reg \<Rightarrow>
          (case denote_reg_ops L ret_reg (init_reg_state pool) ops of
             None \<Rightarrow> None
           | Some st \<Rightarrow>
               (case rs_regs st ret_reg of
                  None \<Rightarrow> None
                | Some entry \<Rightarrow> Some (out_law (rs_table st) (reg_entry_scalar entry)))))"

section \<open>Pool Invariant and Measurability Preservation\<close>

definition reads_only_int_rv :: "nat set \<Rightarrow> (outcome \<Rightarrow> int option) \<Rightarrow> bool" where
  "reads_only_int_rv T f \<longleftrightarrow> (\<forall>\<omega> \<omega>'. restrict \<omega> T = restrict \<omega>' T \<longrightarrow> f \<omega> = f \<omega>')"

lemma reads_only_int_rv_const[simp]:
  "reads_only_int_rv T (\<lambda>_. c)"
  by (simp add: reads_only_int_rv_def)

lemma reads_only_int_rv_mono:
  assumes "reads_only_int_rv T f" and "T \<subseteq> T'"
  shows "reads_only_int_rv T' f"
proof -
  { fix \<omega> \<omega>' :: outcome assume eq: "restrict \<omega> T' = restrict \<omega>' T'"
    have "restrict \<omega> T = restrict \<omega>' T"
    proof (intro ext)
      fix i show "restrict \<omega> T i = restrict \<omega>' T i"
        using fun_cong[OF eq, of i] \<open>T \<subseteq> T'\<close> by (cases "i \<in> T") auto
    qed
    with assms(1) have "f \<omega> = f \<omega>'" unfolding reads_only_int_rv_def by blast }
  then show ?thesis unfolding reads_only_int_rv_def by blast
qed

lemma reads_only_int_rv_dist[simp]:
  "s \<in> T \<Longrightarrow> reads_only_int_rv T (\<lambda>\<omega>. g (\<omega> s))"
  unfolding reads_only_int_rv_def
  by (metis restrict_apply')

lemma reads_only_int_rv_binop:
  "reads_only_int_rv T f1 \<Longrightarrow> reads_only_int_rv T f2 \<Longrightarrow>
   reads_only_int_rv T (apply_int_binop bop w f1 f2)"
  unfolding reads_only_int_rv_def apply_int_binop_def by metis

lemma reads_only_int_rv_imp_reads_only_rv:
  "reads_only_int_rv T f \<Longrightarrow> reads_only_rv T (\<lambda>\<omega>. map_option of_int (f \<omega>))"
  unfolding reads_only_int_rv_def reads_only_rv_def by metis

definition wf_reg_state :: "reg_state \<Rightarrow> bool" where
  "wf_reg_state st \<longleftrightarrow>
     wf_table (rs_table st) \<and>
     finite (dom (rs_regs st)) \<and>
     rs_free st \<subseteq> {..<rs_pool st} \<and>
     dom (rs_regs st) \<inter> rs_released st = {} \<and>
     (\<forall>r er. rs_regs st r = Some er \<longrightarrow>
        re_width er \<ge> 1 \<and>
        length (re_qubits er) = re_width er \<and>
        distinct (re_qubits er) \<and>
        set (re_qubits er) \<subseteq> {..<rs_pool st} \<and>
        set (re_qubits er) \<inter> rs_free st = {} \<and>
        (\<forall>r' er'. r \<noteq> r' \<longrightarrow> rs_regs st r' = Some er' \<longrightarrow>
           set (re_qubits er) \<inter> set (re_qubits er') = {}) \<and>
        reads_only_int_rv (dom (rs_table st)) (re_val er) \<and>
        (\<lambda>\<omega>. map_option of_int (re_val er \<omega>)) \<in> measurable (P_table (rs_table st)) real_err_M \<and>
        is_rv (\<lambda>\<omega>. map_option of_int (re_val er \<omega>)))"

lemma wf_reg_state_init[simp]:
  "wf_reg_state (init_reg_state pool)"
  by (auto simp: wf_reg_state_def init_reg_state_def)

lemma is_rv_of_count_space_factor:
  assumes "finite T"
    and "g \<in> measurable (PiM T (\<lambda>_. real_err_M)) (count_space UNIV)"
    and "\<forall>\<omega>. f \<omega> = g (restrict \<omega> T)"
  shows "is_rv (\<lambda>\<omega>. map_option of_int (f \<omega>))"
    and "reads_only_rv T (\<lambda>\<omega>. map_option of_int (f \<omega>))"
proof -
  let ?g' = "\<lambda>y. map_option of_int (g y)"
  have gm: "?g' \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M"
    by (rule measurable_comp[OF assms(2) measurable_map_option_of_int, unfolded comp_def])
  have eq: "\<forall>\<omega>. map_option of_int (f \<omega>) = ?g' (restrict \<omega> T)"
    using assms(3) by simp
  show "is_rv (\<lambda>\<omega>. map_option of_int (f \<omega>))"
    unfolding is_rv_def using assms(1) gm eq by blast
  show "reads_only_rv T (\<lambda>\<omega>. map_option of_int (f \<omega>))"
    unfolding reads_only_rv_def using assms(3) by simp
qed

lemma wf_reg_entry_const:
  "reads_only_int_rv T (\<lambda>_. Some c) \<and>
   (\<lambda>\<omega>. map_option of_int ((\<lambda>_. Some c) \<omega>)) \<in> measurable (P_table \<Sigma>) real_err_M \<and>
   is_rv (\<lambda>\<omega>. map_option of_int ((\<lambda>_. Some c) \<omega>))"
proof -
  have m1: "(\<lambda>_. Some (of_int c :: real)) \<in> measurable (P_table \<Sigma>) real_err_M"
    by (rule measurable_const) simp
  have m2: "(\<lambda>_. Some (of_int c :: real)) \<in> measurable (PiM {} (\<lambda>_. real_err_M)) real_err_M"
    by (rule measurable_const) simp
  have rv: "is_rv (\<lambda>_. Some (of_int c :: real))"
    unfolding is_rv_def using m2 by (intro exI[of _ "{}"] exI[of _ "\<lambda>_. Some (of_int c)"]) simp
  show ?thesis using m1 rv by simp
qed

lemma wf_reg_entry_dist:
  assumes wft: "wf_table \<Sigma>"
  shows "is_rv (\<lambda>\<omega>. map_option of_int (map_option (smod_bits w) (to_int_opt (\<omega> s)))) \<and>
         (\<lambda>\<omega>. map_option of_int (map_option (smod_bits w) (to_int_opt (\<omega> s))))
           \<in> measurable (P_table \<Sigma>) real_err_M"
proof -
  let ?g = "\<lambda>y :: nat \<Rightarrow> real_err. map_option (smod_bits w) (to_int_opt (y s))"
  have ys: "(\<lambda>y :: nat \<Rightarrow> real_err. y s) \<in> measurable (PiM {s} (\<lambda>_. real_err_M)) real_err_M"
    by (rule measurable_component_singleton) simp
  have gm: "?g \<in> measurable (PiM {s} (\<lambda>_. real_err_M)) (count_space UNIV)"
    by (rule measurable_count_space_unary[OF measurable_comp[OF ys measurable_to_int_opt, unfolded comp_def]])
  from is_rv_of_count_space_factor[OF _ gm, of "\<lambda>\<omega>. map_option (smod_bits w) (to_int_opt (\<omega> s))"]
  have rv: "is_rv (\<lambda>\<omega>. map_option of_int (map_option (smod_bits w) (to_int_opt (\<omega> s))))"
    by simp
  moreover from is_rv_measurable_P_table[OF wft this]
  have m: "(\<lambda>\<omega>. map_option of_int (map_option (smod_bits w) (to_int_opt (\<omega> s))))
             \<in> measurable (P_table \<Sigma>) real_err_M" .
  ultimately show ?thesis by blast
qed

lemma wf_reg_entry_binop:
  assumes wft: "wf_table \<Sigma>"
    and ro1: "reads_only_int_rv (dom \<Sigma>) f1"
    and ro2: "reads_only_int_rv (dom \<Sigma>) f2"
    and rv1: "is_rv (\<lambda>\<omega>. map_option of_int (f1 \<omega>))"
    and rv2: "is_rv (\<lambda>\<omega>. map_option of_int (f2 \<omega>))"
  shows "reads_only_int_rv (dom \<Sigma>) (apply_int_binop bop w f1 f2) \<and>
         (\<lambda>\<omega>. map_option of_int (apply_int_binop bop w f1 f2 \<omega>)) \<in> measurable (P_table \<Sigma>) real_err_M \<and>
         is_rv (\<lambda>\<omega>. map_option of_int (apply_int_binop bop w f1 f2 \<omega>))"
proof -
  from reads_only_int_rv_binop[OF ro1 ro2, of bop w]
  have ro': "reads_only_int_rv (dom \<Sigma>) (apply_int_binop bop w f1 f2)" .
  from rv1 obtain T1 g1 where f1: "finite T1"
    and g1m: "g1 \<in> measurable (PiM T1 (\<lambda>_. real_err_M)) real_err_M"
    and g1eq: "\<forall>\<omega>. map_option of_int (f1 \<omega>) = g1 (restrict \<omega> T1)"
    unfolding is_rv_def by blast
  from rv2 obtain T2 g2 where f2: "finite T2"
    and g2m: "g2 \<in> measurable (PiM T2 (\<lambda>_. real_err_M)) real_err_M"
    and g2eq: "\<forall>\<omega>. map_option of_int (f2 \<omega>) = g2 (restrict \<omega> T2)"
    unfolding is_rv_def by blast
  let ?T = "T1 \<union> T2"
  have finT: "finite ?T" using f1 f2 by simp
  have r1: "(\<lambda>y. restrict y T1) \<in> measurable (PiM ?T (\<lambda>_. real_err_M)) (PiM T1 (\<lambda>_. real_err_M))"
    by (rule measurable_restrict_subset) auto
  have r2: "(\<lambda>y. restrict y T2) \<in> measurable (PiM ?T (\<lambda>_. real_err_M)) (PiM T2 (\<lambda>_. real_err_M))"
    by (rule measurable_restrict_subset) auto
  let ?h1 = "\<lambda>y. to_int_opt (g1 (restrict y T1))"
  let ?h2 = "\<lambda>y. to_int_opt (g2 (restrict y T2))"
  have hm1: "?h1 \<in> measurable (PiM ?T (\<lambda>_. real_err_M)) (count_space UNIV)"
    by (rule measurable_comp[OF measurable_comp[OF r1 g1m] measurable_to_int_opt, unfolded comp_def])
  have hm2: "?h2 \<in> measurable (PiM ?T (\<lambda>_. real_err_M)) (count_space UNIV)"
    by (rule measurable_comp[OF measurable_comp[OF r2 g2m] measurable_to_int_opt, unfolded comp_def])
  let ?comb = "\<lambda>a b. case (a, b) of (Some x, Some y) \<Rightarrow> Some (smod_bits w (eval_int_binop bop x y)) | _ \<Rightarrow> None"
  let ?g = "\<lambda>y. ?comb (?h1 y) (?h2 y)"
  have gm: "?g \<in> measurable (PiM ?T (\<lambda>_. real_err_M)) (count_space UNIV)"
    by (rule measurable_count_space_binary[OF hm1 hm2])
  have eq1: "restrict (restrict \<omega> ?T) T1 = restrict \<omega> T1" by (auto simp: restrict_def)
  have eq2: "restrict (restrict \<omega> ?T) T2 = restrict \<omega> T2" by (auto simp: restrict_def)
  have eq_f: "\<forall>\<omega>. apply_int_binop bop w f1 f2 \<omega> = ?g (restrict \<omega> ?T)"
  proof
    fix \<omega>
    have "to_int_opt (g1 (restrict (restrict \<omega> ?T) T1)) = f1 \<omega>"
      using g1eq[rule_format, of \<omega>, THEN sym] eq1 by (cases "f1 \<omega>"; simp)
    moreover have "to_int_opt (g2 (restrict (restrict \<omega> ?T) T2)) = f2 \<omega>"
      using g2eq[rule_format, of \<omega>, THEN sym] eq2 by (cases "f2 \<omega>"; simp)
    ultimately show "apply_int_binop bop w f1 f2 \<omega> = ?g (restrict \<omega> ?T)"
      by (simp add: apply_int_binop_def)
  qed
  from is_rv_of_count_space_factor[OF finT gm eq_f]
  have rv': "is_rv (\<lambda>\<omega>. map_option of_int (apply_int_binop bop w f1 f2 \<omega>))" by blast
  from is_rv_measurable_P_table[OF wft rv'] ro' rv'
  show ?thesis by blast
qed

lemma wf_reg_state_alloc:
  assumes wfr: "wf_reg_state st"
    and wft': "wf_table \<Sigma>'"
    and dom_sub: "dom (rs_table st) \<subseteq> dom \<Sigma>'"
    and fr: "reg_fresh st r"
    and qok: "reg_qubits_ok st (re_qubits er_new) (re_width er_new)"
    and new_ro: "reads_only_int_rv (dom \<Sigma>') (re_val er_new)"
    and new_m: "(\<lambda>\<omega>. map_option of_int (re_val er_new \<omega>)) \<in> measurable (P_table \<Sigma>') real_err_M"
    and new_rv: "is_rv (\<lambda>\<omega>. map_option of_int (re_val er_new \<omega>))"
  shows "wf_reg_state (RegState (rs_pool st) (rs_free st - set (re_qubits er_new))
                                ((rs_regs st)(r \<mapsto> er_new)) (rs_released st) \<Sigma>')"
proof -
  from wfr have fin: "finite (dom (rs_regs st))"
    and fsub: "rs_free st \<subseteq> {..<rs_pool st}"
    and disj_rel: "dom (rs_regs st) \<inter> rs_released st = {}"
    and regs_ok: "\<And>ra er. rs_regs st ra = Some er \<Longrightarrow>
        re_width er \<ge> 1 \<and> length (re_qubits er) = re_width er \<and> distinct (re_qubits er) \<and>
        set (re_qubits er) \<subseteq> {..<rs_pool st} \<and> set (re_qubits er) \<inter> rs_free st = {} \<and>
        (\<forall>r' er'. ra \<noteq> r' \<longrightarrow> rs_regs st r' = Some er' \<longrightarrow>
           set (re_qubits er) \<inter> set (re_qubits er') = {}) \<and>
        reads_only_int_rv (dom (rs_table st)) (re_val er) \<and>
        (\<lambda>\<omega>. map_option of_int (re_val er \<omega>)) \<in> measurable (P_table (rs_table st)) real_err_M \<and>
        is_rv (\<lambda>\<omega>. map_option of_int (re_val er \<omega>))"
    unfolding wf_reg_state_def by blast+
  have entry_ok: "re_width er \<ge> 1 \<and> length (re_qubits er) = re_width er \<and> distinct (re_qubits er) \<and>
      set (re_qubits er) \<subseteq> {..<rs_pool st} \<and> set (re_qubits er) \<inter> (rs_free st - set (re_qubits er_new)) = {} \<and>
      (\<forall>r' er'. ra \<noteq> r' \<longrightarrow> ((rs_regs st)(r \<mapsto> er_new)) r' = Some er' \<longrightarrow>
         set (re_qubits er) \<inter> set (re_qubits er') = {}) \<and>
      reads_only_int_rv (dom \<Sigma>') (re_val er) \<and>
      (\<lambda>\<omega>. map_option of_int (re_val er \<omega>)) \<in> measurable (P_table \<Sigma>') real_err_M \<and>
      is_rv (\<lambda>\<omega>. map_option of_int (re_val er \<omega>))"
    if hra: "((rs_regs st)(r \<mapsto> er_new)) ra = Some er" for ra er
  proof (cases "ra = r")
    case True
    with hra have er_eq: "er = er_new" by simp
    have disj_other: "set (re_qubits er_new) \<inter> set (re_qubits er') = {}"
      if ne: "ra \<noteq> r'" and hr': "((rs_regs st)(r \<mapsto> er_new)) r' = Some er'" for r' er'
    proof -
      from ne True hr' have "rs_regs st r' = Some er'" by simp
      from regs_ok[OF this] qok show ?thesis by (auto simp: reg_qubits_ok_def)
    qed
    show ?thesis
      using er_eq qok disj_other new_ro new_m new_rv
      by (auto simp: reg_qubits_ok_def)
  next
    case False
    with hra have hra_old: "rs_regs st ra = Some er" by simp
    from regs_ok[OF hra_old] have old_ok:
      "re_width er \<ge> 1" "length (re_qubits er) = re_width er" "distinct (re_qubits er)"
      "set (re_qubits er) \<subseteq> {..<rs_pool st}" "set (re_qubits er) \<inter> rs_free st = {}"
      "reads_only_int_rv (dom (rs_table st)) (re_val er)"
      "is_rv (\<lambda>\<omega>. map_option of_int (re_val er \<omega>))" by blast+
    have disj_other: "set (re_qubits er) \<inter> set (re_qubits er') = {}"
      if ne: "ra \<noteq> r'" and hr': "((rs_regs st)(r \<mapsto> er_new)) r' = Some er'" for r' er'
    proof (cases "r' = r")
      case True
      with hr' old_ok(5) qok show ?thesis by (auto simp: reg_qubits_ok_def)
    next
      case False
      with hr' have "rs_regs st r' = Some er'" by simp
      with regs_ok[OF hra_old] ne show ?thesis by blast
    qed
    have ro': "reads_only_int_rv (dom \<Sigma>') (re_val er)"
      by (rule reads_only_int_rv_mono[OF old_ok(6) dom_sub])
    have meas': "(\<lambda>\<omega>. map_option of_int (re_val er \<omega>)) \<in> measurable (P_table \<Sigma>') real_err_M"
      by (rule is_rv_measurable_P_table[OF wft' old_ok(7)])
    show ?thesis
      using old_ok disj_other ro' meas' by blast
  qed
  from wft' fin fsub disj_rel fr entry_ok
  show ?thesis unfolding wf_reg_state_def by (auto simp: reg_fresh_def)
qed

lemma denote_reg_op_preserves_wf:
  assumes "wf_reg_state st"
    and "denote_reg_op L ret_reg st op = Some st'"
  shows "wf_reg_state st'"
proof -
  from assms(1) have wft: "wf_table (rs_table st)"
    and fin: "finite (dom (rs_regs st))"
    and fsub: "rs_free st \<subseteq> {..<rs_pool st}"
    and disj_rel: "dom (rs_regs st) \<inter> rs_released st = {}"
    and regs_ok: "\<forall>r er. rs_regs st r = Some er \<longrightarrow>
        re_width er \<ge> 1 \<and> length (re_qubits er) = re_width er \<and> distinct (re_qubits er) \<and>
        set (re_qubits er) \<subseteq> {..<rs_pool st} \<and> set (re_qubits er) \<inter> rs_free st = {} \<and>
        (\<forall>r' er'. r \<noteq> r' \<longrightarrow> rs_regs st r' = Some er' \<longrightarrow>
           set (re_qubits er) \<inter> set (re_qubits er') = {}) \<and>
        reads_only_int_rv (dom (rs_table st)) (re_val er) \<and>
        (\<lambda>\<omega>. map_option of_int (re_val er \<omega>)) \<in> measurable (P_table (rs_table st)) real_err_M \<and>
        is_rv (\<lambda>\<omega>. map_option of_int (re_val er \<omega>))"
    unfolding wf_reg_state_def by blast+
  show ?thesis
  proof (cases op)
    case (VRPrepConst r qs v w)
    with assms(2) have fr: "reg_fresh st r" and qok: "reg_qubits_ok st qs w"
      and st'_eq: "st' = RegState (rs_pool st) (rs_free st - set qs)
                                  ((rs_regs st)(r \<mapsto> RegEntry qs w (\<lambda>_. Some (smod_bits w v)) False 0 [] False {}))
                                  (rs_released st) (rs_table st)"
      by (auto simp: denote_reg_op_def Let_def split: if_splits)
    from wf_reg_entry_const[of "dom (rs_table st)" "smod_bits w v" "rs_table st"]
    have c_ro: "reads_only_int_rv (dom (rs_table st)) (\<lambda>_. Some (smod_bits w v))"
      and c_m: "(\<lambda>\<omega>. map_option of_int ((\<lambda>_. Some (smod_bits w v)) \<omega>)) \<in> measurable (P_table (rs_table st)) real_err_M"
      and c_rv: "is_rv (\<lambda>\<omega>. map_option of_int ((\<lambda>_. Some (smod_bits w v)) \<omega>))" by blast+
    show ?thesis
      using wf_reg_state_alloc[OF assms(1) wft subset_refl fr,
              of "RegEntry qs w (\<lambda>_. Some (smod_bits w v)) False 0 [] False {}"]
        st'_eq qok c_ro c_m c_rv
      by simp
  next
    case (VRPrepDist r qs lo hi w)
    with assms(2) have fr: "reg_fresh st r" and qok: "reg_qubits_ok st qs w"
      and lohi: "lo < hi" and law: "is_real_law (L (range_law_key lo hi))"
      and st'_eq: "st' = (let s = fresh_inst (rs_table st);
                              val_f = (\<lambda>\<omega>. map_option (smod_bits w) (to_int_opt (\<omega> s)));
                              \<Sigma>' = (rs_table st)(s \<mapsto> embed_real_law (L (range_law_key lo hi)))
                          in RegState (rs_pool st) (rs_free st - set qs)
                                      ((rs_regs st)(r \<mapsto> RegEntry qs w val_f True 0 [] True {r}))
                                      (rs_released st) \<Sigma>')"
      by (auto simp: denote_reg_op_def Let_def split: if_splits)
    let ?s = "fresh_inst (rs_table st)"
    let ?\<Sigma>' = "(rs_table st)(?s \<mapsto> embed_real_law (L (range_law_key lo hi)))"
    from wft have fin_t: "finite (dom (rs_table st))" unfolding wf_table_def by simp
    from fresh_inst_notin_dom[OF fin_t] have s_fresh: "?s \<notin> dom (rs_table st)" .
    from wft law have wft': "wf_table ?\<Sigma>'"
      by (auto simp: wf_table_def is_err_law_embed_real_law)
    have sub_dom: "dom (rs_table st) \<subseteq> dom ?\<Sigma>'" by auto
    from wf_reg_entry_dist[OF wft', of w ?s]
    have d_rv: "is_rv (\<lambda>\<omega>. map_option of_int (map_option (smod_bits w) (to_int_opt (\<omega> ?s))))"
      and d_m: "(\<lambda>\<omega>. map_option of_int (map_option (smod_bits w) (to_int_opt (\<omega> ?s))))
                  \<in> measurable (P_table ?\<Sigma>') real_err_M" by blast+
    have d_ro: "reads_only_int_rv (dom ?\<Sigma>') (\<lambda>\<omega>. map_option (smod_bits w) (to_int_opt (\<omega> ?s)))"
      by (rule reads_only_int_rv_dist) simp
    show ?thesis
      using wf_reg_state_alloc[OF assms(1) wft' sub_dom fr,
              of "RegEntry qs w (\<lambda>\<omega>. map_option (smod_bits w) (to_int_opt (\<omega> ?s))) True 0 [] True {r}"]
        st'_eq qok d_ro d_m d_rv
      by (simp add: Let_def)
  next
    case (VRBinOp bop dst qs lhs rhs w)
    with assms(2) obtain el er where
      fr: "reg_fresh st dst" and qok: "reg_qubits_ok st qs w" and
      hl: "rs_regs st lhs = Some el" and hr: "rs_regs st rhs = Some er" and
      st'_eq: "st' = RegState (rs_pool st) (rs_free st - set qs)
                              ((rs_regs st)(dst \<mapsto> RegEntry qs w (apply_int_binop bop w (re_val el) (re_val er))
                                                             (re_is_rv el \<or> re_is_rv er) 0
                                                             [(lhs, re_epoch el), (rhs, re_epoch er)] False
                                                             (re_origins el \<union> re_origins er)))
                              (rs_released st) (rs_table st)"
      by (auto simp: denote_reg_op_def Let_def split: if_splits option.splits)
    from regs_ok hl hr have
      rol: "reads_only_int_rv (dom (rs_table st)) (re_val el)" and
      ror: "reads_only_int_rv (dom (rs_table st)) (re_val er)" and
      rvl: "is_rv (\<lambda>\<omega>. map_option of_int (re_val el \<omega>))" and
      rvr: "is_rv (\<lambda>\<omega>. map_option of_int (re_val er \<omega>))" by blast+
    from wf_reg_entry_binop[OF wft rol ror rvl rvr, of bop w]
    have b_ro: "reads_only_int_rv (dom (rs_table st)) (apply_int_binop bop w (re_val el) (re_val er))"
      and b_m: "(\<lambda>\<omega>. map_option of_int (apply_int_binop bop w (re_val el) (re_val er) \<omega>))
                  \<in> measurable (P_table (rs_table st)) real_err_M"
      and b_rv: "is_rv (\<lambda>\<omega>. map_option of_int (apply_int_binop bop w (re_val el) (re_val er) \<omega>))" by blast+
    show ?thesis
      using wf_reg_state_alloc[OF assms(1) wft subset_refl fr,
              of "RegEntry qs w (apply_int_binop bop w (re_val el) (re_val er))
                           (re_is_rv el \<or> re_is_rv er) 0
                           [(lhs, re_epoch el), (rhs, re_epoch er)] False
                           (re_origins el \<union> re_origins er)"]
        st'_eq qok b_ro b_m b_rv
      by simp
  next
    case (VRInplace iop target amount w)
    with assms(2) obtain et ea where
      w1: "w \<ge> 1" and ne: "target \<noteq> amount" and
      ht: "rs_regs st target = Some et" and ha: "rs_regs st amount = Some ea" and
      wt: "re_width et = w" and
      st'_eq: "st' = RegState (rs_pool st) (rs_free st)
                              ((rs_regs st)(target \<mapsto> RegEntry (re_qubits et) w
                                (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea))
                                (re_is_rv et \<or> re_is_rv ea) (re_epoch et + 1)
                                ((amount, re_epoch ea) # re_writers et) (re_prepared et)
                                (re_origins et \<union> re_origins ea)))
                              (rs_released st) (rs_table st)"
      by (auto simp: denote_reg_op_def Let_def split: if_splits option.splits)
    from regs_ok ht ha have
      rot: "reads_only_int_rv (dom (rs_table st)) (re_val et)" and
      roa: "reads_only_int_rv (dom (rs_table st)) (re_val ea)" and
      rvt: "is_rv (\<lambda>\<omega>. map_option of_int (re_val et \<omega>))" and
      rva: "is_rv (\<lambda>\<omega>. map_option of_int (re_val ea \<omega>))" by blast+
    from wf_reg_entry_binop[OF wft rot roa rvt rva, of "reg_binop_of_inplace iop" w]
    have b_ok: "reads_only_int_rv (dom (rs_table st)) (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea)) \<and>
                (\<lambda>\<omega>. map_option of_int (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea) \<omega>))
                  \<in> measurable (P_table (rs_table st)) real_err_M \<and>
                is_rv (\<lambda>\<omega>. map_option of_int (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea) \<omega>))" .
    from ht have dom_eq: "dom ((rs_regs st)(target \<mapsto> e)) = dom (rs_regs st)" for e by auto
    show ?thesis
      unfolding st'_eq wf_reg_state_def
      using wft fin fsub disj_rel w1 ht wt regs_ok b_ok dom_eq
      by (auto simp: domIff)
  next
    case (VRConstInplace iop target c w)
    with assms(2) obtain et where
      w1: "w \<ge> 1" and ht: "rs_regs st target = Some et" and wt: "re_width et = w" and
      st'_eq: "st' = RegState (rs_pool st) (rs_free st)
                              ((rs_regs st)(target \<mapsto> RegEntry (re_qubits et) w
                                (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c))
                                (re_is_rv et) (re_epoch et + 1)
                                (re_writers et) (re_prepared et) (re_origins et)))
                              (rs_released st) (rs_table st)"
      by (auto simp: denote_reg_op_def Let_def split: if_splits option.splits)
    from regs_ok ht have
      rot: "reads_only_int_rv (dom (rs_table st)) (re_val et)" and
      rvt: "is_rv (\<lambda>\<omega>. map_option of_int (re_val et \<omega>))" by blast+
    from wf_reg_entry_const[of "dom (rs_table st)" c "rs_table st"]
    have roc: "reads_only_int_rv (dom (rs_table st)) (\<lambda>_. Some c)"
      and rvc: "is_rv (\<lambda>\<omega>. map_option of_int ((\<lambda>_. Some c) \<omega>))" by blast+
    from wf_reg_entry_binop[OF wft rot roc rvt rvc, of "reg_binop_of_inplace iop" w]
    have b_ok: "reads_only_int_rv (dom (rs_table st)) (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c)) \<and>
                (\<lambda>\<omega>. map_option of_int (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c) \<omega>))
                  \<in> measurable (P_table (rs_table st)) real_err_M \<and>
                is_rv (\<lambda>\<omega>. map_option of_int (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c) \<omega>))" .
    show ?thesis
      unfolding st'_eq wf_reg_state_def
      using wft fin fsub disj_rel w1 ht wt regs_ok b_ok
      by (auto simp: domIff)
  next
    case (VRRelease r)
    with assms(2) obtain er where
      hr: "rs_regs st r = Some er" and
      rok: "reg_release_ok st ret_reg r er" and
      st'_eq: "st' = RegState (rs_pool st) (rs_free st \<union> set (re_qubits er))
                              ((rs_regs st)(r := None)) (insert r (rs_released st)) (rs_table st)"
      by (auto simp: denote_reg_op_def split: if_splits option.splits)
    have entry_ok_rel:
      "re_width era \<ge> 1 \<and> length (re_qubits era) = re_width era \<and> distinct (re_qubits era) \<and>
       set (re_qubits era) \<subseteq> {..<rs_pool st} \<and> set (re_qubits era) \<inter> (rs_free st \<union> set (re_qubits er)) = {} \<and>
       (\<forall>r' er'. ra \<noteq> r' \<longrightarrow> ((rs_regs st)(r := None)) r' = Some er' \<longrightarrow>
          set (re_qubits era) \<inter> set (re_qubits er') = {}) \<and>
       reads_only_int_rv (dom (rs_table st)) (re_val era) \<and>
       (\<lambda>\<omega>. map_option of_int (re_val era \<omega>)) \<in> measurable (P_table (rs_table st)) real_err_M \<and>
       is_rv (\<lambda>\<omega>. map_option of_int (re_val era \<omega>))"
      if hra: "((rs_regs st)(r := None)) ra = Some era" for ra era
    proof -
      from hra have ne: "ra \<noteq> r" and hra': "rs_regs st ra = Some era"
        by (auto split: if_splits)
      from regs_ok[rule_format, OF hra']
      have disj_all: "\<forall>r' er'. ra \<noteq> r' \<longrightarrow> rs_regs st r' = Some er' \<longrightarrow>
                        set (re_qubits era) \<inter> set (re_qubits er') = {}" by simp
      from disj_all ne hr
      have disj_er: "set (re_qubits era) \<inter> set (re_qubits er) = {}" by simp
      from regs_ok[rule_format, OF hra'] disj_er ne
      show ?thesis by (auto simp: fun_upd_apply)
    qed
    from regs_ok[rule_format, OF hr] have er_sub: "set (re_qubits er) \<subseteq> {..<rs_pool st}" by simp
    show ?thesis
      unfolding st'_eq wf_reg_state_def
      using wft fin fsub disj_rel hr er_sub entry_ok_rel
      by auto
  qed
qed

lemma denote_reg_ops_preserves_wf:
  "wf_reg_state st \<Longrightarrow> denote_reg_ops L ret_reg st ops = Some st' \<Longrightarrow> wf_reg_state st'"
proof (induction ops arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons op ops)
  from Cons.prems(2) obtain st1 where
    d1: "denote_reg_op L ret_reg st op = Some st1" and
    d2: "denote_reg_ops L ret_reg st1 ops = Some st'"
    by (auto split: option.splits)
  from denote_reg_op_preserves_wf[OF Cons.prems(1) d1] Cons.IH[OF _ d2]
  show ?case by blast
qed

section \<open>Observational Equivalence & Forgetting (\<open>A2_forgetting\<close>)\<close>

definition reg_vname :: "reg_id \<Rightarrow> vname" where
  "reg_vname r = CHR ''R'' # print_nat r"

lemma reg_vname_inj[simp]:
  "reg_vname r1 = reg_vname r2 \<longleftrightarrow> r1 = r2"
  unfolding reg_vname_def
  by (metis list.inject nat_of_digits_print_nat)

definition lift_reg_env :: "(reg_id \<Rightarrow> reg_entry option) \<Rightarrow> val_env" where
  "lift_reg_env regs k =
     (if \<exists>r. k = reg_vname r
      then map_option (\<lambda>e. VScalar (reg_entry_scalar e)) (regs (THE r. k = reg_vname r))
      else None)"

lemma lift_reg_env_simps[simp]:
  "lift_reg_env regs (reg_vname r) = map_option (\<lambda>e. VScalar (reg_entry_scalar e)) (regs r)"
  by (auto simp: lift_reg_env_def)

lemma lift_reg_env_release[simp]:
  "lift_reg_env (regs(r := None)) = (lift_reg_env regs)(reg_vname r := None)"
  by (intro ext) (auto simp: lift_reg_env_def)

lemma wf_state_lift_reg_env:
  assumes "wf_reg_state st"
  shows "wf_state (lift_reg_env (rs_regs st)) (rs_table st)"
proof -
  from assms have wft: "wf_table (rs_table st)"
    and fin_r: "finite (dom (rs_regs st))"
    and regs_ok: "\<forall>r er. rs_regs st r = Some er \<longrightarrow>
        reads_only_int_rv (dom (rs_table st)) (re_val er) \<and>
        is_rv (\<lambda>\<omega>. map_option of_int (re_val er \<omega>))"
    unfolding wf_reg_state_def by blast+
  have dom_sub: "dom (lift_reg_env (rs_regs st)) \<subseteq> reg_vname ` dom (rs_regs st)"
    by (auto simp: lift_reg_env_def domIff split: if_splits)
  from finite_subset[OF dom_sub] fin_r
  have fin: "finite (dom (lift_reg_env (rs_regs st)))" by simp
  have val_ok: "\<forall>x v. lift_reg_env (rs_regs st) x = Some v \<longrightarrow>
                  wf_val v \<and> reads_only_val (dom (rs_table st)) v"
  proof (intro allI impI)
    fix x v assume hx: "lift_reg_env (rs_regs st) x = Some v"
    then obtain r er where x_eq: "x = reg_vname r" and hr: "rs_regs st r = Some er"
      and v_eq: "v = VScalar (reg_entry_scalar er)"
      by (auto simp: lift_reg_env_def split: if_splits)
    from regs_ok hr have
      ro: "reads_only_int_rv (dom (rs_table st)) (re_val er)" and
      rv: "is_rv (\<lambda>\<omega>. map_option of_int (re_val er \<omega>))" by blast+
    from reads_only_int_rv_imp_reads_only_rv[OF ro]
    have ro_map: "reads_only_val (dom (rs_table st)) (VScalar (reg_entry_scalar er))"
      by (cases "re_is_rv er") (simp_all add: reg_entry_scalar_def)
    show "wf_val v \<and> reads_only_val (dom (rs_table st)) v"
      using rv ro_map unfolding v_eq reg_entry_scalar_def
      by (cases "re_is_rv er") simp_all
  qed
  from fin wft val_ok show ?thesis unfolding wf_state_def by blast
qed

lemma reg_release_preserves_obs_equiv:
  assumes wf1: "wf_reg_state st"
    and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(lift_reg_env (rs_regs st), rs_table st) \<approx> (\<eta>2, \<Sigma>2)"
  shows "(lift_reg_env ((rs_regs st)(r := None)), rs_table st) \<approx> (\<eta>2(reg_vname r := None), \<Sigma>2) \<and>
         wf_state (lift_reg_env ((rs_regs st)(r := None))) (rs_table st) \<and>
         wf_state (\<eta>2(reg_vname r := None)) \<Sigma>2"
  using obs_equiv_forgetting[OF wf_state_lift_reg_env[OF wf1] wf2 eq, of "reg_vname r"]
  by simp

end
