theory SymEvalReg
  imports RegIR SymEvalAST SymEvalIR SymMatch
begin

section \<open>Executable Symbolic and Interval Evaluator for \<open>vreg\<close>\<close>

text \<open>
  Executable symbolic + exact interval range evaluator (\<open>sym_eval_reg_op\<close>,
  \<open>sym_eval_reg_ops\<close>, \<open>sym_eval_reg\<close>) verifying bitwidth sufficiency
  (\<open>in_sbits\<close>, zero wraparound), pool/qubit cleanliness & disjointness,
  \<open>target \<noteq> amount\<close> on in-place ops, and strict \<open>vreg.release\<close> reversibility
  preconditions. Proves \<open>sym_eval_reg_sound\<close> over \<open>wf_int_range_law_env\<close>
  via \<open>distr_cong_AE\<close> and \<open>A2_forgetting\<close> (\<open>obs_equiv_forgetting\<close>).
\<close>

datatype sym_reg_entry =
  SymRegEntry
    (sre_qubits: "qubit_id list")
    (sre_width: nat)
    (sre_sym: sym_scalar)
    (sre_lo: int)
    (sre_hi: int)
    (sre_epoch: nat)
    (sre_writers: "(reg_id \<times> nat) list")
    (sre_prepared: bool)
    (sre_origins: "reg_id list")

datatype sym_reg_state =
  SymRegState
    (srs_pool: nat)
    (srs_used: "qubit_id \<Rightarrow> bool")
    (srs_regs: "reg_id \<Rightarrow> sym_reg_entry option")
    (srs_live: "reg_id list")
    (srs_released: "reg_id list")
    (srs_laws: "(string \<times> int \<times> int) list")

definition init_sym_reg_state :: "nat \<Rightarrow> sym_reg_state" where
  "init_sym_reg_state pool = SymRegState pool (\<lambda>_. False) Map.empty [] [] []"

fun interval_binop :: "reg_binop \<Rightarrow> int \<times> int \<Rightarrow> int \<times> int \<Rightarrow> int \<times> int" where
  "interval_binop RAdd (lo1, hi1) (lo2, hi2) = (lo1 + lo2, hi1 + hi2)"
| "interval_binop RSub (lo1, hi1) (lo2, hi2) = (lo1 - hi2, hi1 - lo2)"
| "interval_binop RMul (lo1, hi1) (lo2, hi2) =
     (let p1 = lo1 * lo2; p2 = lo1 * hi2; p3 = hi1 * lo2; p4 = hi1 * hi2
      in (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)))"

lemma interval_binop_sound:
  assumes "lo1 \<le> a" "a \<le> hi1" "lo2 \<le> b" "b \<le> hi2"
  shows "fst (interval_binop bop (lo1, hi1) (lo2, hi2)) \<le> eval_int_binop bop a b \<and>
         eval_int_binop bop a b \<le> snd (interval_binop bop (lo1, hi1) (lo2, hi2))"
proof (cases bop)
  case RAdd
  with assms show ?thesis by simp
next
  case RSub
  with assms show ?thesis by simp
next
  case RMul
  have mid1: "min (lo1 * b) (hi1 * b) \<le> a * b \<and> a * b \<le> max (lo1 * b) (hi1 * b)"
    using assms(1,2)
    by (cases "b \<ge> 0")
       (simp_all add: min_def max_def mult_right_mono mult_right_mono_neg)
  have b1: "min (lo1 * lo2) (lo1 * hi2) \<le> lo1 * b \<and> lo1 * b \<le> max (lo1 * lo2) (lo1 * hi2)"
    using assms(3,4)
    by (cases "lo1 \<ge> 0")
       (simp_all add: min_def max_def mult_left_mono mult_left_mono_neg)
  have b2: "min (hi1 * lo2) (hi1 * hi2) \<le> hi1 * b \<and> hi1 * b \<le> max (hi1 * lo2) (hi1 * hi2)"
    using assms(3,4)
    by (cases "hi1 \<ge> 0")
       (simp_all add: min_def max_def mult_left_mono mult_left_mono_neg)
  have l_lo_1: "min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) \<le> lo1 * b"
    using b1 by linarith
  have l_lo_2: "min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) \<le> hi1 * b"
    using b2 by linarith
  have l_lo: "min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) \<le> a * b"
    using mid1 l_lo_1 l_lo_2 by linarith
  have l_hi_1: "lo1 * b \<le> max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2))"
    using b1 by linarith
  have l_hi_2: "hi1 * b \<le> max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2))"
    using b2 by linarith
  have l_hi: "a * b \<le> max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2))"
    using mid1 l_hi_1 l_hi_2 by linarith
  show ?thesis
    unfolding RMul interval_binop.simps eval_int_binop.simps Let_def fst_conv snd_conv
    using l_lo l_hi by blast
qed

definition sym_reg_fresh :: "sym_reg_state \<Rightarrow> reg_id \<Rightarrow> bool" where
  "sym_reg_fresh sst r \<longleftrightarrow> (srs_regs sst r = None \<and> \<not> List.member (srs_released sst) r)"

definition sym_reg_qubits_ok :: "sym_reg_state \<Rightarrow> qubit_id list \<Rightarrow> nat \<Rightarrow> bool" where
  "sym_reg_qubits_ok sst qs w \<longleftrightarrow>
     w \<ge> 1 \<and> length qs = w \<and> distinct qs \<and>
     list_all (\<lambda>q. q < srs_pool sst \<and> \<not> srs_used sst q) qs"

definition mark_qubits :: "bool \<Rightarrow> qubit_id list \<Rightarrow> (qubit_id \<Rightarrow> bool) \<Rightarrow> (qubit_id \<Rightarrow> bool)" where
  "mark_qubits flag qs used = fold (\<lambda>q f. f(q := flag)) qs used"

lemma mark_qubits_set:
  "mark_qubits flag qs used q = (if q \<in> set qs then flag else used q)"
  unfolding mark_qubits_def
  by (induction qs arbitrary: used) auto

definition union_reg_list :: "reg_id list \<Rightarrow> reg_id list \<Rightarrow> reg_id list" where
  "union_reg_list xs ys = xs @ filter (\<lambda>y. \<not> List.member xs y) ys"

lemma set_union_reg_list[simp]:
  "set (union_reg_list xs ys) = set xs \<union> set ys"
  by (auto simp: union_reg_list_def)

definition sym_reg_writers_intact :: "(reg_id \<Rightarrow> sym_reg_entry option) \<Rightarrow> (reg_id \<times> nat) list \<Rightarrow> bool" where
  "sym_reg_writers_intact regs ws \<longleftrightarrow>
     list_all (\<lambda>(inp, ep). case regs inp of Some ei \<Rightarrow> sre_epoch ei = ep | None \<Rightarrow> False) ws"

definition sym_reg_no_live_dependents :: "sym_reg_state \<Rightarrow> reg_id \<Rightarrow> bool" where
  "sym_reg_no_live_dependents sst r \<longleftrightarrow>
     list_all (\<lambda>d. d = r \<or>
       (case srs_regs sst d of
          Some ed \<Rightarrow> \<not> List.member (sre_origins ed) r
        | None \<Rightarrow> True)) (srs_live sst)"

definition sym_reg_release_ok :: "sym_reg_state \<Rightarrow> reg_id \<Rightarrow> reg_id \<Rightarrow> sym_reg_entry \<Rightarrow> bool" where
  "sym_reg_release_ok sst ret_reg r er \<longleftrightarrow>
     r \<noteq> ret_reg \<and>
     sym_reg_writers_intact (srs_regs sst) (sre_writers er) \<and>
     (sre_prepared er \<longrightarrow> sym_reg_no_live_dependents sst r)"

definition sym_eval_reg_op :: "reg_id \<Rightarrow> sym_reg_state \<Rightarrow> reg_op \<Rightarrow> sym_reg_state option" where
  "sym_eval_reg_op ret_reg sst op =
     (case op of
        VRPrepConst r qs v w \<Rightarrow>
          if sym_reg_fresh sst r \<and> sym_reg_qubits_ok sst qs w \<and> in_sbits w v
          then Some (SymRegState (srs_pool sst) (mark_qubits True qs (srs_used sst))
                                 ((srs_regs sst)(r \<mapsto> SymRegEntry qs w (SymRat (Rat.of_int v)) v v 0 [] False []))
                                 (r # srs_live sst) (srs_released sst) (srs_laws sst))
          else None
      | VRPrepDist r qs lo hi w \<Rightarrow>
          if sym_reg_fresh sst r \<and> sym_reg_qubits_ok sst qs w \<and>
             lo < hi \<and> in_sbits w lo \<and> in_sbits w (hi - 1)
          then let idx = length (srs_laws sst);
                   k = range_law_key lo hi;
                   e' = SymRegEntry qs w (SymLeaf idx) lo (hi - 1) 0 [] True [r]
               in Some (SymRegState (srs_pool sst) (mark_qubits True qs (srs_used sst))
                                    ((srs_regs sst)(r \<mapsto> e'))
                                    (r # srs_live sst) (srs_released sst)
                                    (srs_laws sst @ [(k, lo, hi)]))
          else None
      | VRBinOp bop dst qs lhs rhs w \<Rightarrow>
          if sym_reg_fresh sst dst \<and> sym_reg_qubits_ok sst qs w
          then (case (srs_regs sst lhs, srs_regs sst rhs) of
                  (Some el, Some er) \<Rightarrow>
                    let (lo', hi') = interval_binop bop (sre_lo el, sre_hi el) (sre_lo er, sre_hi er)
                    in if in_sbits w lo' \<and> in_sbits w hi'
                       then let sv' = sym_op (binop_of_reg bop) (sre_sym el) (sre_sym er);
                                ws = [(lhs, sre_epoch el), (rhs, sre_epoch er)];
                                orgs = union_reg_list (sre_origins el) (sre_origins er);
                                e' = SymRegEntry qs w sv' lo' hi' 0 ws False orgs
                            in Some (SymRegState (srs_pool sst) (mark_qubits True qs (srs_used sst))
                                                 ((srs_regs sst)(dst \<mapsto> e'))
                                                 (dst # srs_live sst) (srs_released sst) (srs_laws sst))
                       else None
                | _ \<Rightarrow> None)
          else None
      | VRInplace iop target amount w \<Rightarrow>
          if w \<ge> 1 \<and> target \<noteq> amount
          then (case (srs_regs sst target, srs_regs sst amount) of
                  (Some et, Some ea) \<Rightarrow>
                    if sre_width et = w
                    then let (lo', hi') = interval_binop (reg_binop_of_inplace iop)
                                            (sre_lo et, sre_hi et) (sre_lo ea, sre_hi ea)
                         in if in_sbits w lo' \<and> in_sbits w hi'
                            then let sv' = sym_op (binop_of_inplace iop) (sre_sym et) (sre_sym ea);
                                     ws = (amount, sre_epoch ea) # sre_writers et;
                                     orgs = union_reg_list (sre_origins et) (sre_origins ea);
                                     et' = SymRegEntry (sre_qubits et) w sv' lo' hi' (sre_epoch et + 1)
                                                       ws (sre_prepared et) orgs
                                 in Some (SymRegState (srs_pool sst) (srs_used sst)
                                                      ((srs_regs sst)(target \<mapsto> et'))
                                                      (srs_live sst) (srs_released sst) (srs_laws sst))
                            else None
                    else None
                | _ \<Rightarrow> None)
          else None
      | VRConstInplace iop target c w \<Rightarrow>
          if w \<ge> 1
          then (case srs_regs sst target of
                  Some et \<Rightarrow>
                    if sre_width et = w
                    then let (lo', hi') = interval_binop (reg_binop_of_inplace iop)
                                            (sre_lo et, sre_hi et) (c, c)
                         in if in_sbits w lo' \<and> in_sbits w hi'
                            then let sv' = sym_op (binop_of_inplace iop) (sre_sym et) (SymRat (Rat.of_int c));
                                     et' = SymRegEntry (sre_qubits et) w sv' lo' hi' (sre_epoch et + 1)
                                                       (sre_writers et) (sre_prepared et) (sre_origins et)
                                 in Some (SymRegState (srs_pool sst) (srs_used sst)
                                                      ((srs_regs sst)(target \<mapsto> et'))
                                                      (srs_live sst) (srs_released sst) (srs_laws sst))
                            else None
                    else None
                | None \<Rightarrow> None)
          else None
      | VRRelease r \<Rightarrow>
          (case srs_regs sst r of
             Some er \<Rightarrow>
               if sym_reg_release_ok sst ret_reg r er
               then Some (SymRegState (srs_pool sst) (mark_qubits False (sre_qubits er) (srs_used sst))
                                      ((srs_regs sst)(r := None))
                                      (removeAll r (srs_live sst))
                                      (r # srs_released sst) (srs_laws sst))
               else None
           | None \<Rightarrow> None))"

fun sym_eval_reg_ops :: "reg_id \<Rightarrow> sym_reg_state \<Rightarrow> reg_op list \<Rightarrow> sym_reg_state option" where
  "sym_eval_reg_ops _ sst [] = Some sst"
| "sym_eval_reg_ops ret_reg sst (op # ops) =
     (case sym_eval_reg_op ret_reg sst op of
        None \<Rightarrow> None
      | Some sst' \<Rightarrow> sym_eval_reg_ops ret_reg sst' ops)"

definition sym_eval_reg :: "reg_prog \<Rightarrow> (sym_scalar \<times> (string \<times> int \<times> int) list) option" where
  "sym_eval_reg p =
     (case p of
        RegProg pool ops ret_reg \<Rightarrow>
          (case sym_eval_reg_ops ret_reg (init_sym_reg_state pool) ops of
             None \<Rightarrow> None
           | Some sst \<Rightarrow>
               (case srs_regs sst ret_reg of
                  None \<Rightarrow> None
                | Some ser \<Rightarrow> Some (sre_sym ser, srs_laws sst))))"

section \<open>Valid-Outcome Invariant and \<open>AE\<close> Realisation\<close>

definition valid_outcome :: "(string \<times> int \<times> int) list \<Rightarrow> outcome \<Rightarrow> bool" where
  "valid_outcome laws_info \<omega> \<longleftrightarrow>
     (\<forall>i < length laws_info.
        let (_, lo, hi) = laws_info ! i
        in \<exists>k :: int. lo \<le> k \<and> k < hi \<and> \<omega> i = Some (of_int k))"

lemma valid_outcome_snoc:
  assumes "valid_outcome (laws_info @ [x]) \<omega>"
  shows "valid_outcome laws_info \<omega>"
proof (unfold valid_outcome_def, intro allI impI)
  fix i assume "i < length laws_info"
  with assms show "let (_, lo, hi) = laws_info ! i in \<exists>k::int. lo \<le> k \<and> k < hi \<and> \<omega> i = Some (of_int k)"
    unfolding valid_outcome_def by (drule_tac x=i in spec) (auto simp: nth_append)
qed

lemma valid_outcome_witness:
  assumes "\<forall>(k, lo, hi) \<in> set laws_info. lo < hi \<and> k = range_law_key lo hi"
  shows "\<exists>\<omega>. valid_outcome laws_info \<omega>"
proof -
  let ?\<omega> = "\<lambda>i. if i < length laws_info then Some (of_int (fst (snd (laws_info ! i)))) else None"
  have "valid_outcome laws_info ?\<omega>"
    unfolding valid_outcome_def
  proof (intro allI impI)
    fix i assume i_lt: "i < length laws_info"
    obtain ki lo hi where li: "laws_info ! i = (ki, lo, hi)" by (cases "laws_info ! i") auto
    from nth_mem[OF i_lt] li assms have "lo < hi" by auto
    with i_lt li show "let (_, lo, hi) = laws_info ! i in \<exists>k::int. lo \<le> k \<and> k < hi \<and> ?\<omega> i = Some (of_int k)"
      by auto
  qed
  then show ?thesis by blast
qed

lemma sets_real_err_M_int_range:
  "{y :: real_err. \<exists>k :: int. lo \<le> k \<and> k < hi \<and> y = Some (of_int k)} \<in> sets real_err_M"
proof -
  have pre: "Some -` {y :: real_err. \<exists>k :: int. lo \<le> k \<and> k < hi \<and> y = Some (of_int k)} =
             of_int ` {lo..<hi}"
    by auto
  have "finite (of_int ` {lo..<hi} :: real set)" by simp
  then have "(of_int ` {lo..<hi} :: real set) \<in> sets borel"
    by (intro borel_closed finite_imp_closed)
  with pre show ?thesis by simp
qed

lemma AE_valid_outcome:
  assumes wfl: "wf_int_range_law_env L"
    and laws_ok: "\<forall>(k, lo, hi) \<in> set laws_info. lo < hi \<and> k = range_law_key lo hi"
  shows "AE \<omega> in P_table (table_of_laws L (map fst laws_info)). valid_outcome laws_info \<omega>"
proof -
  from wfl have wf_L: "wf_law_env L" by (rule wf_int_range_law_env_imp_wf)
  let ?laws = "map fst laws_info"
  let ?\<Sigma> = "table_of_laws L ?laws"
  have wft: "wf_table ?\<Sigma>" by (simp add: wf_L)
  have each: "AE \<omega> in P_table ?\<Sigma>.
                let (_, lo, hi) = laws_info ! i
                in \<exists>k :: int. lo \<le> k \<and> k < hi \<and> \<omega> i = Some (of_int k)"
    if i_lt: "i < length laws_info" for i
  proof -
    obtain ki lo hi where li: "laws_info ! i = (ki, lo, hi)" by (cases "laws_info ! i") auto
    from nth_mem[OF i_lt] li laws_ok have lohi: "lo < hi" and ki_eq: "ki = range_law_key lo hi"
      by auto
    from wfl lohi have ae_real:
      "AE x in L (range_law_key lo hi). \<exists>k :: int. lo \<le> k \<and> k < hi \<and> x = of_int k"
      by (simp add: wf_int_range_law_env_def)
    from wf_L have is_rl: "is_real_law (L (range_law_key lo hi))" by (simp add: wf_law_env_def)
    then have meas_some: "Some \<in> measurable (L (range_law_key lo hi)) real_err_M"
      by (simp add: is_real_law_def measurable_real_err_Some)
    have ae_err:
      "AE y in embed_real_law (L (range_law_key lo hi)).
         \<exists>k :: int. lo \<le> k \<and> k < hi \<and> y = Some (of_int k)"
      unfolding embed_real_law_def
      by (subst AE_distr_iff[OF meas_some])
         (use sets_real_err_M_int_range ae_real in auto)
    from i_lt li ki_eq have hat_eq: "hat_table ?\<Sigma> i = embed_real_law (L (range_law_key lo hi))"
      by (simp add: hat_table_def table_of_laws_def)
    have ae_comp: "AE \<omega> in PiM UNIV (hat_table ?\<Sigma>). \<exists>k :: int. lo \<le> k \<and> k < hi \<and> \<omega> i = Some (of_int k)"
    proof (rule AE_PiM_component[OF prob_space_hat_table[OF wft], of i UNIV])
      show "AE y in hat_table ?\<Sigma> i. \<exists>k::int. lo \<le> k \<and> k < hi \<and> y = Some (of_int k)"
        unfolding hat_eq using ae_err .
    qed simp_all
    with li show ?thesis unfolding P_table_def by simp
  qed
  have "AE \<omega> in P_table ?\<Sigma>. \<forall>i \<in> {..<length laws_info}.
          let (_, lo, hi) = laws_info ! i
          in \<exists>k :: int. lo \<le> k \<and> k < hi \<and> \<omega> i = Some (of_int k)"
    by (rule AE_finite_allI) (use each in auto)
  then show ?thesis
    by (rule AE_mp) (auto simp: valid_outcome_def intro: AE_I2)
qed

section \<open>State-Equivalence Relation and Soundness Proof\<close>

definition lift_sym_reg_env :: "(reg_id \<Rightarrow> sym_reg_entry option) \<Rightarrow> val_env" where
  "lift_sym_reg_env sregs k =
     (if \<exists>r. k = reg_vname r
      then map_option (\<lambda>se. VScalar (sem_sym_scalar (sre_sym se))) (sregs (THE r. k = reg_vname r))
      else None)"

lemma lift_sym_reg_env_simps[simp]:
  "lift_sym_reg_env sregs (reg_vname r) = map_option (\<lambda>se. VScalar (sem_sym_scalar (sre_sym se))) (sregs r)"
  by (auto simp: lift_sym_reg_env_def)

definition is_const_int_rv :: "(outcome \<Rightarrow> int option) \<Rightarrow> bool" where
  "is_const_int_rv f \<longleftrightarrow> (\<forall>\<omega> \<omega>'. f \<omega> = f \<omega>')"

lemma is_const_int_rv_const[simp]:
  "is_const_int_rv (\<lambda>_. Some c)"
  by (simp add: is_const_int_rv_def)

lemma is_const_int_rv_binop:
  assumes "is_const_int_rv f1" "is_const_int_rv f2"
  shows "is_const_int_rv (apply_int_binop bop w f1 f2)"
proof (unfold is_const_int_rv_def, intro allI)
  fix \<omega> \<omega>'
  from assms have "f1 \<omega> = f1 \<omega>'" and "f2 \<omega> = f2 \<omega>'"
    unfolding is_const_int_rv_def by blast+
  then show "apply_int_binop bop w f1 f2 \<omega> = apply_int_binop bop w f1 f2 \<omega>'"
    by (simp add: apply_int_binop_def)
qed

definition reg_state_equiv :: "law_env \<Rightarrow> reg_state \<Rightarrow> sym_reg_state \<Rightarrow> bool" where
  "reg_state_equiv L st sst \<longleftrightarrow>
     wf_reg_state st \<and>
     rs_pool st = srs_pool sst \<and>
     rs_free st = {q. q < srs_pool sst \<and> \<not> srs_used sst q} \<and>
     rs_released st = set (srs_released sst) \<and>
     set (srs_live sst) = dom (rs_regs st) \<and>
     rs_table st = table_of_laws L (map fst (srs_laws sst)) \<and>
     (\<forall>(k, lo, hi) \<in> set (srs_laws sst). lo < hi \<and> k = range_law_key lo hi) \<and>
     (\<forall>r. (rs_regs st r = None) \<longleftrightarrow> (srs_regs sst r = None)) \<and>
     (\<forall>r er ser. rs_regs st r = Some er \<longrightarrow> srs_regs sst r = Some ser \<longrightarrow>
        re_qubits er = sre_qubits ser \<and>
        re_width er = sre_width ser \<and>
        re_is_rv er = sym_has_leaf (sre_sym ser) \<and>
        re_epoch er = sre_epoch ser \<and>
        re_writers er = sre_writers ser \<and>
        re_prepared er = sre_prepared ser \<and>
        re_origins er = set (sre_origins ser) \<and>
        (\<not> re_is_rv er \<longrightarrow> is_const_int_rv (re_val er)) \<and>
        sre_lo ser \<le> sre_hi ser \<and>
        in_sbits (sre_width ser) (sre_lo ser) \<and>
        in_sbits (sre_width ser) (sre_hi ser) \<and>
        sym_leaves (sre_sym ser) \<subseteq> {..<length (srs_laws sst)} \<and>
        (\<forall>\<omega>. valid_outcome (srs_laws sst) \<omega> \<longrightarrow>
           (\<exists>z. re_val er \<omega> = Some z \<and>
                sre_lo ser \<le> z \<and> z \<le> sre_hi ser \<and>
                eval_sym_err (sre_sym ser) \<omega> = Some (of_int z))))"

lemma reg_state_equiv_init:
  "reg_state_equiv L (init_reg_state pool) (init_sym_reg_state pool)"
  by (auto simp: reg_state_equiv_def wf_reg_state_def wf_table_def
                 init_reg_state_def init_sym_reg_state_def table_of_laws_def)

lemma reg_state_equiv_D:
  assumes "reg_state_equiv L st sst"
  shows "wf_reg_state st"
    and "rs_pool st = srs_pool sst"
    and "rs_free st = {q. q < srs_pool sst \<and> \<not> srs_used sst q}"
    and "rs_released st = set (srs_released sst)"
    and "set (srs_live sst) = dom (rs_regs st)"
    and "rs_table st = table_of_laws L (map fst (srs_laws sst))"
    and "\<forall>(k, lo, hi) \<in> set (srs_laws sst). lo < hi \<and> k = range_law_key lo hi"
    and "\<forall>r. (rs_regs st r = None) \<longleftrightarrow> (srs_regs sst r = None)"
    and "\<forall>r er ser. rs_regs st r = Some er \<longrightarrow> srs_regs sst r = Some ser \<longrightarrow>
           re_qubits er = sre_qubits ser \<and>
           re_width er = sre_width ser \<and>
           re_is_rv er = sym_has_leaf (sre_sym ser) \<and>
           re_epoch er = sre_epoch ser \<and>
           re_writers er = sre_writers ser \<and>
           re_prepared er = sre_prepared ser \<and>
           re_origins er = set (sre_origins ser) \<and>
           (\<not> re_is_rv er \<longrightarrow> is_const_int_rv (re_val er)) \<and>
           sre_lo ser \<le> sre_hi ser \<and>
           in_sbits (sre_width ser) (sre_lo ser) \<and>
           in_sbits (sre_width ser) (sre_hi ser) \<and>
           sym_leaves (sre_sym ser) \<subseteq> {..<length (srs_laws sst)} \<and>
           (\<forall>\<omega>. valid_outcome (srs_laws sst) \<omega> \<longrightarrow>
              (\<exists>z. re_val er \<omega> = Some z \<and>
                   sre_lo ser \<le> z \<and> z \<le> sre_hi ser \<and>
                   eval_sym_err (sre_sym ser) \<omega> = Some (of_int z)))"
  using assms unfolding reg_state_equiv_def by simp_all

lemma reg_state_equiv_obs_equiv:
  assumes wfl: "wf_int_range_law_env L"
    and eq_st: "reg_state_equiv L st sst"
  shows "wf_state (lift_reg_env (rs_regs st)) (rs_table st) \<and>
         wf_state (lift_sym_reg_env (srs_regs sst)) (rs_table st) \<and>
         (lift_reg_env (rs_regs st), rs_table st) \<approx> (lift_sym_reg_env (srs_regs sst), rs_table st)"
proof -
  from wfl have wf_L: "wf_law_env L" by (rule wf_int_range_law_env_imp_wf)
  note D = reg_state_equiv_D[OF eq_st]
  note wfr = D(1) and live_dom = D(5) and tbl_eq = D(6) and laws_ok = D(7)
    and none_iff = D(8) and entry_ok = D(9)
  have wf1: "wf_state (lift_reg_env (rs_regs st)) (rs_table st)"
    by (rule wf_state_lift_reg_env[OF wfr])
  from wfr have wft: "wf_table (rs_table st)" and fin1: "finite (dom (rs_regs st))"
    unfolding wf_reg_state_def by blast+
  have dom2_sub: "dom (lift_sym_reg_env (srs_regs sst)) \<subseteq> reg_vname ` dom (srs_regs sst)"
    by (auto simp: lift_sym_reg_env_def domIff split: if_splits)
  have dom_srs: "dom (srs_regs sst) = dom (rs_regs st)"
    using none_iff by (auto simp: dom_def)
  from finite_subset[OF dom2_sub] dom_srs fin1
  have fin2: "finite (dom (lift_sym_reg_env (srs_regs sst)))" by simp
  have val2_ok: "\<forall>x v. lift_sym_reg_env (srs_regs sst) x = Some v \<longrightarrow>
                   wf_val v \<and> reads_only_val (dom (rs_table st)) v"
  proof (intro allI impI)
    fix x v assume hx: "lift_sym_reg_env (srs_regs sst) x = Some v"
    then obtain r ser where x_eq: "x = reg_vname r" and hsr: "srs_regs sst r = Some ser"
      and v_eq: "v = VScalar (sem_sym_scalar (sre_sym ser))"
      by (auto simp: lift_sym_reg_env_def split: if_splits)
    from none_iff hsr obtain er where her: "rs_regs st r = Some er" by (cases "rs_regs st r") auto
    from entry_ok her hsr have sub_l: "sym_leaves (sre_sym ser) \<subseteq> {..<length (srs_laws sst)}" by blast
    from wf_eval_sym_err[of "sre_sym ser"]
    have rv: "is_rv (eval_sym_err (sre_sym ser))"
      and ro: "reads_only_rv (sym_leaves (sre_sym ser)) (eval_sym_err (sre_sym ser))" by simp_all
    from F1_enlarge_rv[OF ro sub_l] tbl_eq
    have ro': "reads_only_rv (dom (rs_table st)) (eval_sym_err (sre_sym ser))" by simp
    with rv show "wf_val v \<and> reads_only_val (dom (rs_table st)) v"
      unfolding v_eq sem_sym_scalar_def by simp
  qed
  from fin2 wft val2_ok have wf2: "wf_state (lift_sym_reg_env (srs_regs sst)) (rs_table st)"
    unfolding wf_state_def by blast
  have ae_vo: "AE \<omega> in P_table (rs_table st). valid_outcome (srs_laws sst) \<omega>"
    unfolding tbl_eq by (rule AE_valid_outcome[OF wfl laws_ok])
  from valid_outcome_witness[OF laws_ok] obtain \<omega>0 where vo0: "valid_outcome (srs_laws sst) \<omega>0" by blast
  have sh_eq: "shape_env (lift_reg_env (rs_regs st)) = shape_env (lift_sym_reg_env (srs_regs sst))"
  proof (intro ext)
    fix x
    show "shape_env (lift_reg_env (rs_regs st)) x = shape_env (lift_sym_reg_env (srs_regs sst)) x"
    proof (cases "\<exists>r. x = reg_vname r")
      case False
      then show ?thesis by (auto simp: shape_env_def lift_reg_env_def lift_sym_reg_env_def)
    next
      case True
      then obtain r where x_eq: "x = reg_vname r" by blast
      show ?thesis
      proof (cases "rs_regs st r")
        case None
        with none_iff have "srs_regs sst r = None" by simp
        with None x_eq show ?thesis by (simp add: shape_env_def)
      next
        case (Some er)
        with none_iff[rule_format, of r] obtain ser where hsr: "srs_regs sst r = Some ser"
          by (cases "srs_regs sst r") auto
        from entry_ok Some hsr have
          rv_eq: "re_is_rv er = sym_has_leaf (sre_sym ser)" and
          const_eq: "\<not> re_is_rv er \<Longrightarrow> is_const_int_rv (re_val er)" and
          vo_ok: "\<forall>\<omega>. valid_outcome (srs_laws sst) \<omega> \<longrightarrow>
                    (\<exists>z. re_val er \<omega> = Some z \<and> eval_sym_err (sre_sym ser) \<omega> = Some (of_int z))"
          by blast+
        show ?thesis
        proof (cases "re_is_rv er")
          case True
          with rv_eq Some hsr x_eq show ?thesis
            by (simp add: shape_env_def reg_entry_scalar_def sem_sym_scalar_def)
        next
          case False
          with rv_eq have nl: "\<not> sym_has_leaf (sre_sym ser)" by simp
          from vo_ok[rule_format, OF vo0] obtain z where
            rz: "re_val er \<omega>0 = Some z" and ez: "eval_sym_err (sre_sym ser) \<omega>0 = Some (of_int z)"
            by blast
          from const_eq[OF False, unfolded is_const_int_rv_def] rz
          have r_none: "re_val er (\<lambda>_. None) = Some z" by metis
          from eval_sym_err_const[OF nl, of "\<lambda>_. None" \<omega>0] ez
          have e_none: "eval_sym_err (sre_sym ser) (\<lambda>_. None) = Some (of_int z)" by simp
          from False nl r_none e_none Some hsr x_eq show ?thesis
            by (simp add: shape_env_def reg_entry_scalar_def sem_sym_scalar_def)
        qed
      qed
    qed
  qed
  from shape_env_eq_rv_pos[OF sh_eq]
  have rv_pos_eq: "rv_pos (lift_reg_env (rs_regs st)) = rv_pos (lift_sym_reg_env (srs_regs sst))" .
  let ?Q = "rv_pos (lift_reg_env (rs_regs st))"
  have ae_tup:
    "AE \<omega> in P_table (rs_table st).
       env_rv_tuple (lift_reg_env (rs_regs st)) \<omega> =
       env_rv_tuple (lift_sym_reg_env (srs_regs sst)) \<omega>"
    using ae_vo
  proof (rule AE_mp, intro AE_I2 impI)
    fix \<omega> assume vo: "valid_outcome (srs_laws sst) \<omega>"
    show "env_rv_tuple (lift_reg_env (rs_regs st)) \<omega> =
          env_rv_tuple (lift_sym_reg_env (srs_regs sst)) \<omega>"
    proof (intro ext)
      fix q
      show "env_rv_tuple (lift_reg_env (rs_regs st)) \<omega> q =
            env_rv_tuple (lift_sym_reg_env (srs_regs sst)) \<omega> q"
      proof (cases "q \<in> ?Q")
        case False
        with rv_pos_eq show ?thesis by (simp add: env_rv_tuple_def)
      next
        case True
        then obtain x j v where q_eq: "q = (x, j)" and hx: "lift_reg_env (rs_regs st) x = Some v"
          and hj: "j \<in> val_rv_pos v" unfolding rv_pos_def by auto
        from hx obtain r er where x_eq: "x = reg_vname r" and her: "rs_regs st r = Some er"
          and v_eq: "v = VScalar (reg_entry_scalar er)"
          by (auto simp: lift_reg_env_def split: if_splits)
        from hj v_eq have is_rv_e: "re_is_rv er"
          by (cases "re_is_rv er") (auto simp: reg_entry_scalar_def)
        from none_iff[rule_format, of r] her obtain ser where hsr: "srs_regs sst r = Some ser"
          by (cases "srs_regs sst r") auto
        from entry_ok her hsr vo obtain z where
          rv_eq: "re_is_rv er = sym_has_leaf (sre_sym ser)" and
          rz: "re_val er \<omega> = Some z" and
          ez: "eval_sym_err (sre_sym ser) \<omega> = Some (of_int z)"
          by blast
        from True rv_pos_eq q_eq x_eq her hsr is_rv_e rv_eq rz ez
        show ?thesis
          by (simp add: env_rv_tuple_def reg_entry_scalar_def sem_sym_scalar_def)
      qed
    qed
  qed
  have law_eq: "obs_law (lift_reg_env (rs_regs st)) (rs_table st) =
                obs_law (lift_sym_reg_env (srs_regs sst)) (rs_table st)"
    unfolding obs_law_def
    by (rule distr_cong_AE[OF refl _ ae_tup])
       (use rv_pos_eq measurable_env_rv_tuple[OF wf1] measurable_env_rv_tuple[OF wf2] in simp_all)
  from wf1 wf2 sh_eq law_eq show ?thesis by (simp add: obs_equiv_def obs_def)
qed

lemma reg_state_equiv_reg_upd:
  assumes eq_st: "reg_state_equiv L st sst"
    and wfr': "wf_reg_state (RegState (rs_pool st) free' ((rs_regs st)(r \<mapsto> er_new)) (rs_released st) (rs_table st))"
    and free': "free' = {q. q < srs_pool sst \<and> \<not> used' q}"
    and live': "set live' = dom ((rs_regs st)(r \<mapsto> er_new))"
    and new_ok:
      "re_qubits er_new = sre_qubits ser_new"
      "re_width er_new = sre_width ser_new"
      "re_is_rv er_new = sym_has_leaf (sre_sym ser_new)"
      "re_epoch er_new = sre_epoch ser_new"
      "re_writers er_new = sre_writers ser_new"
      "re_prepared er_new = sre_prepared ser_new"
      "re_origins er_new = set (sre_origins ser_new)"
      "\<not> re_is_rv er_new \<longrightarrow> is_const_int_rv (re_val er_new)"
      "sre_lo ser_new \<le> sre_hi ser_new"
      "in_sbits (sre_width ser_new) (sre_lo ser_new)"
      "in_sbits (sre_width ser_new) (sre_hi ser_new)"
      "sym_leaves (sre_sym ser_new) \<subseteq> {..<length (srs_laws sst)}"
      "\<And>\<omega>. valid_outcome (srs_laws sst) \<omega> \<Longrightarrow>
         \<exists>z. re_val er_new \<omega> = Some z \<and> sre_lo ser_new \<le> z \<and> z \<le> sre_hi ser_new \<and>
             eval_sym_err (sre_sym ser_new) \<omega> = Some (of_int z)"
  shows "reg_state_equiv L
           (RegState (rs_pool st) free' ((rs_regs st)(r \<mapsto> er_new)) (rs_released st) (rs_table st))
           (SymRegState (srs_pool sst) used' ((srs_regs sst)(r \<mapsto> ser_new)) live' (srs_released sst) (srs_laws sst))"
proof -
  note D = reg_state_equiv_D[OF eq_st]
  have entry_upd:
    "re_qubits er = sre_qubits ser \<and> re_width er = sre_width ser \<and>
     re_is_rv er = sym_has_leaf (sre_sym ser) \<and> re_epoch er = sre_epoch ser \<and>
     re_writers er = sre_writers ser \<and> re_prepared er = sre_prepared ser \<and>
     re_origins er = set (sre_origins ser) \<and>
     (\<not> re_is_rv er \<longrightarrow> is_const_int_rv (re_val er)) \<and>
     sre_lo ser \<le> sre_hi ser \<and> in_sbits (sre_width ser) (sre_lo ser) \<and>
     in_sbits (sre_width ser) (sre_hi ser) \<and>
     sym_leaves (sre_sym ser) \<subseteq> {..<length (srs_laws sst)} \<and>
     (\<forall>\<omega>. valid_outcome (srs_laws sst) \<omega> \<longrightarrow>
        (\<exists>z. re_val er \<omega> = Some z \<and> sre_lo ser \<le> z \<and> z \<le> sre_hi ser \<and>
             eval_sym_err (sre_sym ser) \<omega> = Some (of_int z)))"
    if h1: "((rs_regs st)(r \<mapsto> er_new)) ra = Some er"
      and h2: "((srs_regs sst)(r \<mapsto> ser_new)) ra = Some ser"
    for ra er ser
  proof (cases "ra = r")
    case True
    with h1 h2 new_ok show ?thesis by simp
  next
    case False
    with h1 h2 have "rs_regs st ra = Some er" and "srs_regs sst ra = Some ser" by simp_all
    with D(9) show ?thesis by blast
  qed
  from D(2,4,6,7,8) wfr' free' live' entry_upd
  show ?thesis unfolding reg_state_equiv_def by auto
qed

section \<open>Per-Operation Soundness\<close>

lemma sym_eval_reg_op_sound:
  assumes wfl: "wf_int_range_law_env L"
    and eq_st: "reg_state_equiv L st sst"
    and op_ok: "sym_eval_reg_op ret_reg sst op = Some sst'"
  shows "\<exists>st'. denote_reg_op L ret_reg st op = Some st' \<and> reg_state_equiv L st' sst'"
proof -
  from wfl have wf_L: "wf_law_env L" by (rule wf_int_range_law_env_imp_wf)
  note D = reg_state_equiv_D[OF eq_st]
  note wfr = D(1) and pool_eq = D(2) and free_eq = D(3) and rel_eq = D(4)
    and live_dom = D(5) and tbl_eq = D(6) and laws_ok = D(7) and none_iff = D(8)
    and entry_ok = D(9)
  have fresh_eq: "reg_fresh st r = sym_reg_fresh sst r" for r
    using rel_eq none_iff by (auto simp: reg_fresh_def sym_reg_fresh_def domIff)
  have qok_eq: "reg_qubits_ok st qs w = sym_reg_qubits_ok sst qs w" for qs w
    using pool_eq free_eq by (auto simp: reg_qubits_ok_def sym_reg_qubits_ok_def list_all_iff)
  show ?thesis
  proof (cases op)
    case (VRPrepConst r qs v w)
    with op_ok have fr: "sym_reg_fresh sst r" and qok: "sym_reg_qubits_ok sst qs w"
      and inb: "in_sbits w v"
      and sst'_eq: "sst' = SymRegState (srs_pool sst) (mark_qubits True qs (srs_used sst))
                                       ((srs_regs sst)(r \<mapsto> SymRegEntry qs w (SymRat (Rat.of_int v)) v v 0 [] False []))
                                       (r # srs_live sst) (srs_released sst) (srs_laws sst)"
      by (auto simp: sym_eval_reg_op_def split: if_splits)
    from fr qok fresh_eq qok_eq
    obtain st' where d_op: "denote_reg_op L ret_reg st op = Some st'"
      and st'_eq: "st' = RegState (rs_pool st) (rs_free st - set qs)
                                  ((rs_regs st)(r \<mapsto> RegEntry qs w (\<lambda>_. Some (smod_bits w v)) False 0 [] False {}))
                                  (rs_released st) (rs_table st)"
      unfolding VRPrepConst by (simp add: denote_reg_op_def)
    from denote_reg_op_preserves_wf[OF wfr d_op] have wfr': "wf_reg_state st'" .
    have free': "rs_free st' = {q. q < srs_pool sst' \<and> \<not> srs_used sst' q}"
      using free_eq st'_eq sst'_eq by (auto simp: mark_qubits_set)
    have eq': "reg_state_equiv L st' sst'"
      unfolding st'_eq sst'_eq
      by (intro reg_state_equiv_reg_upd[OF eq_st])
         (use wfr'[unfolded st'_eq] free'[unfolded st'_eq sst'_eq] live_dom inb
          in \<open>simp_all add: Rat.of_int_def\<close>)
    from d_op eq' show ?thesis by blast
  next
    case (VRPrepDist r qs lo hi w)
    with op_ok have fr: "sym_reg_fresh sst r" and qok: "sym_reg_qubits_ok sst qs w"
      and lohi: "lo < hi" and in_lo: "in_sbits w lo" and in_hi: "in_sbits w (hi - 1)"
      and sst'_eq: "sst' = SymRegState (srs_pool sst) (mark_qubits True qs (srs_used sst))
                                       ((srs_regs sst)(r \<mapsto> SymRegEntry qs w (SymLeaf (length (srs_laws sst))) lo (hi - 1) 0 [] True [r]))
                                       (r # srs_live sst) (srs_released sst)
                                       (srs_laws sst @ [(range_law_key lo hi, lo, hi)])"
      by (auto simp: sym_eval_reg_op_def Let_def split: if_splits)
    from wf_L have is_law: "is_real_law (L (range_law_key lo hi))" by (simp add: wf_law_env_def)
    from fr qok lohi is_law fresh_eq qok_eq
    obtain st' where d_op: "denote_reg_op L ret_reg st op = Some st'"
      and st'_eq: "st' = RegState (rs_pool st) (rs_free st - set qs)
                                  ((rs_regs st)(r \<mapsto> RegEntry qs w
                                    (\<lambda>\<omega>. map_option (smod_bits w) (to_int_opt (\<omega> (fresh_inst (rs_table st)))))
                                    True 0 [] True {r}))
                                  (rs_released st)
                                  ((rs_table st)(fresh_inst (rs_table st) \<mapsto> embed_real_law (L (range_law_key lo hi))))"
      unfolding VRPrepDist by (simp add: denote_reg_op_def Let_def)
    from denote_reg_op_preserves_wf[OF wfr d_op] have wfr': "wf_reg_state st'" .
    have free': "rs_free st' = {q. q < srs_pool sst' \<and> \<not> srs_used sst' q}"
      using free_eq st'_eq sst'_eq by (auto simp: mark_qubits_set)
    have idx_eq: "fresh_inst (rs_table st) = length (srs_laws sst)"
      by (simp add: tbl_eq)
    have tbl': "rs_table st' = table_of_laws L (map fst (srs_laws sst'))"
      unfolding st'_eq sst'_eq tbl_eq
      by (intro ext) (auto simp: table_of_laws_def nth_append)
    have vo_new: "\<exists>z. map_option (smod_bits w) (to_int_opt (\<omega> (length (srs_laws sst)))) = Some z \<and>
                      lo \<le> z \<and> z \<le> hi - 1 \<and>
                      eval_sym_err (SymLeaf (length (srs_laws sst))) \<omega> = Some (of_int z)"
      if vo: "valid_outcome (srs_laws sst') \<omega>" for \<omega>
    proof -
      from vo sst'_eq have "let (_, lo', hi') = (srs_laws sst @ [(range_law_key lo hi, lo, hi)]) ! length (srs_laws sst)
                            in \<exists>k :: int. lo' \<le> k \<and> k < hi' \<and> \<omega> (length (srs_laws sst)) = Some (of_int k)"
        unfolding valid_outcome_def by auto
      then obtain k where klo: "lo \<le> k" and khi: "k < hi"
        and ok: "\<omega> (length (srs_laws sst)) = Some (of_int k)" by auto
      from klo khi in_lo in_hi have ink: "in_sbits w k"
        by (intro in_sbits_interval[of w lo "hi - 1" k]) auto
      with ok klo khi show ?thesis by simp
    qed
    have laws_ok': "\<forall>(k, lo', hi') \<in> set (srs_laws sst'). lo' < hi' \<and> k = range_law_key lo' hi'"
      using laws_ok lohi sst'_eq by auto
    have old_entries:
      "\<forall>r' er ser. r' \<noteq> r \<longrightarrow> rs_regs st' r' = Some er \<longrightarrow> srs_regs sst' r' = Some ser \<longrightarrow>
         re_qubits er = sre_qubits ser \<and> re_width er = sre_width ser \<and>
         re_is_rv er = sym_has_leaf (sre_sym ser) \<and> re_epoch er = sre_epoch ser \<and>
         re_writers er = sre_writers ser \<and> re_prepared er = sre_prepared ser \<and>
         re_origins er = set (sre_origins ser) \<and>
         (\<not> re_is_rv er \<longrightarrow> is_const_int_rv (re_val er)) \<and>
         sre_lo ser \<le> sre_hi ser \<and> in_sbits (sre_width ser) (sre_lo ser) \<and>
         in_sbits (sre_width ser) (sre_hi ser) \<and>
         sym_leaves (sre_sym ser) \<subseteq> {..<length (srs_laws sst')} \<and>
         (\<forall>\<omega>. valid_outcome (srs_laws sst') \<omega> \<longrightarrow>
            (\<exists>z. re_val er \<omega> = Some z \<and> sre_lo ser \<le> z \<and> z \<le> sre_hi ser \<and>
                 eval_sym_err (sre_sym ser) \<omega> = Some (of_int z)))"
    proof (intro allI impI)
      fix r' er ser assume ne: "r' \<noteq> r" and h1: "rs_regs st' r' = Some er" and h2: "srs_regs sst' r' = Some ser"
      from ne h1 h2 st'_eq sst'_eq have h1': "rs_regs st r' = Some er" and h2': "srs_regs sst r' = Some ser"
        by simp_all
      from entry_ok[rule_format, OF h1' h2'] valid_outcome_snoc[of "srs_laws sst"] sst'_eq
      show "re_qubits er = sre_qubits ser \<and> re_width er = sre_width ser \<and>
            re_is_rv er = sym_has_leaf (sre_sym ser) \<and> re_epoch er = sre_epoch ser \<and>
            re_writers er = sre_writers ser \<and> re_prepared er = sre_prepared ser \<and>
            re_origins er = set (sre_origins ser) \<and>
            (\<not> re_is_rv er \<longrightarrow> is_const_int_rv (re_val er)) \<and>
            sre_lo ser \<le> sre_hi ser \<and> in_sbits (sre_width ser) (sre_lo ser) \<and>
            in_sbits (sre_width ser) (sre_hi ser) \<and>
            sym_leaves (sre_sym ser) \<subseteq> {..<length (srs_laws sst')} \<and>
            (\<forall>\<omega>. valid_outcome (srs_laws sst') \<omega> \<longrightarrow>
               (\<exists>z. re_val er \<omega> = Some z \<and> sre_lo ser \<le> z \<and> z \<le> sre_hi ser \<and>
                    eval_sym_err (sre_sym ser) \<omega> = Some (of_int z)))"
        by force
    qed
    have entry_dist:
      "re_qubits er = sre_qubits ser \<and> re_width er = sre_width ser \<and>
       re_is_rv er = sym_has_leaf (sre_sym ser) \<and> re_epoch er = sre_epoch ser \<and>
       re_writers er = sre_writers ser \<and> re_prepared er = sre_prepared ser \<and>
       re_origins er = set (sre_origins ser) \<and>
       (\<not> re_is_rv er \<longrightarrow> is_const_int_rv (re_val er)) \<and>
       sre_lo ser \<le> sre_hi ser \<and> in_sbits (sre_width ser) (sre_lo ser) \<and>
       in_sbits (sre_width ser) (sre_hi ser) \<and>
       sym_leaves (sre_sym ser) \<subseteq> {..<length (srs_laws sst')} \<and>
       (\<forall>\<omega>. valid_outcome (srs_laws sst') \<omega> \<longrightarrow>
          (\<exists>z. re_val er \<omega> = Some z \<and> sre_lo ser \<le> z \<and> z \<le> sre_hi ser \<and>
               eval_sym_err (sre_sym ser) \<omega> = Some (of_int z)))"
      if h1: "rs_regs st' ra = Some er" and h2: "srs_regs sst' ra = Some ser"
      for ra er ser
    proof (cases "ra = r")
      case True
      with h1 h2 st'_eq sst'_eq idx_eq in_lo in_hi lohi vo_new
      show ?thesis by auto
    next
      case False
      with old_entries h1 h2 show ?thesis by blast
    qed
    have eq': "reg_state_equiv L st' sst'"
      unfolding reg_state_equiv_def
      using wfr' pool_eq free' rel_eq live_dom tbl' laws_ok' none_iff entry_dist
        st'_eq sst'_eq
      by auto
    from d_op eq' show ?thesis by blast
  next
    case (VRBinOp bop dst qs lhs rhs w)
    with op_ok obtain el_s er_s lo' hi' where
      fr: "sym_reg_fresh sst dst" and qok: "sym_reg_qubits_ok sst qs w" and
      hl_s: "srs_regs sst lhs = Some el_s" and hr_s: "srs_regs sst rhs = Some er_s" and
      iv_eq: "interval_binop bop (sre_lo el_s, sre_hi el_s) (sre_lo er_s, sre_hi er_s) = (lo', hi')" and
      in_lo: "in_sbits w lo'" and in_hi: "in_sbits w hi'" and
      sst'_eq: "sst' = SymRegState (srs_pool sst) (mark_qubits True qs (srs_used sst))
                                   ((srs_regs sst)(dst \<mapsto> SymRegEntry qs w
                                     (sym_op (binop_of_reg bop) (sre_sym el_s) (sre_sym er_s))
                                     lo' hi' 0 [(lhs, sre_epoch el_s), (rhs, sre_epoch er_s)]
                                     False (union_reg_list (sre_origins el_s) (sre_origins er_s))))
                                   (dst # srs_live sst) (srs_released sst) (srs_laws sst)"
      by (auto simp: sym_eval_reg_op_def Let_def split: if_splits option.splits prod.splits)
    from none_iff hl_s hr_s obtain el er where
      hl: "rs_regs st lhs = Some el" and hr: "rs_regs st rhs = Some er"
      by (cases "rs_regs st lhs"; cases "rs_regs st rhs") auto
    from fr qok hl hr fresh_eq qok_eq
    obtain st' where d_op: "denote_reg_op L ret_reg st op = Some st'"
      and st'_eq: "st' = RegState (rs_pool st) (rs_free st - set qs)
                                  ((rs_regs st)(dst \<mapsto> RegEntry qs w
                                    (apply_int_binop bop w (re_val el) (re_val er))
                                    (re_is_rv el \<or> re_is_rv er) 0
                                    [(lhs, re_epoch el), (rhs, re_epoch er)] False
                                    (re_origins el \<union> re_origins er)))
                                  (rs_released st) (rs_table st)"
      unfolding VRBinOp by (simp add: denote_reg_op_def Let_def)
    from denote_reg_op_preserves_wf[OF wfr d_op] have wfr': "wf_reg_state st'" .
    from entry_ok hl hl_s have fl:
      "re_epoch el = sre_epoch el_s \<and> re_origins el = set (sre_origins el_s) \<and>
       re_is_rv el = sym_has_leaf (sre_sym el_s) \<and>
       (\<not> re_is_rv el \<longrightarrow> is_const_int_rv (re_val el)) \<and>
       sre_lo el_s \<le> sre_hi el_s \<and> sym_leaves (sre_sym el_s) \<subseteq> {..<length (srs_laws sst)} \<and>
       (\<forall>\<omega>. valid_outcome (srs_laws sst) \<omega> \<longrightarrow>
          (\<exists>z. re_val el \<omega> = Some z \<and> sre_lo el_s \<le> z \<and> z \<le> sre_hi el_s \<and>
               eval_sym_err (sre_sym el_s) \<omega> = Some (of_int z)))" by blast
    from entry_ok hr hr_s have f_r:
      "re_epoch er = sre_epoch er_s \<and> re_origins er = set (sre_origins er_s) \<and>
       re_is_rv er = sym_has_leaf (sre_sym er_s) \<and>
       (\<not> re_is_rv er \<longrightarrow> is_const_int_rv (re_val er)) \<and>
       sre_lo er_s \<le> sre_hi er_s \<and> sym_leaves (sre_sym er_s) \<subseteq> {..<length (srs_laws sst)} \<and>
       (\<forall>\<omega>. valid_outcome (srs_laws sst) \<omega> \<longrightarrow>
          (\<exists>z. re_val er \<omega> = Some z \<and> sre_lo er_s \<le> z \<and> z \<le> sre_hi er_s \<and>
               eval_sym_err (sre_sym er_s) \<omega> = Some (of_int z)))" by blast
    from interval_binop_sound[of "sre_lo el_s" "sre_lo el_s" "sre_hi el_s" "sre_lo er_s" "sre_lo er_s" "sre_hi er_s" bop]
      fl f_r iv_eq
    have lohi': "lo' \<le> hi'" by auto
    have vo_new: "\<exists>z. apply_int_binop bop w (re_val el) (re_val er) \<omega> = Some z \<and>
                      lo' \<le> z \<and> z \<le> hi' \<and>
                      eval_sym_err (sym_op (binop_of_reg bop) (sre_sym el_s) (sre_sym er_s)) \<omega> = Some (of_int z)"
      if vo: "valid_outcome (srs_laws sst) \<omega>" for \<omega>
    proof -
      from fl vo obtain a where ha: "re_val el \<omega> = Some a" "sre_lo el_s \<le> a" "a \<le> sre_hi el_s"
        "eval_sym_err (sre_sym el_s) \<omega> = Some (of_int a)" by blast
      from f_r vo obtain b where hb: "re_val er \<omega> = Some b" "sre_lo er_s \<le> b" "b \<le> sre_hi er_s"
        "eval_sym_err (sre_sym er_s) \<omega> = Some (of_int b)" by blast
      let ?z = "eval_int_binop bop a b"
      from interval_binop_sound[OF ha(2,3) hb(2,3), of bop] iv_eq
      have z_iv: "lo' \<le> ?z \<and> ?z \<le> hi'" by simp
      from in_sbits_interval[OF in_lo in_hi] z_iv have inz: "in_sbits w ?z" by simp
      with ha(1) hb(1) have av: "apply_int_binop bop w (re_val el) (re_val er) \<omega> = Some ?z"
        by (simp add: apply_int_binop_def)
      from ha(4) hb(4) eval_int_binop_of_int[of bop a b]
      have ev: "eval_sym_err (sym_op (binop_of_reg bop) (sre_sym el_s) (sre_sym er_s)) \<omega> = Some (of_int ?z)"
        by simp
      from av z_iv ev show ?thesis by blast
    qed
    have free': "rs_free st' = {q. q < srs_pool sst' \<and> \<not> srs_used sst' q}"
      using free_eq st'_eq sst'_eq by (auto simp: mark_qubits_set)
    have const_new: "\<not> (re_is_rv el \<or> re_is_rv er) \<Longrightarrow>
                     is_const_int_rv (apply_int_binop bop w (re_val el) (re_val er))"
      using fl f_r by (auto intro!: is_const_int_rv_binop)
    have leaves_ok: "sym_leaves (sym_op (binop_of_reg bop) (sre_sym el_s) (sre_sym er_s)) \<subseteq> {..<length (srs_laws sst)}"
      using fl f_r sym_leaves_op[of "binop_of_reg bop" "sre_sym el_s" "sre_sym er_s"] by blast
    have eq': "reg_state_equiv L st' sst'"
      unfolding st'_eq sst'_eq
      by (intro reg_state_equiv_reg_upd[OF eq_st])
         (use wfr'[unfolded st'_eq] free'[unfolded st'_eq sst'_eq] live_dom fl f_r lohi' in_lo in_hi vo_new const_new leaves_ok
          in simp_all)
    from d_op eq' show ?thesis by blast
  next
    case (VRInplace iop target amount w)
    with op_ok obtain et_s ea_s lo' hi' where
      w1: "w \<ge> 1" and ne: "target \<noteq> amount" and
      ht_s: "srs_regs sst target = Some et_s" and ha_s: "srs_regs sst amount = Some ea_s" and
      wt_s: "sre_width et_s = w" and
      iv_eq: "interval_binop (reg_binop_of_inplace iop) (sre_lo et_s, sre_hi et_s) (sre_lo ea_s, sre_hi ea_s) = (lo', hi')" and
      in_lo: "in_sbits w lo'" and in_hi: "in_sbits w hi'" and
      sst'_eq: "sst' = SymRegState (srs_pool sst) (srs_used sst)
                                   ((srs_regs sst)(target \<mapsto> SymRegEntry (sre_qubits et_s) w
                                     (sym_op (binop_of_inplace iop) (sre_sym et_s) (sre_sym ea_s))
                                     lo' hi' (sre_epoch et_s + 1)
                                     ((amount, sre_epoch ea_s) # sre_writers et_s) (sre_prepared et_s)
                                     (union_reg_list (sre_origins et_s) (sre_origins ea_s))))
                                   (srs_live sst) (srs_released sst) (srs_laws sst)"
      by (auto simp: sym_eval_reg_op_def Let_def split: if_splits option.splits prod.splits)
    from none_iff ht_s ha_s obtain et ea where
      ht: "rs_regs st target = Some et" and ha: "rs_regs st amount = Some ea"
      by (cases "rs_regs st target"; cases "rs_regs st amount") auto
    from entry_ok ht ht_s have ft:
      "re_qubits et = sre_qubits et_s \<and> re_width et = sre_width et_s \<and>
       re_is_rv et = sym_has_leaf (sre_sym et_s) \<and> re_epoch et = sre_epoch et_s \<and>
       re_writers et = sre_writers et_s \<and> re_prepared et = sre_prepared et_s \<and>
       re_origins et = set (sre_origins et_s) \<and>
       (\<not> re_is_rv et \<longrightarrow> is_const_int_rv (re_val et)) \<and>
       sre_lo et_s \<le> sre_hi et_s \<and> sym_leaves (sre_sym et_s) \<subseteq> {..<length (srs_laws sst)} \<and>
       (\<forall>\<omega>. valid_outcome (srs_laws sst) \<omega> \<longrightarrow>
          (\<exists>z. re_val et \<omega> = Some z \<and> sre_lo et_s \<le> z \<and> z \<le> sre_hi et_s \<and>
               eval_sym_err (sre_sym et_s) \<omega> = Some (of_int z)))" by blast
    from entry_ok ha ha_s have fa:
      "re_epoch ea = sre_epoch ea_s \<and> re_origins ea = set (sre_origins ea_s) \<and>
       re_is_rv ea = sym_has_leaf (sre_sym ea_s) \<and>
       (\<not> re_is_rv ea \<longrightarrow> is_const_int_rv (re_val ea)) \<and>
       sre_lo ea_s \<le> sre_hi ea_s \<and> sym_leaves (sre_sym ea_s) \<subseteq> {..<length (srs_laws sst)} \<and>
       (\<forall>\<omega>. valid_outcome (srs_laws sst) \<omega> \<longrightarrow>
          (\<exists>z. re_val ea \<omega> = Some z \<and> sre_lo ea_s \<le> z \<and> z \<le> sre_hi ea_s \<and>
               eval_sym_err (sre_sym ea_s) \<omega> = Some (of_int z)))" by blast
    from w1 ne ht ha wt_s ft
    obtain st' where d_op: "denote_reg_op L ret_reg st op = Some st'"
      and st'_eq: "st' = RegState (rs_pool st) (rs_free st)
                                  ((rs_regs st)(target \<mapsto> RegEntry (re_qubits et) w
                                    (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea))
                                    (re_is_rv et \<or> re_is_rv ea) (re_epoch et + 1)
                                    ((amount, re_epoch ea) # re_writers et) (re_prepared et)
                                    (re_origins et \<union> re_origins ea)))
                                  (rs_released st) (rs_table st)"
      unfolding VRInplace by (simp add: denote_reg_op_def Let_def)
    from denote_reg_op_preserves_wf[OF wfr d_op] have wfr': "wf_reg_state st'" .
    from interval_binop_sound[of "sre_lo et_s" "sre_lo et_s" "sre_hi et_s" "sre_lo ea_s" "sre_lo ea_s" "sre_hi ea_s"
        "reg_binop_of_inplace iop"] ft fa iv_eq
    have lohi': "lo' \<le> hi'" by auto
    have vo_new: "\<exists>z. apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea) \<omega> = Some z \<and>
                      lo' \<le> z \<and> z \<le> hi' \<and>
                      eval_sym_err (sym_op (binop_of_inplace iop) (sre_sym et_s) (sre_sym ea_s)) \<omega> = Some (of_int z)"
      if vo: "valid_outcome (srs_laws sst) \<omega>" for \<omega>
    proof -
      from ft vo obtain a where ha1: "re_val et \<omega> = Some a" "sre_lo et_s \<le> a" "a \<le> sre_hi et_s"
        "eval_sym_err (sre_sym et_s) \<omega> = Some (of_int a)" by blast
      from fa vo obtain b where hb1: "re_val ea \<omega> = Some b" "sre_lo ea_s \<le> b" "b \<le> sre_hi ea_s"
        "eval_sym_err (sre_sym ea_s) \<omega> = Some (of_int b)" by blast
      let ?z = "eval_int_binop (reg_binop_of_inplace iop) a b"
      from interval_binop_sound[OF ha1(2,3) hb1(2,3), of "reg_binop_of_inplace iop"] iv_eq
      have z_iv: "lo' \<le> ?z \<and> ?z \<le> hi'" by simp
      from in_sbits_interval[OF in_lo in_hi] z_iv have inz: "in_sbits w ?z" by simp
      with ha1(1) hb1(1) have av: "apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea) \<omega> = Some ?z"
        by (simp add: apply_int_binop_def)
      from ha1(4) hb1(4) eval_int_binop_of_int[of "reg_binop_of_inplace iop" a b] binop_of_inplace_eq[of iop]
      have ev: "eval_sym_err (sym_op (binop_of_inplace iop) (sre_sym et_s) (sre_sym ea_s)) \<omega> = Some (of_int ?z)"
        by simp
      from av z_iv ev show ?thesis by blast
    qed
    have const_new: "\<not> (re_is_rv et \<or> re_is_rv ea) \<Longrightarrow>
                     is_const_int_rv (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea))"
      using ft fa by (auto intro!: is_const_int_rv_binop)
    from ht have dom_eq': "dom ((rs_regs st)(target \<mapsto> e)) = dom (rs_regs st)" for e by auto
    have leaves_ok: "sym_leaves (sym_op (binop_of_inplace iop) (sre_sym et_s) (sre_sym ea_s)) \<subseteq> {..<length (srs_laws sst)}"
      using ft fa sym_leaves_op[of "binop_of_inplace iop" "sre_sym et_s" "sre_sym ea_s"] by blast
    have eq': "reg_state_equiv L st' sst'"
      unfolding st'_eq sst'_eq
    proof (rule reg_state_equiv_reg_upd[OF eq_st])
      show "wf_reg_state (RegState (rs_pool st) (rs_free st)
              ((rs_regs st)(target \<mapsto> RegEntry (re_qubits et) w
                (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea))
                (re_is_rv et \<or> re_is_rv ea) (re_epoch et + 1)
                ((amount, re_epoch ea) # re_writers et) (re_prepared et) (re_origins et \<union> re_origins ea)))
              (rs_released st) (rs_table st))"
        using wfr' st'_eq by simp
      show "rs_free st = {q. q < srs_pool sst \<and> \<not> srs_used sst q}"
        using free_eq .
      show "set (srs_live sst) = dom ((rs_regs st)(target \<mapsto> RegEntry (re_qubits et) w
              (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (re_val ea))
              (re_is_rv et \<or> re_is_rv ea) (re_epoch et + 1)
              ((amount, re_epoch ea) # re_writers et) (re_prepared et) (re_origins et \<union> re_origins ea)))"
        using live_dom dom_eq' by simp
    qed (use ft fa lohi' in_lo in_hi vo_new const_new leaves_ok in simp_all)
    from d_op eq' show ?thesis by blast
  next
    case (VRConstInplace iop target c w)
    with op_ok obtain et_s lo' hi' where
      w1: "w \<ge> 1" and ht_s: "srs_regs sst target = Some et_s" and wt_s: "sre_width et_s = w" and
      iv_eq: "interval_binop (reg_binop_of_inplace iop) (sre_lo et_s, sre_hi et_s) (c, c) = (lo', hi')" and
      in_lo: "in_sbits w lo'" and in_hi: "in_sbits w hi'" and
      sst'_eq: "sst' = SymRegState (srs_pool sst) (srs_used sst)
                                   ((srs_regs sst)(target \<mapsto> SymRegEntry (sre_qubits et_s) w
                                     (sym_op (binop_of_inplace iop) (sre_sym et_s) (SymRat (Rat.of_int c)))
                                     lo' hi' (sre_epoch et_s + 1)
                                     (sre_writers et_s) (sre_prepared et_s) (sre_origins et_s)))
                                   (srs_live sst) (srs_released sst) (srs_laws sst)"
      by (auto simp: sym_eval_reg_op_def Let_def split: if_splits option.splits prod.splits)
    from none_iff ht_s obtain et where ht: "rs_regs st target = Some et"
      by (cases "rs_regs st target") auto
    from entry_ok ht ht_s have ft:
      "re_qubits et = sre_qubits et_s \<and> re_width et = sre_width et_s \<and>
       re_is_rv et = sym_has_leaf (sre_sym et_s) \<and> re_epoch et = sre_epoch et_s \<and>
       re_writers et = sre_writers et_s \<and> re_prepared et = sre_prepared et_s \<and>
       re_origins et = set (sre_origins et_s) \<and>
       (\<not> re_is_rv et \<longrightarrow> is_const_int_rv (re_val et)) \<and>
       sre_lo et_s \<le> sre_hi et_s \<and> sym_leaves (sre_sym et_s) \<subseteq> {..<length (srs_laws sst)} \<and>
       (\<forall>\<omega>. valid_outcome (srs_laws sst) \<omega> \<longrightarrow>
          (\<exists>z. re_val et \<omega> = Some z \<and> sre_lo et_s \<le> z \<and> z \<le> sre_hi et_s \<and>
               eval_sym_err (sre_sym et_s) \<omega> = Some (of_int z)))" by blast
    from w1 ht wt_s ft
    obtain st' where d_op: "denote_reg_op L ret_reg st op = Some st'"
      and st'_eq: "st' = RegState (rs_pool st) (rs_free st)
                                  ((rs_regs st)(target \<mapsto> RegEntry (re_qubits et) w
                                    (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c))
                                    (re_is_rv et) (re_epoch et + 1)
                                    (re_writers et) (re_prepared et) (re_origins et)))
                                  (rs_released st) (rs_table st)"
      unfolding VRConstInplace by (simp add: denote_reg_op_def Let_def)
    from denote_reg_op_preserves_wf[OF wfr d_op] have wfr': "wf_reg_state st'" .
    from interval_binop_sound[of "sre_lo et_s" "sre_lo et_s" "sre_hi et_s" c c c
        "reg_binop_of_inplace iop"] ft iv_eq
    have lohi': "lo' \<le> hi'" by auto
    have vo_new: "\<exists>z. apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c) \<omega> = Some z \<and>
                      lo' \<le> z \<and> z \<le> hi' \<and>
                      eval_sym_err (sym_op (binop_of_inplace iop) (sre_sym et_s) (SymRat (Rat.of_int c))) \<omega> = Some (of_int z)"
      if vo: "valid_outcome (srs_laws sst) \<omega>" for \<omega>
    proof -
      from ft vo obtain a where ha1: "re_val et \<omega> = Some a" "sre_lo et_s \<le> a" "a \<le> sre_hi et_s"
        "eval_sym_err (sre_sym et_s) \<omega> = Some (of_int a)" by blast
      let ?z = "eval_int_binop (reg_binop_of_inplace iop) a c"
      from interval_binop_sound[OF ha1(2,3), of c c c "reg_binop_of_inplace iop"] iv_eq
      have z_iv: "lo' \<le> ?z \<and> ?z \<le> hi'" by simp
      from in_sbits_interval[OF in_lo in_hi] z_iv have inz: "in_sbits w ?z" by simp
      with ha1(1) have av: "apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c) \<omega> = Some ?z"
        by (simp add: apply_int_binop_def)
      from ha1(4) eval_int_binop_of_int[of "reg_binop_of_inplace iop" a c] binop_of_inplace_eq[of iop]
      have ev: "eval_sym_err (sym_op (binop_of_inplace iop) (sre_sym et_s) (SymRat (Rat.of_int c))) \<omega> = Some (of_int ?z)"
        by (simp add: Rat.of_int_def)
      from av z_iv ev show ?thesis by blast
    qed
    have const_new: "\<not> re_is_rv et \<Longrightarrow>
                     is_const_int_rv (apply_int_binop (reg_binop_of_inplace iop) w (re_val et) (\<lambda>_. Some c))"
      using ft by (auto intro!: is_const_int_rv_binop)
    from ht have dom_eq': "dom ((rs_regs st)(target \<mapsto> e)) = dom (rs_regs st)" for e by auto
    have eq': "reg_state_equiv L st' sst'"
      unfolding st'_eq sst'_eq
      by (intro reg_state_equiv_reg_upd[OF eq_st])
         (use wfr'[unfolded st'_eq] free_eq live_dom dom_eq' ft lohi' in_lo in_hi vo_new const_new
              sym_leaves_op[of "binop_of_inplace iop" "sre_sym et_s" "SymRat (Rat.of_int c)"] in auto)
    from d_op eq' show ?thesis by blast
  next
    case (VRRelease r)
    with op_ok obtain er_s where
      hr_s: "srs_regs sst r = Some er_s" and
      rok_s: "sym_reg_release_ok sst ret_reg r er_s" and
      sst'_eq: "sst' = SymRegState (srs_pool sst) (mark_qubits False (sre_qubits er_s) (srs_used sst))
                                   ((srs_regs sst)(r := None))
                                   (removeAll r (srs_live sst))
                                   (r # srs_released sst) (srs_laws sst)"
      by (auto simp: sym_eval_reg_op_def split: if_splits option.splits)
    from none_iff hr_s obtain er where hr: "rs_regs st r = Some er"
      by (cases "rs_regs st r") auto
    from entry_ok hr hr_s have fr:
      "re_qubits er = sre_qubits er_s \<and> re_writers er = sre_writers er_s \<and>
       re_prepared er = sre_prepared er_s" by blast
    have ws_ok: "reg_writers_intact (rs_regs st) (re_writers er)"
    proof (unfold reg_writers_intact_def, intro ballI)
      fix p assume hp: "p \<in> set (re_writers er)"
      obtain inp ep where p_eq: "p = (inp, ep)" by (cases p) auto
      from rok_s hp fr p_eq have "case srs_regs sst inp of Some ei \<Rightarrow> sre_epoch ei = ep | None \<Rightarrow> False"
        by (auto simp: sym_reg_release_ok_def sym_reg_writers_intact_def list_all_iff)
      then obtain ei_s where hinp_s: "srs_regs sst inp = Some ei_s" and ep_s: "sre_epoch ei_s = ep"
        by (auto split: option.splits)
      from none_iff[rule_format, of inp] hinp_s obtain ei where hinp: "rs_regs st inp = Some ei"
        by (cases "rs_regs st inp") auto
      from entry_ok hinp hinp_s ep_s p_eq
      show "case p of (inp, ep) \<Rightarrow> \<exists>ei. rs_regs st inp = Some ei \<and> re_epoch ei = ep"
        by auto
    qed
    have dep_ok: "re_prepared er \<longrightarrow> reg_no_live_dependents (rs_regs st) r"
    proof (intro impI, unfold reg_no_live_dependents_def, intro allI impI)
      fix d ed assume prep: "re_prepared er" and ne: "d \<noteq> r" and hd: "rs_regs st d = Some ed"
      from hd have "d \<in> dom (rs_regs st)" by blast
      with live_dom have d_live: "d \<in> set (srs_live sst)" by simp
      from none_iff[rule_format, of d] hd obtain ed_s where hd_s: "srs_regs sst d = Some ed_s"
        by (cases "srs_regs sst d") auto
      from rok_s prep fr d_live ne hd_s
      have "\<not> List.member (sre_origins ed_s) r"
        by (auto simp: sym_reg_release_ok_def sym_reg_no_live_dependents_def list_all_iff)
      with entry_ok hd hd_s show "r \<notin> re_origins ed" by auto
    qed
    from rok_s ws_ok dep_ok have rok: "reg_release_ok st ret_reg r er"
      by (simp add: reg_release_ok_def sym_reg_release_ok_def)
    from hr rok obtain st' where d_op: "denote_reg_op L ret_reg st op = Some st'"
      and st'_eq: "st' = RegState (rs_pool st) (rs_free st \<union> set (re_qubits er))
                                  ((rs_regs st)(r := None)) (insert r (rs_released st)) (rs_table st)"
      unfolding VRRelease by (simp add: denote_reg_op_def)
    from denote_reg_op_preserves_wf[OF wfr d_op] have wfr': "wf_reg_state st'" .
    have q_disj: "\<forall>q \<in> set (re_qubits er). q < rs_pool st \<and> q \<notin> rs_free st"
      using wfr hr unfolding wf_reg_state_def by blast
    have free': "rs_free st' = {q. q < srs_pool sst' \<and> \<not> srs_used sst' q}"
      using free_eq pool_eq q_disj fr st'_eq sst'_eq
      by (auto simp: mark_qubits_set)
    have entry_rel:
      "re_qubits er' = sre_qubits ser' \<and> re_width er' = sre_width ser' \<and>
       re_is_rv er' = sym_has_leaf (sre_sym ser') \<and> re_epoch er' = sre_epoch ser' \<and>
       re_writers er' = sre_writers ser' \<and> re_prepared er' = sre_prepared ser' \<and>
       re_origins er' = set (sre_origins ser') \<and>
       (\<not> re_is_rv er' \<longrightarrow> is_const_int_rv (re_val er')) \<and>
       sre_lo ser' \<le> sre_hi ser' \<and> in_sbits (sre_width ser') (sre_lo ser') \<and>
       in_sbits (sre_width ser') (sre_hi ser') \<and>
       sym_leaves (sre_sym ser') \<subseteq> {..<length (srs_laws sst)} \<and>
       (\<forall>\<omega>. valid_outcome (srs_laws sst) \<omega> \<longrightarrow>
          (\<exists>z. re_val er' \<omega> = Some z \<and> sre_lo ser' \<le> z \<and> z \<le> sre_hi ser' \<and>
               eval_sym_err (sre_sym ser') \<omega> = Some (of_int z)))"
      if "((rs_regs st)(r := None)) ra = Some er'"
        and "((srs_regs sst)(r := None)) ra = Some ser'" for ra er' ser'
      using that entry_ok by (auto split: if_splits)
    have eq': "reg_state_equiv L st' sst'"
      unfolding st'_eq sst'_eq reg_state_equiv_def
      using wfr'[unfolded st'_eq] pool_eq free'[unfolded st'_eq sst'_eq] rel_eq live_dom
        tbl_eq laws_ok none_iff entry_rel
      by auto
    from d_op eq' show ?thesis by blast
  qed
qed

lemma sym_eval_reg_ops_sound:
  assumes wfl: "wf_int_range_law_env L"
  shows "reg_state_equiv L st sst \<Longrightarrow>
         sym_eval_reg_ops ret_reg sst ops = Some sst' \<Longrightarrow>
         \<exists>st'. denote_reg_ops L ret_reg st ops = Some st' \<and> reg_state_equiv L st' sst'"
proof (induction ops arbitrary: st sst)
  case Nil
  then show ?case by simp
next
  case (Cons op ops)
  from Cons.prems(2) obtain sst1 where
    s1: "sym_eval_reg_op ret_reg sst op = Some sst1" and
    s2: "sym_eval_reg_ops ret_reg sst1 ops = Some sst'"
    by (auto split: option.splits)
  from sym_eval_reg_op_sound[OF wfl Cons.prems(1) s1] obtain st1 where
    d1: "denote_reg_op L ret_reg st op = Some st1" and
    eq1: "reg_state_equiv L st1 sst1" by blast
  from Cons.IH[OF eq1 s2] d1 show ?case by simp
qed

theorem sym_eval_reg_sound:
  assumes wfl: "wf_int_range_law_env L"
    and reg_ok: "sym_eval_reg p = Some (s, laws_info)"
  shows "sym_leaves s \<subseteq> {..<length laws_info} \<and>
         (\<forall>(k, lo, hi) \<in> set laws_info. lo < hi \<and> k = range_law_key lo hi) \<and>
         denote_reg L p = Some (out_law (table_of_laws L (map fst laws_info)) (sem_sym_scalar s))"
proof -
  from wfl have wf_L: "wf_law_env L" by (rule wf_int_range_law_env_imp_wf)
  obtain pool ops ret_reg where p_eq: "p = RegProg pool ops ret_reg" by (cases p) auto
  with reg_ok obtain sst ser where
    ops_ok: "sym_eval_reg_ops ret_reg (init_sym_reg_state pool) ops = Some sst" and
    ret_s: "srs_regs sst ret_reg = Some ser" and
    s_eq: "s = sre_sym ser" and laws_eq: "laws_info = srs_laws sst"
    by (auto simp: sym_eval_reg_def split: option.splits)
  from sym_eval_reg_ops_sound[OF wfl reg_state_equiv_init ops_ok] obtain st where
    d_ops: "denote_reg_ops L ret_reg (init_reg_state pool) ops = Some st" and
    eq_end: "reg_state_equiv L st sst" by blast
  note D = reg_state_equiv_D[OF eq_end]
  note wfr = D(1) and none_iff = D(8) and entry_ok = D(9)
  from D(6) laws_eq have tbl_eq: "rs_table st = table_of_laws L (map fst laws_info)" by simp
  from D(7) laws_eq have laws_ok: "\<forall>(k, lo, hi) \<in> set laws_info. lo < hi \<and> k = range_law_key lo hi" by simp
  from none_iff ret_s obtain er where ret_e: "rs_regs st ret_reg = Some er"
    by (cases "rs_regs st ret_reg") auto
  from entry_ok[rule_format, OF ret_e ret_s] s_eq laws_eq have
    rv_eq: "re_is_rv er = sym_has_leaf s" and
    const_eq: "\<not> re_is_rv er \<Longrightarrow> is_const_int_rv (re_val er)" and
    sub_s: "sym_leaves s \<subseteq> {..<length laws_info}" and
    vo_ok: "\<forall>\<omega>. valid_outcome laws_info \<omega> \<longrightarrow>
              (\<exists>z. re_val er \<omega> = Some z \<and> eval_sym_err s \<omega> = Some (of_int z))"
    by blast+
  let ?\<Sigma> = "table_of_laws L (map fst laws_info)"
  from wfr tbl_eq have wft: "wf_table ?\<Sigma>" by (simp add: wf_reg_state_def)
  from AE_valid_outcome[OF wfl laws_ok] have ae_vo: "AE \<omega> in P_table ?\<Sigma>. valid_outcome laws_info \<omega>" .
  from valid_outcome_witness[OF laws_ok] obtain \<omega>0 where vo0: "valid_outcome laws_info \<omega>0" by blast
  have out_eq: "out_law (rs_table st) (reg_entry_scalar er) = out_law ?\<Sigma> (sem_sym_scalar s)"
  proof (cases "re_is_rv er")
    case False
    with rv_eq have nl: "\<not> sym_has_leaf s" by simp
    from vo_ok[rule_format, OF vo0] obtain z where
      rz: "re_val er \<omega>0 = Some z" and ez: "eval_sym_err s \<omega>0 = Some (of_int z)" by blast
    from const_eq[OF False, unfolded is_const_int_rv_def] rz
    have r_none: "re_val er (\<lambda>_. None) = Some z" by metis
    from eval_sym_err_const[OF nl, of "\<lambda>_. None" \<omega>0] ez
    have e_none: "eval_sym_err s (\<lambda>_. None) = Some (of_int z)" by simp
    from False nl r_none e_none tbl_eq show ?thesis
      by (simp add: reg_entry_scalar_def sem_sym_scalar_def)
  next
    case True
    with rv_eq have hl: "sym_has_leaf s" by simp
    from wfr ret_e tbl_eq
    have m1: "(\<lambda>\<omega>. map_option of_int (re_val er \<omega>)) \<in> measurable (P_table ?\<Sigma>) real_err_M"
      by (simp add: wf_reg_state_def)
    from wf_eval_sym_err[of s] is_rv_measurable_P_table[OF wft]
    have m2: "eval_sym_err s \<in> measurable (P_table ?\<Sigma>) real_err_M" by blast
    have ae_eq: "AE \<omega> in P_table ?\<Sigma>. map_option of_int (re_val er \<omega>) = eval_sym_err s \<omega>"
      using ae_vo
    proof (rule AE_mp, intro AE_I2 impI)
      fix \<omega> assume vo: "valid_outcome laws_info \<omega>"
      from vo_ok[rule_format, OF vo] obtain z where
        "re_val er \<omega> = Some z" "eval_sym_err s \<omega> = Some (of_int z)" by blast
      then show "map_option of_int (re_val er \<omega>) = eval_sym_err s \<omega>" by simp
    qed
    from distr_cong_AE[OF refl refl ae_eq m1 m2] True hl tbl_eq
    show ?thesis by (simp add: reg_entry_scalar_def sem_sym_scalar_def)
  qed
  from p_eq d_ops ret_e sub_s laws_ok out_eq
  show ?thesis by (simp add: denote_reg_def)
qed

end
