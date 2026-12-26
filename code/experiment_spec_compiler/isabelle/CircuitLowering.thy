theory CircuitLowering
  imports CircuitIR
begin

section \<open>Power-of-Two Detection and Exact Reversible Gate Gadgets\<close>

text \<open>
  Executable, total lowering from \<open>reg_prog\<close> to \<open>circ_prog\<close> over the
  exact reversible + Hadamard gate set \<open>{GX, GH, GCX, GCCX}\<close> (zero \<open>cp\<close> gates,
  zero multi-controlled gates outside Toffoli). Non-power-of-two \<open>VRPrepDist\<close>
  ranges and ill-formed programs fail closed with \<open>Inl err\<close>.
\<close>

function pow2_log_nat :: "nat \<Rightarrow> nat option" where
  "pow2_log_nat n =
     (if n = 0 then None
      else if n = 1 then Some 0
      else if n mod 2 = 0 then map_option Suc (pow2_log_nat (n div 2))
      else None)"
  by pat_completeness auto
termination by (relation "Wellfounded.measure id") auto

declare pow2_log_nat.simps[simp del]

lemma pow2_log_nat_sound:
  "pow2_log_nat n = Some k \<Longrightarrow> n = 2 ^ k"
proof (induction n arbitrary: k rule: pow2_log_nat.induct)
  case (1 n)
  show ?case
  proof (cases "n = 0")
    case True
    then show ?thesis using 1 by (subst (asm) pow2_log_nat.simps) simp
  next
    case n0: False
    show ?thesis
    proof (cases "n = 1")
      case True
      then show ?thesis using 1 by (subst (asm) pow2_log_nat.simps) simp
    next
      case n1: False
      show ?thesis
      proof (cases "n mod 2 = 0")
        case False
        then show ?thesis using 1 n0 n1 by (subst (asm) pow2_log_nat.simps) simp
      next
        case ev: True
        from 1 n0 n1 ev obtain k' where
          ih: "pow2_log_nat (n div 2) = Some k'" and k_eq: "k = Suc k'"
          by (subst (asm) pow2_log_nat.simps) auto
        from 1(1)[OF n0 n1 ev ih] k_eq ev show ?thesis by auto
      qed
    qed
  qed
qed

lemma pow2_log_nat_complete[simp]:
  "pow2_log_nat (2 ^ k) = Some k"
proof (induction k)
  case 0
  then show ?case by (subst pow2_log_nat.simps) simp
next
  case (Suc k)
  have ne0: "(2 :: nat) ^ Suc k \<noteq> 0" by simp
  have ne1: "(2 :: nat) ^ Suc k \<noteq> 1" by simp
  have ev: "(2 :: nat) ^ Suc k mod 2 = 0" by simp
  have dv: "(2 :: nat) ^ Suc k div 2 = 2 ^ k" by simp
  show ?case
    by (subst pow2_log_nat.simps) (simp add: ne0 ne1 ev dv Suc.IH)
qed

definition pow2_log :: "int \<Rightarrow> nat option" where
  "pow2_log d = (if d > 0 then pow2_log_nat (nat d) else None)"

lemma pow2_log_iff: "pow2_log d = Some k \<longleftrightarrow> d = 2 ^ k"
proof
  assume "pow2_log d = Some k"
  then have "d > 0" and "pow2_log_nat (nat d) = Some k"
    by (auto simp: pow2_log_def split: if_splits)
  from pow2_log_nat_sound[OF this(2)] this(1) show "d = 2 ^ k"
  proof -
    assume "d > 0" and h: "nat d = 2 ^ k"
    have "d = int (nat d)" using \<open>d > 0\<close> by simp
    also have "... = int (2 ^ k)" using h by simp
    also have "... = (2 :: int) ^ k" by (simp add: of_nat_power)
    finally show ?thesis .
  qed
next
  assume "d = 2 ^ k"
  then show "pow2_log d = Some k"
    by (simp add: pow2_log_def nat_power_eq)
qed

fun load_nat_gates :: "nat list \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "load_nat_gates [] _ = []"
| "load_nat_gates (q # qs) n = (if odd n then [GX q] else []) @ load_nat_gates qs (n div 2)"

definition load_const_gates :: "nat list \<Rightarrow> int \<Rightarrow> circ_gate list" where
  "load_const_gates qs c = load_nat_gates qs (nat (c mod 2 ^ length qs))"

definition hadamard_low_gates :: "nat list \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "hadamard_low_gates qs k = map GH (take k qs)"

definition maj_gates :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "maj_gates c b a = [GCX a b, GCX a c, GCCX c b a]"

definition uma_gates :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "uma_gates c b a = [GCCX c b a, GCX a c, GCX c b]"

fun cuccaro_rec :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> circ_gate list" where
  "cuccaro_rec c [b] [a] = [GCX a b, GCX c b]"
| "cuccaro_rec c (b # bs) (a # as) =
     maj_gates c b a @ cuccaro_rec a bs as @ uma_gates c b a"
| "cuccaro_rec _ _ _ = []"

definition copy_signed_gates :: "nat list \<Rightarrow> nat list \<Rightarrow> circ_gate list" where
  "copy_signed_gates src dst =
     map (\<lambda>i. GCX (if i < length src then src ! i else last src) (dst ! i)) [0..<length dst]"

definition add_const_gates :: "nat list \<Rightarrow> int \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "add_const_gates acc c tmp carry_q =
     (if c mod 2 ^ length acc = 0 then []
      else let lgs = load_const_gates tmp c
           in lgs @ cuccaro_rec carry_q acc tmp @ rev_gate_list lgs)"

definition add_signed_gates :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "add_signed_gates acc src tmp carry_q =
     (if length src = length acc
      then cuccaro_rec carry_q acc src
      else let cgs = copy_signed_gates src tmp
           in cgs @ cuccaro_rec carry_q acc tmp @ rev_gate_list cgs)"

definition sub_signed_gates :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "sub_signed_gates acc src tmp carry_q =
     (if length src = length acc
      then rev_gate_list (cuccaro_rec carry_q acc src)
      else let cgs = copy_signed_gates src tmp
           in cgs @ rev_gate_list (cuccaro_rec carry_q acc tmp) @ rev_gate_list cgs)"

definition copy_ctrl_shifted_gates :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "copy_ctrl_shifted_gates ctrl src tmp sh =
     map (\<lambda>i. let s = if i < length src then src ! i else last src
              in if s = ctrl then GCX s (tmp ! (i + sh))
                 else GCCX ctrl s (tmp ! (i + sh)))
         [0..<length tmp - sh]"

definition mul_signed_gates :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "mul_signed_gates dst lhs rhs tmp carry_q =
     concat (map (\<lambda>j. let ctrl = if j < length rhs then rhs ! j else last rhs;
                          cgs = copy_ctrl_shifted_gates ctrl lhs tmp j
                      in cgs @ cuccaro_rec carry_q dst tmp @ rev_gate_list cgs)
                 [0..<length dst])"

definition prep_dist_gates :: "nat list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "prep_dist_gates qs lo k tmp carry_q =
     (if lo mod 2 ^ k = 0
      then hadamard_low_gates qs k @ load_const_gates qs lo
      else hadamard_low_gates qs k @ add_const_gates qs lo tmp carry_q)"

definition inplace_gates :: "reg_inplace_op \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "inplace_gates iop acc src tmp carry_q =
     (case iop of
        RIAdd \<Rightarrow> add_signed_gates acc src tmp carry_q
      | RISub \<Rightarrow> sub_signed_gates acc src tmp carry_q)"

definition const_inplace_gates :: "reg_inplace_op \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "const_inplace_gates iop acc c tmp carry_q =
     (case iop of
        RIAdd \<Rightarrow> add_const_gates acc c tmp carry_q
      | RISub \<Rightarrow> rev_gate_list (add_const_gates acc c tmp carry_q))"

definition binop_gates :: "reg_binop \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> circ_gate list" where
  "binop_gates bop dst lhs rhs tmp carry_q =
     (case bop of
        RAdd \<Rightarrow> copy_signed_gates lhs dst @ add_signed_gates dst rhs tmp carry_q
      | RSub \<Rightarrow> copy_signed_gates lhs dst @ sub_signed_gates dst rhs tmp carry_q
      | RMul \<Rightarrow> mul_signed_gates dst lhs rhs tmp carry_q)"

section \<open>Lowering State and Executable Compiler\<close>

fun op_width :: "reg_op \<Rightarrow> nat" where
  "op_width (VRPrepConst _ _ _ w) = w"
| "op_width (VRPrepDist _ _ _ _ w) = w"
| "op_width (VRBinOp _ _ _ _ _ w) = w"
| "op_width (VRInplace _ _ _ w) = w"
| "op_width (VRConstInplace _ _ _ w) = w"
| "op_width (VRRelease _) = 0"

fun max_op_width :: "reg_op list \<Rightarrow> nat" where
  "max_op_width [] = 0"
| "max_op_width (op # ops) = max (op_width op) (max_op_width ops)"

lemma op_width_le_max_op_width:
  "op \<in> set ops \<Longrightarrow> op_width op \<le> max_op_width ops"
  by (induction ops) auto

datatype circ_reg_entry =
  CircRegEntry
    (cre_qubits: "qubit_id list")
    (cre_width: nat)
    (cre_epoch: nat)
    (cre_writers: "(reg_id \<times> nat) list")
    (cre_prepared: bool)
    (cre_origins: "reg_id set")
    (cre_gates: "circ_gate list")

datatype circ_lower_state =
  CircLowerState
    (cl_pool: nat)
    (cl_carry: nat)
    (cl_tmp: "nat list")
    (cl_total: nat)
    (cl_free: "qubit_id set")
    (cl_regs: "reg_id \<Rightarrow> circ_reg_entry option")
    (cl_released: "reg_id set")
    (cl_gates: "circ_gate list")

definition init_circ_lower_state :: "nat \<Rightarrow> nat \<Rightarrow> circ_lower_state" where
  "init_circ_lower_state pool tmp_w =
     CircLowerState pool pool [pool + 1 ..< pool + 1 + tmp_w] (pool + 1 + tmp_w)
                    {..<pool} Map.empty {} []"

definition cl_qubits_ok :: "circ_lower_state \<Rightarrow> qubit_id list \<Rightarrow> nat \<Rightarrow> bool" where
  "cl_qubits_ok st qs w \<longleftrightarrow>
     w \<ge> 1 \<and> length qs = w \<and> distinct qs \<and> set qs \<subseteq> cl_free st \<and> set qs \<subseteq> {..<cl_pool st}"

definition cl_fresh :: "circ_lower_state \<Rightarrow> reg_id \<Rightarrow> bool" where
  "cl_fresh st r \<longleftrightarrow> r \<notin> dom (cl_regs st) \<and> r \<notin> cl_released st"

definition cl_writers_intact :: "(reg_id \<Rightarrow> circ_reg_entry option) \<Rightarrow> (reg_id \<times> nat) list \<Rightarrow> bool" where
  "cl_writers_intact regs ws \<longleftrightarrow>
     (\<forall>(inp, ep) \<in> set ws. \<exists>ei. regs inp = Some ei \<and> cre_epoch ei = ep)"

definition cl_no_live_dependents :: "(reg_id \<Rightarrow> circ_reg_entry option) \<Rightarrow> reg_id \<Rightarrow> bool" where
  "cl_no_live_dependents regs r \<longleftrightarrow>
     (\<forall>d ed. d \<noteq> r \<longrightarrow> regs d = Some ed \<longrightarrow> r \<notin> cre_origins ed)"

definition cl_release_ok :: "circ_lower_state \<Rightarrow> reg_id \<Rightarrow> reg_id \<Rightarrow> circ_reg_entry \<Rightarrow> bool" where
  "cl_release_ok st ret_reg r er \<longleftrightarrow>
     r \<noteq> ret_reg \<and>
     cl_writers_intact (cl_regs st) (cre_writers er) \<and>
     (cre_prepared er \<longrightarrow> cl_no_live_dependents (cl_regs st) r)"

definition lower_reg_op :: "reg_id \<Rightarrow> circ_lower_state \<Rightarrow> reg_op \<Rightarrow> string + circ_lower_state" where
  "lower_reg_op ret_reg st op =
     (case op of
        VRPrepConst r qs v w \<Rightarrow>
          if cl_fresh st r \<and> cl_qubits_ok st qs w
          then let gs = load_const_gates qs v;
                   e = CircRegEntry qs w 0 [] False {} gs
               in Inr (CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                      (cl_free st - set qs) ((cl_regs st)(r \<mapsto> e))
                                      (cl_released st) (cl_gates st @ gs))
          else Inl ''invalid vreg.prep_const''
      | VRPrepDist r qs lo hi w \<Rightarrow>
          if cl_fresh st r \<and> cl_qubits_ok st qs w \<and> lo < hi \<and> in_sbits w lo \<and> in_sbits w (hi - 1)
          then (case pow2_log (hi - lo) of
                  None \<Rightarrow> Inl ''non-power-of-two range requires angle synthesis''
                | Some k \<Rightarrow>
                    if k \<le> w \<and> w \<le> length (cl_tmp st)
                    then let tmp = take w (cl_tmp st);
                             gs = prep_dist_gates qs lo k tmp (cl_carry st);
                             e = CircRegEntry qs w 0 [] True {r} gs
                         in Inr (CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                                (cl_free st - set qs) ((cl_regs st)(r \<mapsto> e))
                                                (cl_released st) (cl_gates st @ gs))
                    else Inl ''vreg.prep_dist range exceeds register width'')
          else Inl ''invalid vreg.prep_dist''
      | VRBinOp bop dst qs lhs rhs w \<Rightarrow>
          if cl_fresh st dst \<and> cl_qubits_ok st qs w \<and> w \<le> length (cl_tmp st)
          then (case (cl_regs st lhs, cl_regs st rhs) of
                  (Some el, Some er) \<Rightarrow>
                    let tmp = take w (cl_tmp st);
                        gs = binop_gates bop qs (cre_qubits el) (cre_qubits er) tmp (cl_carry st);
                        ws = [(lhs, cre_epoch el), (rhs, cre_epoch er)];
                        orgs = cre_origins el \<union> cre_origins er;
                        e = CircRegEntry qs w 0 ws False orgs gs
                    in Inr (CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                           (cl_free st - set qs) ((cl_regs st)(dst \<mapsto> e))
                                           (cl_released st) (cl_gates st @ gs))
                | _ \<Rightarrow> Inl ''vreg binary op references unknown register'')
          else Inl ''invalid vreg binary op''
      | VRInplace iop target amount w \<Rightarrow>
          if w \<ge> 1 \<and> target \<noteq> amount \<and> w \<le> length (cl_tmp st)
          then (case (cl_regs st target, cl_regs st amount) of
                  (Some et, Some ea) \<Rightarrow>
                    if cre_width et = w
                    then let tmp = take w (cl_tmp st);
                             gs = inplace_gates iop (cre_qubits et) (cre_qubits ea) tmp (cl_carry st);
                             ws = (amount, cre_epoch ea) # cre_writers et;
                             orgs = cre_origins et \<union> cre_origins ea;
                             et' = CircRegEntry (cre_qubits et) w (cre_epoch et + 1)
                                                ws (cre_prepared et) orgs (cre_gates et @ gs)
                         in Inr (CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                                (cl_free st) ((cl_regs st)(target \<mapsto> et'))
                                                (cl_released st) (cl_gates st @ gs))
                    else Inl ''vreg inplace width mismatch''
                | _ \<Rightarrow> Inl ''vreg inplace references unknown register'')
          else Inl ''invalid vreg inplace op''
      | VRConstInplace iop target c w \<Rightarrow>
          if w \<ge> 1 \<and> w \<le> length (cl_tmp st)
          then (case cl_regs st target of
                  Some et \<Rightarrow>
                    if cre_width et = w
                    then let tmp = take w (cl_tmp st);
                             gs = const_inplace_gates iop (cre_qubits et) c tmp (cl_carry st);
                             et' = CircRegEntry (cre_qubits et) w (cre_epoch et + 1)
                                                (cre_writers et) (cre_prepared et) (cre_origins et)
                                                (cre_gates et @ gs)
                         in Inr (CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                                (cl_free st) ((cl_regs st)(target \<mapsto> et'))
                                                (cl_released st) (cl_gates st @ gs))
                    else Inl ''vreg const inplace width mismatch''
                | None \<Rightarrow> Inl ''vreg const inplace references unknown register'')
          else Inl ''invalid vreg const inplace op''
      | VRRelease r \<Rightarrow>
          (case cl_regs st r of
             Some er \<Rightarrow>
               if cl_release_ok st ret_reg r er
               then let gs = rev_gate_list (cre_gates er)
                    in Inr (CircLowerState (cl_pool st) (cl_carry st) (cl_tmp st) (cl_total st)
                                           (cl_free st \<union> set (cre_qubits er))
                                           ((cl_regs st)(r := None))
                                           (insert r (cl_released st))
                                           (cl_gates st @ gs))
               else Inl ''vreg.release failed reversibility check''
           | None \<Rightarrow> Inl ''vreg.release references unknown register''))"

fun lower_reg_ops :: "reg_id \<Rightarrow> circ_lower_state \<Rightarrow> reg_op list \<Rightarrow> string + circ_lower_state" where
  "lower_reg_ops _ st [] = Inr st"
| "lower_reg_ops ret_reg st (op # ops) =
     (case lower_reg_op ret_reg st op of
        Inl err \<Rightarrow> Inl err
      | Inr st' \<Rightarrow> lower_reg_ops ret_reg st' ops)"

definition lower_reg_to_circ :: "reg_prog \<Rightarrow> string + circ_prog" where
  "lower_reg_to_circ rp =
     (case rp of
        RegProg pool ops ret_reg \<Rightarrow>
          let tmp_w = max_op_width ops
          in (case lower_reg_ops ret_reg (init_circ_lower_state pool tmp_w) ops of
                Inl err \<Rightarrow> Inl err
              | Inr st \<Rightarrow>
                  (case cl_regs st ret_reg of
                     None \<Rightarrow> Inl ''returned register is not live''
                   | Some er \<Rightarrow> Inr (CircProg (cl_total st) (cl_gates st) (cre_qubits er)))))"

end
