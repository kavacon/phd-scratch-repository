theory Export
  imports CLI "HOL-Library.Code_Target_Numeral"
begin

section \<open>Poly/ML Warning-Free Code Equations\<close>

lemma equal_bool_code[code]:
  "HOL.equal (a :: bool) b \<longleftrightarrow> (if a then b else \<not> b)"
  by (cases a) (simp_all add: equal_bool_def)

lemma nth_code[code]:
  "(xs :: 'a list) ! n =
     (case xs of
        [] \<Rightarrow> Code.abort (STR ''nth: index out of bounds'') (\<lambda>_. [] ! n)
      | x # xs' \<Rightarrow> if n = 0 then x else xs' ! (n - 1))"
  by (cases xs; cases n) simp_all

section \<open>Executable List-Backed Refinement for \<open>lower_reg_to_circ\<close>\<close>

datatype exec_circ_reg_entry =
  ExecCircRegEntry
    (ecre_qubits: "qubit_id list")
    (ecre_width: nat)
    (ecre_epoch: nat)
    (ecre_writers: "(reg_id \<times> nat) list")
    (ecre_prepared: bool)
    (ecre_origins: "reg_id list")
    (ecre_gates: "circ_gate list")

datatype exec_circ_lower_state =
  ExecCircLowerState
    (ecl_pool: nat)
    (ecl_carry: nat)
    (ecl_tmp: "nat list")
    (ecl_total: nat)
    (ecl_free: "qubit_id list")
    (ecl_regs: "reg_id \<Rightarrow> exec_circ_reg_entry option")
    (ecl_live: "reg_id list")
    (ecl_released: "reg_id list")
    (ecl_gates: "circ_gate list")

definition abs_cre :: "exec_circ_reg_entry \<Rightarrow> circ_reg_entry" where
  "abs_cre e =
     CircRegEntry (ecre_qubits e) (ecre_width e) (ecre_epoch e)
                  (ecre_writers e) (ecre_prepared e) (set (ecre_origins e)) (ecre_gates e)"

definition rel_cl_state :: "circ_lower_state \<Rightarrow> exec_circ_lower_state \<Rightarrow> bool" where
  "rel_cl_state st est \<longleftrightarrow>
     cl_pool st = ecl_pool est \<and>
     cl_carry st = ecl_carry est \<and>
     cl_tmp st = ecl_tmp est \<and>
     cl_total st = ecl_total est \<and>
     cl_free st = set (ecl_free est) \<and>
     cl_regs st = map_option abs_cre \<circ> ecl_regs est \<and>
     set (ecl_live est) = dom (ecl_regs est) \<and>
     cl_released st = set (ecl_released est) \<and>
     cl_gates st = ecl_gates est"

definition exec_init_circ_lower_state :: "nat \<Rightarrow> nat \<Rightarrow> exec_circ_lower_state" where
  "exec_init_circ_lower_state pool tmp_w =
     ExecCircLowerState pool pool [pool + 1 ..< pool + 1 + tmp_w] (pool + 1 + tmp_w)
                        [0..<pool] Map.empty [] [] []"

definition exec_cl_qubits_ok :: "exec_circ_lower_state \<Rightarrow> qubit_id list \<Rightarrow> nat \<Rightarrow> bool" where
  "exec_cl_qubits_ok est qs w \<longleftrightarrow>
     w \<ge> 1 \<and> length qs = w \<and> distinct qs \<and>
     list_all (\<lambda>q. List.member (ecl_free est) q \<and> q < ecl_pool est) qs"

definition exec_cl_fresh :: "exec_circ_lower_state \<Rightarrow> reg_id \<Rightarrow> bool" where
  "exec_cl_fresh est r \<longleftrightarrow>
     ecl_regs est r = None \<and> \<not> List.member (ecl_released est) r"

definition exec_cl_writers_intact ::
  "(reg_id \<Rightarrow> exec_circ_reg_entry option) \<Rightarrow> (reg_id \<times> nat) list \<Rightarrow> bool" where
  "exec_cl_writers_intact regs ws \<longleftrightarrow>
     list_all (\<lambda>(inp, ep). case regs inp of Some ei \<Rightarrow> ecre_epoch ei = ep | None \<Rightarrow> False) ws"

definition exec_cl_no_live_dependents :: "exec_circ_lower_state \<Rightarrow> reg_id \<Rightarrow> bool" where
  "exec_cl_no_live_dependents est r \<longleftrightarrow>
     list_all (\<lambda>d. d = r \<or>
       (case ecl_regs est d of
          Some ed \<Rightarrow> \<not> List.member (ecre_origins ed) r
        | None \<Rightarrow> True)) (ecl_live est)"

definition exec_cl_release_ok ::
  "exec_circ_lower_state \<Rightarrow> reg_id \<Rightarrow> reg_id \<Rightarrow> exec_circ_reg_entry \<Rightarrow> bool" where
  "exec_cl_release_ok est ret_reg r er \<longleftrightarrow>
     r \<noteq> ret_reg \<and>
     exec_cl_writers_intact (ecl_regs est) (ecre_writers er) \<and>
     (ecre_prepared er \<longrightarrow> exec_cl_no_live_dependents est r)"

definition exec_lower_reg_op ::
  "reg_id \<Rightarrow> exec_circ_lower_state \<Rightarrow> reg_op \<Rightarrow> string + exec_circ_lower_state" where
  "exec_lower_reg_op ret_reg est op =
     (case op of
        VRPrepConst r qs v w \<Rightarrow>
          if exec_cl_fresh est r \<and> exec_cl_qubits_ok est qs w
          then let gs = load_const_gates qs v;
                   e = ExecCircRegEntry qs w 0 [] False [] gs
               in Inr (ExecCircLowerState (ecl_pool est) (ecl_carry est) (ecl_tmp est) (ecl_total est)
                                          (filter (\<lambda>q. \<not> List.member qs q) (ecl_free est))
                                          ((ecl_regs est)(r \<mapsto> e))
                                          (r # ecl_live est)
                                          (ecl_released est)
                                          (ecl_gates est @ gs))
          else Inl ''invalid vreg.prep_const''
      | VRPrepDist r qs lo hi w \<Rightarrow>
          if exec_cl_fresh est r \<and> exec_cl_qubits_ok est qs w \<and>
             lo < hi \<and> in_sbits w lo \<and> in_sbits w (hi - 1)
          then (case pow2_log (hi - lo) of
                  None \<Rightarrow> Inl ''non-power-of-two range requires angle synthesis''
                | Some k \<Rightarrow>
                    if k \<le> w \<and> w \<le> length (ecl_tmp est)
                    then let tmp = take w (ecl_tmp est);
                             gs = prep_dist_gates qs lo k tmp (ecl_carry est);
                             e = ExecCircRegEntry qs w 0 [] True [r] gs
                         in Inr (ExecCircLowerState (ecl_pool est) (ecl_carry est) (ecl_tmp est) (ecl_total est)
                                                    (filter (\<lambda>q. \<not> List.member qs q) (ecl_free est))
                                                    ((ecl_regs est)(r \<mapsto> e))
                                                    (r # ecl_live est)
                                                    (ecl_released est)
                                                    (ecl_gates est @ gs))
                    else Inl ''vreg.prep_dist range exceeds register width'')
          else Inl ''invalid vreg.prep_dist''
      | VRBinOp bop dst qs lhs rhs w \<Rightarrow>
          if exec_cl_fresh est dst \<and> exec_cl_qubits_ok est qs w \<and> w \<le> length (ecl_tmp est)
          then (case (ecl_regs est lhs, ecl_regs est rhs) of
                  (Some el, Some er) \<Rightarrow>
                    let tmp = take w (ecl_tmp est);
                        gs = binop_gates bop qs (ecre_qubits el) (ecre_qubits er) tmp (ecl_carry est);
                        ws = [(lhs, ecre_epoch el), (rhs, ecre_epoch er)];
                        orgs = union_reg_list (ecre_origins el) (ecre_origins er);
                        e = ExecCircRegEntry qs w 0 ws False orgs gs
                    in Inr (ExecCircLowerState (ecl_pool est) (ecl_carry est) (ecl_tmp est) (ecl_total est)
                                               (filter (\<lambda>q. \<not> List.member qs q) (ecl_free est))
                                               ((ecl_regs est)(dst \<mapsto> e))
                                               (dst # ecl_live est)
                                               (ecl_released est)
                                               (ecl_gates est @ gs))
                | _ \<Rightarrow> Inl ''vreg binary op references unknown register'')
          else Inl ''invalid vreg binary op''
      | VRInplace iop target amount w \<Rightarrow>
          if w \<ge> 1 \<and> target \<noteq> amount \<and> w \<le> length (ecl_tmp est)
          then (case (ecl_regs est target, ecl_regs est amount) of
                  (Some et, Some ea) \<Rightarrow>
                    if ecre_width et = w
                    then let tmp = take w (ecl_tmp est);
                             gs = inplace_gates iop (ecre_qubits et) (ecre_qubits ea) tmp (ecl_carry est);
                             ws = (amount, ecre_epoch ea) # ecre_writers et;
                             orgs = union_reg_list (ecre_origins et) (ecre_origins ea);
                             et' = ExecCircRegEntry (ecre_qubits et) w (ecre_epoch et + 1)
                                                    ws (ecre_prepared et) orgs (ecre_gates et @ gs)
                         in Inr (ExecCircLowerState (ecl_pool est) (ecl_carry est) (ecl_tmp est) (ecl_total est)
                                                    (ecl_free est)
                                                    ((ecl_regs est)(target \<mapsto> et'))
                                                    (ecl_live est)
                                                    (ecl_released est)
                                                    (ecl_gates est @ gs))
                    else Inl ''vreg inplace width mismatch''
                | _ \<Rightarrow> Inl ''vreg inplace references unknown register'')
          else Inl ''invalid vreg inplace op''
      | VRConstInplace iop target c w \<Rightarrow>
          if w \<ge> 1 \<and> w \<le> length (ecl_tmp est)
          then (case ecl_regs est target of
                  Some et \<Rightarrow>
                    if ecre_width et = w
                    then let tmp = take w (ecl_tmp est);
                             gs = const_inplace_gates iop (ecre_qubits et) c tmp (ecl_carry est);
                             et' = ExecCircRegEntry (ecre_qubits et) w (ecre_epoch et + 1)
                                                    (ecre_writers et) (ecre_prepared et) (ecre_origins et)
                                                    (ecre_gates et @ gs)
                         in Inr (ExecCircLowerState (ecl_pool est) (ecl_carry est) (ecl_tmp est) (ecl_total est)
                                                    (ecl_free est)
                                                    ((ecl_regs est)(target \<mapsto> et'))
                                                    (ecl_live est)
                                                    (ecl_released est)
                                                    (ecl_gates est @ gs))
                    else Inl ''vreg const inplace width mismatch''
                | None \<Rightarrow> Inl ''vreg const inplace references unknown register'')
          else Inl ''invalid vreg const inplace op''
      | VRRelease r \<Rightarrow>
          (case ecl_regs est r of
             Some er \<Rightarrow>
               if exec_cl_release_ok est ret_reg r er
               then let gs = rev_gate_list (ecre_gates er)
                    in Inr (ExecCircLowerState (ecl_pool est) (ecl_carry est) (ecl_tmp est) (ecl_total est)
                                               (ecl_free est @ ecre_qubits er)
                                               ((ecl_regs est)(r := None))
                                               (filter (\<lambda>x. x \<noteq> r) (ecl_live est))
                                               (r # ecl_released est)
                                               (ecl_gates est @ gs))
               else Inl ''vreg.release failed reversibility check''
           | None \<Rightarrow> Inl ''vreg.release references unknown register''))"

fun exec_lower_reg_ops ::
  "reg_id \<Rightarrow> exec_circ_lower_state \<Rightarrow> reg_op list \<Rightarrow> string + exec_circ_lower_state" where
  "exec_lower_reg_ops _ est [] = Inr est"
| "exec_lower_reg_ops ret_reg est (op # ops) =
     (case exec_lower_reg_op ret_reg est op of
        Inl err \<Rightarrow> Inl err
      | Inr est' \<Rightarrow> exec_lower_reg_ops ret_reg est' ops)"

definition exec_lower_reg_to_circ :: "reg_prog \<Rightarrow> string + circ_prog" where
  "exec_lower_reg_to_circ rp =
     (case rp of
        RegProg pool ops ret_reg \<Rightarrow>
          let tmp_w = max_op_width ops
          in (case exec_lower_reg_ops ret_reg (exec_init_circ_lower_state pool tmp_w) ops of
                Inl err \<Rightarrow> Inl err
              | Inr est \<Rightarrow>
                  (case ecl_regs est ret_reg of
                     None \<Rightarrow> Inl ''returned register is not live''
                   | Some er \<Rightarrow> Inr (CircProg (ecl_total est) (ecl_gates est) (ecre_qubits er)))))"

lemma rel_cl_state_init:
  "rel_cl_state (init_circ_lower_state pool tmp_w) (exec_init_circ_lower_state pool tmp_w)"
  by (auto simp: rel_cl_state_def init_circ_lower_state_def exec_init_circ_lower_state_def)

lemma rel_cl_qubits_ok:
  assumes "rel_cl_state st est"
  shows "cl_qubits_ok st qs w = exec_cl_qubits_ok est qs w"
  using assms
  by (auto simp: rel_cl_state_def cl_qubits_ok_def exec_cl_qubits_ok_def list_all_iff)

lemma rel_cl_fresh:
  assumes "rel_cl_state st est"
  shows "cl_fresh st r = exec_cl_fresh est r"
  using assms
  by (auto simp: rel_cl_state_def cl_fresh_def exec_cl_fresh_def domIff)

lemma rel_cl_writers_intact:
  assumes "cl_regs st = map_option abs_cre \<circ> ecl_regs est"
  shows "cl_writers_intact (cl_regs st) ws = exec_cl_writers_intact (ecl_regs est) ws"
proof
  assume h: "cl_writers_intact (cl_regs st) ws"
  show "exec_cl_writers_intact (ecl_regs est) ws"
    unfolding exec_cl_writers_intact_def list_all_iff
  proof (intro ballI)
    fix p assume hp: "p \<in> set ws"
    obtain inp ep where p_eq: "p = (inp, ep)" by (cases p) auto
    with h hp assms obtain ei where hei: "ecl_regs est inp = Some ei" and hep: "ecre_epoch ei = ep"
      by (auto simp: cl_writers_intact_def abs_cre_def)
    show "(case p of (inp, ep) \<Rightarrow> case ecl_regs est inp of Some ei \<Rightarrow> ecre_epoch ei = ep | None \<Rightarrow> False)"
      using p_eq hei hep by simp
  qed
next
  assume h: "exec_cl_writers_intact (ecl_regs est) ws"
  show "cl_writers_intact (cl_regs st) ws"
    unfolding cl_writers_intact_def
  proof (intro ballI)
    fix p assume hp: "p \<in> set ws"
    obtain inp ep where p_eq: "p = (inp, ep)" by (cases p) auto
    with h hp obtain ei where hei: "ecl_regs est inp = Some ei" and hep: "ecre_epoch ei = ep"
      by (auto simp: exec_cl_writers_intact_def list_all_iff split: option.splits)
    show "case p of (inp, ep) \<Rightarrow> \<exists>ei. cl_regs st inp = Some ei \<and> cre_epoch ei = ep"
      using p_eq assms hei hep by (auto simp: abs_cre_def)
  qed
qed

lemma rel_cl_no_live_dependents:
  assumes "rel_cl_state st est"
  shows "cl_no_live_dependents (cl_regs st) r = exec_cl_no_live_dependents est r"
proof -
  from assms have regs_eq: "cl_regs st = map_option abs_cre \<circ> ecl_regs est"
    and live_eq: "set (ecl_live est) = dom (ecl_regs est)"
    by (simp_all add: rel_cl_state_def)
  show ?thesis
  proof
    assume h: "cl_no_live_dependents (cl_regs st) r"
    show "exec_cl_no_live_dependents est r"
      unfolding exec_cl_no_live_dependents_def list_all_iff
    proof (intro ballI)
      fix d assume "d \<in> set (ecl_live est)"
      show "d = r \<or> (case ecl_regs est d of Some ed \<Rightarrow> \<not> List.member (ecre_origins ed) r | None \<Rightarrow> True)"
      proof (cases "ecl_regs est d")
        case None
        then show ?thesis by simp
      next
        case (Some ed)
        with h regs_eq show ?thesis
          by (auto simp: cl_no_live_dependents_def abs_cre_def)
      qed
    qed
  next
    assume h: "exec_cl_no_live_dependents est r"
    show "cl_no_live_dependents (cl_regs st) r"
      unfolding cl_no_live_dependents_def
    proof (intro allI impI)
      fix d ed assume ne: "d \<noteq> r" and hd: "cl_regs st d = Some ed"
      from hd regs_eq obtain eed where heed: "ecl_regs est d = Some eed"
        and ed_eq: "ed = abs_cre eed" by auto
      from heed live_eq have d_live: "d \<in> set (ecl_live est)" by auto
      from h d_live ne heed have "\<not> List.member (ecre_origins eed) r"
        by (auto simp: exec_cl_no_live_dependents_def list_all_iff)
      with ed_eq show "r \<notin> cre_origins ed" by (simp add: abs_cre_def)
    qed
  qed
qed

lemma rel_cl_release_ok:
  assumes rel: "rel_cl_state st est"
  shows "cl_release_ok st ret_reg r (abs_cre er) = exec_cl_release_ok est ret_reg r er"
  using rel rel_cl_writers_intact[of st est "ecre_writers er"]
        rel_cl_no_live_dependents[OF rel, of r]
  by (simp add: cl_release_ok_def exec_cl_release_ok_def rel_cl_state_def abs_cre_def)

lemma map_option_fun_upd:
  "map_option f \<circ> (m(k \<mapsto> v)) = (map_option f \<circ> m)(k \<mapsto> f v)"
  by (rule ext) simp

lemma map_option_fun_upd_None:
  "map_option f \<circ> (m(k := None)) = (map_option f \<circ> m)(k := None)"
  by (rule ext) simp

lemma exec_lower_reg_op_rel:
  assumes rel: "rel_cl_state st est"
  shows "rel_sum (=) rel_cl_state (lower_reg_op ret_reg st op) (exec_lower_reg_op ret_reg est op)"
proof (cases op)
  case (VRPrepConst r qs v w)
  have hf: "cl_fresh st r = exec_cl_fresh est r" using rel_cl_fresh[OF rel] .
  have hq: "cl_qubits_ok st qs w = exec_cl_qubits_ok est qs w" using rel_cl_qubits_ok[OF rel] .
  show ?thesis
    using rel hf hq
    by (auto simp: VRPrepConst lower_reg_op_def exec_lower_reg_op_def rel_cl_state_def
                   abs_cre_def Let_def map_option_fun_upd)
next
  case (VRPrepDist r qs lo hi w)
  have hf: "cl_fresh st r = exec_cl_fresh est r" using rel_cl_fresh[OF rel] .
  have hq: "cl_qubits_ok st qs w = exec_cl_qubits_ok est qs w" using rel_cl_qubits_ok[OF rel] .
  show ?thesis
    using rel hf hq
    by (auto simp: VRPrepDist lower_reg_op_def exec_lower_reg_op_def rel_cl_state_def
                   abs_cre_def Let_def map_option_fun_upd
             split: option.splits)
next
  case (VRBinOp bop dst qs lhs rhs w)
  have hf: "cl_fresh st dst = exec_cl_fresh est dst" using rel_cl_fresh[OF rel] .
  have hq: "cl_qubits_ok st qs w = exec_cl_qubits_ok est qs w" using rel_cl_qubits_ok[OF rel] .
  show ?thesis
    using rel hf hq
    by (auto simp: VRBinOp lower_reg_op_def exec_lower_reg_op_def rel_cl_state_def
                   abs_cre_def Let_def map_option_fun_upd
             split: option.splits)
next
  case (VRInplace iop target amount w)
  show ?thesis
    using rel
    by (auto simp: VRInplace lower_reg_op_def exec_lower_reg_op_def rel_cl_state_def
                   abs_cre_def Let_def map_option_fun_upd domIff
             split: option.splits)
next
  case (VRConstInplace iop target c w)
  show ?thesis
    using rel
    by (auto simp: VRConstInplace lower_reg_op_def exec_lower_reg_op_def rel_cl_state_def
                   abs_cre_def Let_def map_option_fun_upd domIff
             split: option.splits)
next
  case (VRRelease r)
  show ?thesis
    using rel rel_cl_release_ok[OF rel]
    by (auto simp: VRRelease lower_reg_op_def exec_lower_reg_op_def rel_cl_state_def
                   abs_cre_def Let_def map_option_fun_upd_None domIff
             split: option.splits)
qed

lemma exec_lower_reg_ops_rel:
  "rel_cl_state st est \<Longrightarrow>
   rel_sum (=) rel_cl_state (lower_reg_ops ret_reg st ops) (exec_lower_reg_ops ret_reg est ops)"
proof (induction ops arbitrary: st est)
  case Nil
  then show ?case by simp
next
  case (Cons op ops)
  from exec_lower_reg_op_rel[OF Cons.prems, of ret_reg op]
  show ?case
    by (cases "lower_reg_op ret_reg st op"; cases "exec_lower_reg_op ret_reg est op")
       (auto intro: Cons.IH)
qed

lemma lower_reg_to_circ_code[code]:
  "lower_reg_to_circ rp = exec_lower_reg_to_circ rp"
proof (cases rp)
  case (RegProg pool ops ret_reg)
  have hops:
    "rel_sum (=) rel_cl_state
       (lower_reg_ops ret_reg (init_circ_lower_state pool (max_op_width ops)) ops)
       (exec_lower_reg_ops ret_reg (exec_init_circ_lower_state pool (max_op_width ops)) ops)"
    by (rule exec_lower_reg_ops_rel[OF rel_cl_state_init])
  show ?thesis
    using hops
    by (cases "lower_reg_ops ret_reg (init_circ_lower_state pool (max_op_width ops)) ops";
        cases "exec_lower_reg_ops ret_reg (exec_init_circ_lower_state pool (max_op_width ops)) ops")
       (auto simp: RegProg lower_reg_to_circ_def exec_lower_reg_to_circ_def Let_def
                   rel_cl_state_def abs_cre_def
             split: option.splits)
qed

section \<open>SML Code Generation for Raw-Text Spec Compiler & Validator CLI\<close>

export_code
  compile_pre_text certify_raw_text roundtrip_mlir_text roundtrip_src_text
  certify_reg_raw_text roundtrip_reg_text resolve_instances_verified_text
  emit_circuit_text roundtrip_circuit_text certify_circuit_raw_text
  CliOk CliParseErr CliElabErr CertOk CertReject CertParseErr
  in SML module_name SpecValidator file_prefix "spec_validator"

end
