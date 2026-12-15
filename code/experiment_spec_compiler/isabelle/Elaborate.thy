theory Elaborate
  imports DistIR SourceSyntax MLIRSyntax Validator
begin

section \<open>Untrusted Executable AST-to-MLIR_pre Elaborator\<close>

text \<open>
  Computational port of the surface-AST elaborator (\<open>_Builder\<close>) to pure
  Isabelle/HOL. Every run is certified independently by \<open>Validator.check_prog_eq_result\<close>;
  universal compiler correctness belongs to Stretch Goal \<open>S4\<close> and is intentionally absent.
\<close>

record elab_state =
  elab_next_id :: nat
  elab_ops_rev :: "ir_op list"
  elab_slots :: "vname \<Rightarrow> (ssa \<times> ty) option"

definition elab_init :: elab_state where
  "elab_init = \<lparr> elab_next_id = 0, elab_ops_rev = [], elab_slots = Map.empty \<rparr>"

definition elab_fresh :: "elab_state \<Rightarrow> ssa \<times> elab_state" where
  "elab_fresh st =
     (let i = elab_next_id st in
      (MLIRSyntax.print_nat i, st\<lparr> elab_next_id := Suc i \<rparr>))"

definition elab_emit :: "ir_op \<Rightarrow> elab_state \<Rightarrow> elab_state" where
  "elab_emit op st = st\<lparr> elab_ops_rev := op # elab_ops_rev st \<rparr>"

definition elab_slot_for :: "vname \<Rightarrow> ty \<Rightarrow> elab_state \<Rightarrow> ssa \<times> elab_state" where
  "elab_slot_for name \<tau> st =
     (case elab_slots st name of
        Some (slot, \<tau>') \<Rightarrow>
          if \<tau>' = \<tau> then (slot, st)
          else let (slot', st1) = elab_fresh st;
                   st2 = elab_emit (IRAlloca slot' \<tau>) st1
               in (slot', st2\<lparr> elab_slots := (elab_slots st2)(name \<mapsto> (slot', \<tau>)) \<rparr>)
      | None \<Rightarrow>
          let (slot', st1) = elab_fresh st;
              st2 = elab_emit (IRAlloca slot' \<tau>) st1
          in (slot', st2\<lparr> elab_slots := (elab_slots st2)(name \<mapsto> (slot', \<tau>)) \<rparr>))"

definition elab_emit_op ::
  "binop \<Rightarrow> ssa \<Rightarrow> ty \<Rightarrow> ssa \<Rightarrow> ty \<Rightarrow> elab_state \<Rightarrow> string + (ssa \<times> ty \<times> elab_state)" where
  "elab_emit_op bop lhs lty rhs rty st =
     (case T_op bop lty rty of
        None \<Rightarrow>
          Inl (''type mismatch for operator on '' @ MLIRSyntax.print_ty lty @ '' and '' @
               MLIRSyntax.print_ty rty)
      | Some res_\<tau> \<Rightarrow>
          let (res, st1) = elab_fresh st;
              op = (case (bop, lty, rty) of
                      (Mul, TVec _, TVec _) \<Rightarrow> IRDot res lhs rhs res_\<tau>
                    | _ \<Rightarrow> IROp res bop lhs rhs res_\<tau>)
          in Inr (res, res_\<tau>, elab_emit op st1))"

fun elab_emit_expr :: "ast_expr \<Rightarrow> elab_state \<Rightarrow> string + (ssa \<times> ty \<times> elab_state)"
and elab_emit_vec_elems ::
  "ast_expr list \<Rightarrow> elab_state \<Rightarrow> string + (ssa list \<times> scalar_ty list \<times> elab_state)" where
  "elab_emit_expr (AEReal r) st =
     (let (ssa, st1) = elab_fresh st in
      Inr (ssa, TScalar TReal, elab_emit (IRConst ssa r) st1))"
| "elab_emit_expr (AEVar name) st =
     (case elab_slots st name of
        None \<Rightarrow> Inl (''unbound variable '' @ name)
      | Some (slot, \<tau>) \<Rightarrow>
          let (ssa, st1) = elab_fresh st in
          Inr (ssa, \<tau>, elab_emit (IRLoad ssa slot \<tau>) st1))"
| "elab_emit_expr (AEDist law) st =
     (let (ssa, st1) = elab_fresh st in
      Inr (ssa, TScalar TDist, elab_emit (IRDist ssa law) st1))"
| "elab_emit_expr (ADistIndep e) st =
     (case elab_emit_expr e st of
        Inl err \<Rightarrow> Inl err
      | Inr (val, \<tau>, st1) \<Rightarrow>
          if \<tau> \<noteq> TScalar TDist then
            Inl (''dist(...) re-preparation requires !vdist.dist<!vdist.real>, got '' @
                 MLIRSyntax.print_ty \<tau>)
          else
            let (ssa, st2) = elab_fresh st1 in
            Inr (ssa, TScalar TDist, elab_emit (IRInstance ssa val) st2))"
| "elab_emit_expr (AEOp bop e1 e2) st =
     (case elab_emit_expr e1 st of
        Inl err \<Rightarrow> Inl err
      | Inr (lhs, lty, st1) \<Rightarrow>
          (case elab_emit_expr e2 st1 of
             Inl err \<Rightarrow> Inl err
           | Inr (rhs, rty, st2) \<Rightarrow> elab_emit_op bop lhs lty rhs rty st2))"
| "elab_emit_expr (AEVec es) st =
     (if es = [] then Inl ''vector must be non-empty''
      else
        case elab_emit_vec_elems es st of
          Inl err \<Rightarrow> Inl err
        | Inr (vals, tys, st1) \<Rightarrow>
            let vec_ty = TVec tys;
                (ssa, st2) = elab_fresh st1
            in Inr (ssa, vec_ty, elab_emit (IRVec ssa vals vec_ty) st2))"
| "elab_emit_vec_elems [] st = Inr ([], [], st)"
| "elab_emit_vec_elems (e # es) st =
     (case elab_emit_expr e st of
        Inl err \<Rightarrow> Inl err
      | Inr (v, \<tau>, st1) \<Rightarrow>
          (case \<tau> of
             TScalar \<alpha> \<Rightarrow>
               (case elab_emit_vec_elems es st1 of
                  Inl err \<Rightarrow> Inl err
                | Inr (vs, \<alpha>s, st2) \<Rightarrow> Inr (v # vs, \<alpha> # \<alpha>s, st2))
           | TVec _ \<Rightarrow> Inl (''nested vectors are not permitted: '' @ MLIRSyntax.print_ty \<tau>)))"

definition elab_emit_stmt :: "ast_stmt \<Rightarrow> elab_state \<Rightarrow> string + elab_state" where
  "elab_emit_stmt stmt st =
     (case stmt of
        ASAssign name e \<Rightarrow>
          (case elab_emit_expr e st of
             Inl err \<Rightarrow> Inl err
           | Inr (val, \<tau>, st1) \<Rightarrow>
               let (slot, st2) = elab_slot_for name \<tau> st1 in
               Inr (elab_emit (IRStore val slot) st2))
      | ASUpdate name bop e \<Rightarrow>
          (case elab_slots st name of
             None \<Rightarrow> Inl (''unbound variable '' @ name @ '' in update'')
           | Some (slot, target_\<tau>) \<Rightarrow>
               (case elab_emit_expr e st of
                  Inl err \<Rightarrow> Inl err
                | Inr (rhs_val, rhs_\<tau>, st1) \<Rightarrow>
                    if (bop = Mul \<or> bop = Div) \<and> \<not> is_scalar_ty rhs_\<tau> then
                      Inl (''update *= / /= requires scalar rhs, got '' @
                           MLIRSyntax.print_ty rhs_\<tau>)
                    else
                      let (lhs_val, st2) = elab_fresh st1;
                          st3 = elab_emit (IRLoad lhs_val slot target_\<tau>) st2
                      in (case elab_emit_op bop lhs_val target_\<tau> rhs_val rhs_\<tau> st3 of
                            Inl err \<Rightarrow> Inl err
                          | Inr (res_val, res_\<tau>, st4) \<Rightarrow>
                              let (target_slot, st5) = elab_slot_for name res_\<tau> st4 in
                              Inr (elab_emit (IRStore res_val target_slot) st5))))
      | ASExpr e \<Rightarrow>
          (case elab_emit_expr e st of
             Inl err \<Rightarrow> Inl err
           | Inr (_, _, st1) \<Rightarrow> Inr st1))"

fun elab_emit_stmts :: "ast_stmt list \<Rightarrow> elab_state \<Rightarrow> string + elab_state" where
  "elab_emit_stmts [] st = Inr st"
| "elab_emit_stmts (s # ss) st =
     (case elab_emit_stmt s st of
        Inl err \<Rightarrow> Inl err
      | Inr st' \<Rightarrow> elab_emit_stmts ss st')"

definition elaborate_ast :: "ast_prog \<Rightarrow> string + ir_prog" where
  "elaborate_ast prog =
     (case prog of
        AProg stmts ret_e \<Rightarrow>
          (case elab_emit_stmts stmts elab_init of
             Inl err \<Rightarrow> Inl err
           | Inr st1 \<Rightarrow>
               (case elab_emit_expr ret_e st1 of
                  Inl err \<Rightarrow> Inl err
                | Inr (ret_val, ret_\<tau>, st2) \<Rightarrow>
                    if \<not> is_scalar_ty ret_\<tau> then
                      Inl (''return expression must have scalar type, got '' @
                           MLIRSyntax.print_ty ret_\<tau>)
                    else Inr (IRProg (rev (elab_ops_rev st2)) ret_val ret_\<tau>))))"

section \<open>Raw-Text CLI Entry Functions\<close>

datatype cli_result =
  CliOk String.literal
| CliErr String.literal

datatype cert_result =
  CertOk
| CertReject String.literal
| CertParseErr String.literal

definition compile_pre_text :: "String.literal \<Rightarrow> cli_result" where
  "compile_pre_text src_lit =
     (case SourceSyntax.parse_src (String.explode src_lit) of
        None \<Rightarrow> CliErr (String.implode ''PARSE_ERROR: failed to parse source program'')
      | Some ast \<Rightarrow>
          (case elaborate_ast ast of
             Inl err \<Rightarrow> CliErr (String.implode (''ELABORATE_ERROR: '' @ err))
           | Inr ir \<Rightarrow> CliOk (String.implode (MLIRSyntax.print_mlir ir))))"

definition certify_raw_text ::
  "String.literal \<Rightarrow> String.literal \<Rightarrow> String.literal \<Rightarrow> cert_result" where
  "certify_raw_text src_lit pre_lit post_lit =
     (case SourceSyntax.parse_src (String.explode src_lit) of
        None \<Rightarrow> CertParseErr (String.implode ''failed to parse source program'')
      | Some ast \<Rightarrow>
          (case MLIRSyntax.parse_mlir (String.explode pre_lit) of
             None \<Rightarrow> CertParseErr (String.implode ''failed to parse pre-MLIR'')
           | Some ir_pre \<Rightarrow>
               (case MLIRSyntax.parse_mlir (String.explode post_lit) of
                  None \<Rightarrow> CertParseErr (String.implode ''failed to parse post-MLIR'')
                | Some ir_post \<Rightarrow>
                    (case Validator.check_prog_eq_result ast ir_pre ir_post of
                       None \<Rightarrow> CertOk
                     | Some reason \<Rightarrow> CertReject (String.implode reason)))))"

definition roundtrip_mlir_text :: "String.literal \<Rightarrow> cli_result" where
  "roundtrip_mlir_text mlir_lit =
     (case MLIRSyntax.parse_mlir (String.explode mlir_lit) of
        None \<Rightarrow> CliErr (String.implode ''failed to parse MLIR'')
      | Some ir \<Rightarrow> CliOk (String.implode (MLIRSyntax.print_mlir ir)))"

definition roundtrip_src_text :: "String.literal \<Rightarrow> cli_result" where
  "roundtrip_src_text src_lit =
     (case SourceSyntax.parse_src (String.explode src_lit) of
        None \<Rightarrow> CliErr (String.implode ''failed to parse source program'')
      | Some ast \<Rightarrow> CliOk (String.implode (SourceSyntax.print_src ast)))"

end
