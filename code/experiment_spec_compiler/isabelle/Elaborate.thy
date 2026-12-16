theory Elaborate
  imports DistIR SourceSyntax MLIRSyntax Validator
begin

section \<open>Untrusted Executable AST-to-MLIR_pre Elaborator\<close>

text \<open>
  Computational port of the surface-AST elaborator (\<open>_Builder\<close>) to pure
  Isabelle/HOL. Every run is certified independently by \<open>Validator.check_prog_eq_result\<close>;
  universal compiler correctness belongs to Stretch Goal \<open>S4\<close> and is intentionally absent.
\<close>

definition bind_res :: "'e + 'a \<Rightarrow> ('a \<Rightarrow> 'e + 'b) \<Rightarrow> 'e + 'b" where
  "bind_res r f = (case r of Inl err \<Rightarrow> Inl err | Inr x \<Rightarrow> f x)"

record elab_state =
  elab_next_id :: nat
  elab_ops_rev :: "ir_op list"
  elab_slots :: "vname \<Rightarrow> (ssa \<times> ty) option"

definition elab_init :: elab_state where
  "elab_init = \<lparr> elab_next_id = 0, elab_ops_rev = [], elab_slots = Map.empty \<rparr>"

definition elab_fresh :: "elab_state \<Rightarrow> ssa \<times> elab_state" where
  "elab_fresh st =
     (let i = elab_next_id st in
      (print_nat i, st\<lparr> elab_next_id := Suc i \<rparr>))"

definition elab_emit :: "ir_op \<Rightarrow> elab_state \<Rightarrow> elab_state" where
  "elab_emit op st = st\<lparr> elab_ops_rev := op # elab_ops_rev st \<rparr>"

definition elab_slot_for :: "vname \<Rightarrow> ty \<Rightarrow> elab_state \<Rightarrow> ssa \<times> elab_state" where
  "elab_slot_for name slot_ty st =
     (let existing = (case elab_slots st name of
                        Some (slot, cur_ty) \<Rightarrow> if cur_ty = slot_ty then Some slot else None
                      | None \<Rightarrow> None)
      in case existing of
           Some slot \<Rightarrow> (slot, st)
         | None \<Rightarrow>
             let (slot', st1) = elab_fresh st;
                 st2 = elab_emit (IRAlloca slot' slot_ty) st1
             in (slot', st2\<lparr> elab_slots := (elab_slots st2)(name \<mapsto> (slot', slot_ty)) \<rparr>))"

definition elab_emit_op ::
  "binop \<Rightarrow> ssa \<Rightarrow> ty \<Rightarrow> ssa \<Rightarrow> ty \<Rightarrow> elab_state \<Rightarrow> string + (ssa \<times> ty \<times> elab_state)" where
  "elab_emit_op bop lhs lhs_ty rhs rhs_ty st =
     (case T_op bop lhs_ty rhs_ty of
        None \<Rightarrow>
          Inl (''type mismatch for operator on '' @ MLIRSyntax.print_ty lhs_ty @ '' and '' @
               MLIRSyntax.print_ty rhs_ty)
      | Some res_ty \<Rightarrow>
          let (res, st1) = elab_fresh st;
              op = (case (bop, lhs_ty, rhs_ty) of
                      (Mul, TVec _, TVec _) \<Rightarrow> IRDot res lhs rhs res_ty
                    | _ \<Rightarrow> IROp res bop lhs rhs res_ty)
          in Inr (res, res_ty, elab_emit op st1))"

fun elab_emit_expr :: "ast_expr \<Rightarrow> elab_state \<Rightarrow> string + (ssa \<times> ty \<times> elab_state)"
and elab_emit_vec_elems ::
  "ast_expr list \<Rightarrow> elab_state \<Rightarrow> string + (ssa list \<times> scalar_ty list \<times> elab_state)" where
  "elab_emit_expr (AEReal r) st =
     (let (ssa, st1) = elab_fresh st in
      Inr (ssa, TScalar TReal, elab_emit (IRConst ssa r) st1))"
| "elab_emit_expr (AEVar name) st =
     (case elab_slots st name of
        None \<Rightarrow> Inl (''unbound variable '' @ name)
      | Some (slot, var_ty) \<Rightarrow>
          let (ssa, st1) = elab_fresh st in
          Inr (ssa, var_ty, elab_emit (IRLoad ssa slot var_ty) st1))"
| "elab_emit_expr (AEDist law) st =
     (let (ssa, st1) = elab_fresh st in
      Inr (ssa, TScalar TDist, elab_emit (IRDist ssa law) st1))"
| "elab_emit_expr (AEDistIndep e) st =
     bind_res (elab_emit_expr e st) (\<lambda>(val, val_ty, st1).
       if val_ty \<noteq> TScalar TDist then
         Inl (''<...> re-preparation requires !vdist.dist<!vdist.real>, got '' @
              MLIRSyntax.print_ty val_ty)
       else
         let (ssa, st2) = elab_fresh st1 in
         Inr (ssa, TScalar TDist, elab_emit (IRInstance ssa val) st2))"
| "elab_emit_expr (AEOp bop e1 e2) st =
     bind_res (elab_emit_expr e1 st) (\<lambda>(lhs, lhs_ty, st1).
       bind_res (elab_emit_expr e2 st1) (\<lambda>(rhs, rhs_ty, st2).
         elab_emit_op bop lhs lhs_ty rhs rhs_ty st2))"
| "elab_emit_expr (AEVec es) st =
     (if es = [] then Inl ''vector must be non-empty''
      else
        bind_res (elab_emit_vec_elems es st) (\<lambda>(vals, elem_tys, st1).
          let vec_ty = TVec elem_tys;
              (ssa, st2) = elab_fresh st1
          in Inr (ssa, vec_ty, elab_emit (IRVec ssa vals vec_ty) st2)))"
| "elab_emit_vec_elems [] st = Inr ([], [], st)"
| "elab_emit_vec_elems (e # es) st =
     bind_res (elab_emit_expr e st) (\<lambda>(v, elem_ty, st1).
       case elem_ty of
         TScalar \<alpha> \<Rightarrow>
           bind_res (elab_emit_vec_elems es st1) (\<lambda>(vs, \<alpha>s, st2).
             Inr (v # vs, \<alpha> # \<alpha>s, st2))
       | TVec _ \<Rightarrow> Inl (''nested vectors are not permitted: '' @ MLIRSyntax.print_ty elem_ty))"

definition elab_emit_stmt :: "ast_stmt \<Rightarrow> elab_state \<Rightarrow> string + elab_state" where
  "elab_emit_stmt stmt st =
     (case stmt of
        ASAssign name e \<Rightarrow>
          bind_res (elab_emit_expr e st) (\<lambda>(val, val_ty, st1).
            let (slot, st2) = elab_slot_for name val_ty st1 in
            Inr (elab_emit (IRStore val slot) st2))
      | ASUpdate name bop e \<Rightarrow>
          (case elab_slots st name of
             None \<Rightarrow> Inl (''unbound variable '' @ name @ '' in update'')
           | Some (slot, target_ty) \<Rightarrow>
               bind_res (elab_emit_expr e st) (\<lambda>(rhs_val, rhs_ty, st1).
                 if (bop = Mul \<or> bop = Div) \<and> \<not> is_scalar_ty rhs_ty then
                   Inl (''update *= / /= requires scalar rhs, got '' @
                        MLIRSyntax.print_ty rhs_ty)
                 else
                   let (lhs_val, st2) = elab_fresh st1;
                       st3 = elab_emit (IRLoad lhs_val slot target_ty) st2
                   in bind_res (elab_emit_op bop lhs_val target_ty rhs_val rhs_ty st3)
                        (\<lambda>(res_val, res_ty, st4).
                          let (target_slot, st5) = elab_slot_for name res_ty st4 in
                          Inr (elab_emit (IRStore res_val target_slot) st5))))
      | ASExpr e \<Rightarrow>
          bind_res (elab_emit_expr e st) (\<lambda>(_, _, st1). Inr st1))"

fun elab_emit_stmts :: "ast_stmt list \<Rightarrow> elab_state \<Rightarrow> string + elab_state" where
  "elab_emit_stmts [] st = Inr st"
| "elab_emit_stmts (s # ss) st =
     bind_res (elab_emit_stmt s st) (elab_emit_stmts ss)"

definition elaborate_ast :: "ast_prog \<Rightarrow> string + ir_prog" where
  "elaborate_ast prog =
     (case prog of
        AProg stmts ret_e \<Rightarrow>
          bind_res (elab_emit_stmts stmts elab_init) (\<lambda>st1.
            bind_res (elab_emit_expr ret_e st1) (\<lambda>(ret_val, ret_ty, st2).
              if \<not> is_scalar_ty ret_ty then
                Inl (''return expression must have scalar type, got '' @
                     MLIRSyntax.print_ty ret_ty)
              else Inr (IRProg (rev (elab_ops_rev st2)) ret_val ret_ty))))"

end
