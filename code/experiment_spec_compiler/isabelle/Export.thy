theory Export
  imports Validator "HOL-Library.Code_Target_Numeral"
begin

section \<open>SML Code Generation and CLI Wrappers\<close>

definition mk_rat :: "integer \<Rightarrow> integer \<Rightarrow> rat" where
  "mk_rat n d = Rat.Fract (int_of_integer n) (int_of_integer d)"

definition mk_nat :: "integer \<Rightarrow> nat" where
  "mk_nat n = nat_of_integer n"

definition mk_ae_real :: "rat \<Rightarrow> ast_expr" where
  "mk_ae_real r = AEReal r"

definition mk_ae_var :: "String.literal \<Rightarrow> ast_expr" where
  "mk_ae_var x = AEVar (String.explode x)"

definition mk_ae_dist :: "String.literal \<Rightarrow> ast_expr" where
  "mk_ae_dist k = AEDist (String.explode k)"

definition mk_ae_dist_indep :: "ast_expr \<Rightarrow> ast_expr" where
  "mk_ae_dist_indep e = ADistIndep e"

definition mk_ae_op :: "binop \<Rightarrow> ast_expr \<Rightarrow> ast_expr \<Rightarrow> ast_expr" where
  "mk_ae_op bop e1 e2 = AEOp bop e1 e2"

definition mk_ae_vec :: "ast_expr list \<Rightarrow> ast_expr" where
  "mk_ae_vec es = AEVec es"

definition mk_as_assign :: "String.literal \<Rightarrow> ast_expr \<Rightarrow> ast_stmt" where
  "mk_as_assign x e = ASAssign (String.explode x) e"

definition mk_as_update :: "String.literal \<Rightarrow> binop \<Rightarrow> ast_expr \<Rightarrow> ast_stmt" where
  "mk_as_update x bop e = ASUpdate (String.explode x) bop e"

definition mk_as_expr :: "ast_expr \<Rightarrow> ast_stmt" where
  "mk_as_expr e = ASExpr e"

definition mk_aprog :: "ast_stmt list \<Rightarrow> ast_expr \<Rightarrow> ast_prog" where
  "mk_aprog ss e = AProg ss e"

definition mk_ir_alloca :: "String.literal \<Rightarrow> ty \<Rightarrow> ir_op" where
  "mk_ir_alloca dst \<tau> = IRAlloca (String.explode dst) \<tau>"

definition mk_ir_store :: "String.literal \<Rightarrow> String.literal \<Rightarrow> ir_op" where
  "mk_ir_store src slot = IRStore (String.explode src) (String.explode slot)"

definition mk_ir_load :: "String.literal \<Rightarrow> String.literal \<Rightarrow> ty \<Rightarrow> ir_op" where
  "mk_ir_load dst slot \<tau> = IRLoad (String.explode dst) (String.explode slot) \<tau>"

definition mk_ir_const :: "String.literal \<Rightarrow> rat \<Rightarrow> ir_op" where
  "mk_ir_const dst r = IRConst (String.explode dst) r"

definition mk_ir_dist :: "String.literal \<Rightarrow> String.literal \<Rightarrow> ir_op" where
  "mk_ir_dist dst k = IRDist (String.explode dst) (String.explode k)"

definition mk_ir_op :: "String.literal \<Rightarrow> binop \<Rightarrow> String.literal \<Rightarrow> String.literal \<Rightarrow> ty \<Rightarrow> ir_op" where
  "mk_ir_op dst bop lhs rhs \<tau> = IROp (String.explode dst) bop (String.explode lhs) (String.explode rhs) \<tau>"

definition mk_ir_dot :: "String.literal \<Rightarrow> String.literal \<Rightarrow> String.literal \<Rightarrow> ty \<Rightarrow> ir_op" where
  "mk_ir_dot dst lhs rhs \<tau> = IRDot (String.explode dst) (String.explode lhs) (String.explode rhs) \<tau>"

definition mk_ir_vec :: "String.literal \<Rightarrow> String.literal list \<Rightarrow> ty \<Rightarrow> ir_op" where
  "mk_ir_vec dst elems \<tau> = IRVec (String.explode dst) (map String.explode elems) \<tau>"

definition mk_ir_extract :: "String.literal \<Rightarrow> String.literal \<Rightarrow> integer \<Rightarrow> ty \<Rightarrow> ir_op" where
  "mk_ir_extract dst v idx \<tau> = IRExtract (String.explode dst) (String.explode v) (nat_of_integer idx) \<tau>"

definition mk_ir_instance :: "String.literal \<Rightarrow> String.literal \<Rightarrow> ir_op" where
  "mk_ir_instance dst src = IRInstance (String.explode dst) (String.explode src)"

definition mk_ir_prog :: "ir_op list \<Rightarrow> String.literal \<Rightarrow> ty \<Rightarrow> ir_prog" where
  "mk_ir_prog ops ret_ssa \<tau> = IRProg ops (String.explode ret_ssa) \<tau>"

definition check_prog_eq_lit :: "ast_prog \<Rightarrow> ir_prog \<Rightarrow> ir_prog \<Rightarrow> String.literal option" where
  "check_prog_eq_lit ast ir_pre ir_post = map_option String.implode (check_prog_eq_result ast ir_pre ir_post)"

export_code
  check_prog_eq check_prog_eq_result check_prog_eq_lit
  mk_rat mk_nat
  mk_ae_real mk_ae_var mk_ae_dist mk_ae_dist_indep mk_ae_op mk_ae_vec
  mk_as_assign mk_as_update mk_as_expr mk_aprog
  mk_ir_alloca mk_ir_store mk_ir_load mk_ir_const mk_ir_dist
  mk_ir_op mk_ir_dot mk_ir_vec mk_ir_extract mk_ir_instance mk_ir_prog
  Add Sub Mul Div TReal TDist TScalar TVec
  AEReal AEVar AEDist ADistIndep AEOp AEVec
  ASAssign ASUpdate ASExpr AProg
  IRAlloca IRStore IRLoad IRConst IRDist IROp IRDot IRVec IRExtract IRInstance IRProg
  in SML module_name SpecValidator file_prefix "spec_validator"

end
