theory Syntax
  imports "HOL-Probability.Probability"
begin

section \<open>Surface Syntax\<close>

datatype binop = Add | Sub | Mul | Div

type_synonym vname = string

datatype expr =
  EReal real
| EVar vname
| EDist "real measure"
| EOp binop expr expr
| EVec "expr list"

datatype stmt =
  SAssign vname expr
| SUpdate vname binop expr
| SExpr expr

datatype prog =
  PReturn expr
| PSeq stmt prog

fun expr_names :: "expr \<Rightarrow> vname set" where
  "expr_names (EReal _) = {}"
| "expr_names (EVar x) = {x}"
| "expr_names (EDist _) = {}"
| "expr_names (EOp _ e1 e2) = expr_names e1 \<union> expr_names e2"
| "expr_names (EVec es) = (\<Union>e \<in> set es. expr_names e)"

fun is_var_or_dist :: "expr \<Rightarrow> bool" where
  "is_var_or_dist (EVar _) = True"
| "is_var_or_dist (EDist _) = True"
| "is_var_or_dist _ = False"

fun is_vec_expr :: "expr \<Rightarrow> bool" where
  "is_vec_expr (EVec _) = True"
| "is_vec_expr _ = False"

end
