theory BigStep
  imports SemanticDomains
begin

section \<open>Strict Arithmetic and Operations on Values\<close>

fun strict_op :: "binop \<Rightarrow> real_err \<Rightarrow> real_err \<Rightarrow> real_err" where
  "strict_op Add (Some x) (Some y) = Some (x + y)"
| "strict_op Sub (Some x) (Some y) = Some (x - y)"
| "strict_op Mul (Some x) (Some y) = Some (x * y)"
| "strict_op Div (Some x) (Some y) = (if y = 0 then None else Some (x / y))"
| "strict_op _ _ _ = None"

definition strict_sum :: "real_err list \<Rightarrow> real_err" where
  "strict_sum xs = foldl (strict_op Add) (Some 0) xs"

fun op_scalar :: "scalar_val \<Rightarrow> binop \<Rightarrow> scalar_val \<Rightarrow> scalar_val" where
  "op_scalar (SReal x) bop (SReal y) = SReal (strict_op bop x y)"
| "op_scalar a bop b = SRV (\<lambda>\<omega>. strict_op bop (at_val a \<omega>) (at_val b \<omega>))"

fun is_sreal :: "scalar_val \<Rightarrow> bool" where
  "is_sreal (SReal _) = True"
| "is_sreal (SRV _) = False"

fun op_val :: "val \<Rightarrow> binop \<Rightarrow> val \<Rightarrow> val option" where
  "op_val (VScalar a) bop (VScalar b) = Some (VScalar (op_scalar a bop b))"
| "op_val (VVec vs) Add (VVec ws) =
    (if vs \<noteq> [] \<and> length vs = length ws
     then Some (VVec (map2 (\<lambda>v w. op_scalar v Add w) vs ws))
     else None)"
| "op_val (VVec vs) Sub (VVec ws) =
    (if vs \<noteq> [] \<and> length vs = length ws
     then Some (VVec (map2 (\<lambda>v w. op_scalar v Sub w) vs ws))
     else None)"
| "op_val (VVec vs) Mul (VScalar c) =
    (if vs \<noteq> []
     then Some (VVec (map (\<lambda>v. op_scalar v Mul c) vs))
     else None)"
| "op_val (VScalar c) Mul (VVec vs) =
    (if vs \<noteq> []
     then Some (VVec (map (\<lambda>v. op_scalar v Mul c) vs))
     else None)"
| "op_val (VVec vs) Div (VScalar c) =
    (if vs \<noteq> []
     then Some (VVec (map (\<lambda>v. op_scalar v Div c) vs))
     else None)"
| "op_val (VVec vs) Mul (VVec ws) =
    (if vs \<noteq> [] \<and> length vs = length ws
     then if (\<forall>v \<in> set vs. is_sreal v) \<and> (\<forall>w \<in> set ws. is_sreal w)
          then Some (VScalar (SReal (strict_sum
            (map2 (\<lambda>v w. strict_op Mul (at_val v (\<lambda>_. None)) (at_val w (\<lambda>_. None))) vs ws))))
          else Some (VScalar (SRV (\<lambda>\<omega>. strict_sum
            (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs ws))))
     else None)"
| "op_val _ _ _ = None"

section \<open>Re-preparation and Vector Operation Component Helpers (Option A)\<close>

fun reprep_scalar :: "law_table \<Rightarrow> scalar_val \<Rightarrow> scalar_val \<times> law_table" where
  "reprep_scalar \<Sigma> (SReal r) = (SReal r, \<Sigma>)"
| "reprep_scalar \<Sigma> (SRV X) =
    (let s = fresh_inst \<Sigma> in (SRV (proj_inst s), \<Sigma>(s \<mapsto> out_law \<Sigma> (SRV X))))"

definition commit_assign_scalar ::
  "expr \<Rightarrow> law_table \<Rightarrow> scalar_val \<Rightarrow> scalar_val \<times> law_table" where
  "commit_assign_scalar e \<Sigma> a =
    (if is_var_or_dist e then (a, \<Sigma>) else reprep_scalar \<Sigma> a)"

fun reprep_vec :: "law_table \<Rightarrow> scalar_val list \<Rightarrow> scalar_val list \<times> law_table" where
  "reprep_vec \<Sigma> [] = ([], \<Sigma>)"
| "reprep_vec \<Sigma> (c # cs) =
    (let (c', \<Sigma>1) = reprep_scalar \<Sigma> c;
         (cs', \<Sigma>2) = reprep_vec \<Sigma>1 cs
     in (c' # cs', \<Sigma>2))"

fun vec_op_scalars :: "val \<Rightarrow> binop \<Rightarrow> val \<Rightarrow> scalar_val list option" where
  "vec_op_scalars (VVec vs) Add (VVec ws) =
    (if vs \<noteq> [] \<and> length vs = length ws
     then Some (map2 (\<lambda>v w. op_scalar v Add w) vs ws)
     else None)"
| "vec_op_scalars (VVec vs) Sub (VVec ws) =
    (if vs \<noteq> [] \<and> length vs = length ws
     then Some (map2 (\<lambda>v w. op_scalar v Sub w) vs ws)
     else None)"
| "vec_op_scalars (VVec vs) Mul (VScalar c) =
    (if vs \<noteq> [] then Some (map (\<lambda>v. op_scalar v Mul c) vs) else None)"
| "vec_op_scalars (VScalar c) Mul (VVec vs) =
    (if vs \<noteq> [] then Some (map (\<lambda>v. op_scalar c Mul v) vs) else None)"
| "vec_op_scalars (VVec vs) Div (VScalar c) =
    (if vs \<noteq> [] then Some (map (\<lambda>v. op_scalar v Div c) vs) else None)"
| "vec_op_scalars _ _ _ = None"

lemma strict_op_Mul_comm: "strict_op Mul x y = strict_op Mul y x"
  by (cases x; cases y) simp_all

lemma op_scalar_Mul_comm: "op_scalar a Mul b = op_scalar b Mul a"
  by (cases a; cases b) (auto simp: strict_op_Mul_comm)

lemma vec_op_scalars_eq_op_val:
  "vec_op_scalars w bop u = Some cs \<Longrightarrow> op_val w bop u = Some (VVec cs)"
  by (cases w; cases bop; cases u) (auto simp: op_scalar_Mul_comm split: if_splits)

lemma op_val_VVec_iff:
  "op_val w bop u = Some (VVec cs) \<longleftrightarrow> vec_op_scalars w bop u = Some cs"
  by (cases w; cases bop; cases u) (auto simp: op_scalar_Mul_comm split: if_splits)

section \<open>Big-Step Operational Semantics\<close>

inductive eval_e :: "val_env \<Rightarrow> law_table \<Rightarrow> expr \<Rightarrow> val \<Rightarrow> law_table \<Rightarrow> bool"
  and eval_e_list :: "val_env \<Rightarrow> law_table \<Rightarrow> expr list \<Rightarrow> scalar_val list \<Rightarrow> law_table \<Rightarrow> bool" where
  E_Real: "eval_e \<eta> \<Sigma> (EReal n) (VScalar (SReal (Some n))) \<Sigma>"
| E_Var: "\<eta> x = Some v \<Longrightarrow> eval_e \<eta> \<Sigma> (EVar x) v \<Sigma>"
| E_Dist: "is_real_law \<nu> \<Longrightarrow> s = fresh_inst \<Sigma> \<Longrightarrow>
    eval_e \<eta> \<Sigma> (EDist \<nu>) (VScalar (SRV (proj_inst s))) (\<Sigma>(s \<mapsto> embed_real_law \<nu>))"
| E_Op: "eval_e \<eta> \<Sigma> e1 v1 \<Sigma>1 \<Longrightarrow> eval_e \<eta> \<Sigma>1 e2 v2 \<Sigma>2 \<Longrightarrow> op_val v1 bop v2 = Some v \<Longrightarrow>
    eval_e \<eta> \<Sigma> (EOp bop e1 e2) v \<Sigma>2"
| E_Vector: "es \<noteq> [] \<Longrightarrow> eval_e_list \<eta> \<Sigma> es as \<Sigma>' \<Longrightarrow>
    eval_e \<eta> \<Sigma> (EVec es) (VVec as) \<Sigma>'"
| E_List_Nil: "eval_e_list \<eta> \<Sigma> [] [] \<Sigma>"
| E_List_Cons: "eval_e \<eta> \<Sigma> e (VScalar a) \<Sigma>1 \<Longrightarrow> eval_e_list \<eta> \<Sigma>1 es as \<Sigma>' \<Longrightarrow>
    eval_e_list \<eta> \<Sigma> (e # es) (a # as) \<Sigma>'"

inductive eval_vec_assign ::
  "val_env \<Rightarrow> law_table \<Rightarrow> expr list \<Rightarrow> scalar_val list \<Rightarrow> law_table \<Rightarrow> bool" where
  EVA_Nil: "eval_vec_assign \<eta> \<Sigma> [] [] \<Sigma>"
| EVA_Cons: "eval_e \<eta> \<Sigma> e (VScalar a) \<Sigma>1 \<Longrightarrow> commit_assign_scalar e \<Sigma>1 a = (a', \<Sigma>2) \<Longrightarrow>
    eval_vec_assign \<eta> \<Sigma>2 es as \<Sigma>' \<Longrightarrow>
    eval_vec_assign \<eta> \<Sigma> (e # es) (a' # as) \<Sigma>'"

inductive eval_s :: "val_env \<Rightarrow> law_table \<Rightarrow> stmt \<Rightarrow> val_env \<Rightarrow> law_table \<Rightarrow> bool" where
  S_Assign_Keep: "eval_e \<eta> \<Sigma> e v \<Sigma>1 \<Longrightarrow> (is_var_or_dist e \<or> is_real_val v) \<Longrightarrow>
    eval_s \<eta> \<Sigma> (SAssign x e) (\<eta>(x \<mapsto> v)) \<Sigma>1"
| S_Assign_Computed_Scalar:
    "\<not> is_var_or_dist e \<Longrightarrow> \<not> is_vec_expr e \<Longrightarrow>
     eval_e \<eta> \<Sigma> e (VScalar (SRV X)) \<Sigma>1 \<Longrightarrow>
     s = fresh_inst \<Sigma>1 \<Longrightarrow>
     eval_s \<eta> \<Sigma> (SAssign x e)
       (\<eta>(x \<mapsto> VScalar (SRV (proj_inst s)))) (\<Sigma>1(s \<mapsto> out_law \<Sigma>1 (SRV X)))"
| S_Assign_Vector:
    "es \<noteq> [] \<Longrightarrow> eval_vec_assign \<eta> \<Sigma> es as \<Sigma>' \<Longrightarrow>
     eval_s \<eta> \<Sigma> (SAssign x (EVec es)) (\<eta>(x \<mapsto> VVec as)) \<Sigma>'"
| S_Assign_Computed_Vector:
    "eval_e \<eta> \<Sigma> e1 w \<Sigma>1 \<Longrightarrow> eval_e \<eta> \<Sigma>1 e2 u \<Sigma>0 \<Longrightarrow>
     vec_op_scalars w bop u = Some cs \<Longrightarrow> reprep_vec \<Sigma>0 cs = (cs', \<Sigma>') \<Longrightarrow>
     eval_s \<eta> \<Sigma> (SAssign x (EOp bop e1 e2)) (\<eta>(x \<mapsto> VVec cs')) \<Sigma>'"
| S_Update:
    "\<eta> x = Some a \<Longrightarrow> eval_e \<eta> \<Sigma> e b \<Sigma>1 \<Longrightarrow> op_val a bop b = Some u \<Longrightarrow>
     eval_s \<eta> \<Sigma> (SUpdate x bop e) (\<eta>(x \<mapsto> u)) \<Sigma>1"
| S_Expr:
    "eval_e \<eta> \<Sigma> e v \<Sigma>1 \<Longrightarrow> eval_s \<eta> \<Sigma> (SExpr e) \<eta> \<Sigma>1"

inductive eval_p :: "val_env \<Rightarrow> law_table \<Rightarrow> prog \<Rightarrow> real_err measure \<Rightarrow> bool" where
  P_Return: "eval_e \<eta> \<Sigma> e (VScalar a) \<Sigma>1 \<Longrightarrow> eval_p \<eta> \<Sigma> (PReturn e) (out_law \<Sigma>1 a)"
| P_Seq: "eval_s \<eta> \<Sigma> s \<eta>1 \<Sigma>1 \<Longrightarrow> eval_p \<eta>1 \<Sigma>1 p \<rho> \<Longrightarrow> eval_p \<eta> \<Sigma> (PSeq s p) \<rho>"

end
