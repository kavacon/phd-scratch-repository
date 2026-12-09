theory Types
  imports Syntax
begin

section \<open>Types and Static Typing\<close>

datatype scalar_ty = TReal | TDist

datatype ty =
  TScalar scalar_ty
| TVec "scalar_ty list"

fun is_scalar_ty :: "ty \<Rightarrow> bool" where
  "is_scalar_ty (TScalar _) = True"
| "is_scalar_ty (TVec _) = False"

fun scalar_join :: "scalar_ty \<Rightarrow> scalar_ty \<Rightarrow> scalar_ty" where
  "scalar_join TReal TReal = TReal"
| "scalar_join _ _ = TDist"

lemma scalar_join_comm: "scalar_join a b = scalar_join b a"
  by (cases a; cases b) simp_all

lemma scalar_join_TReal_left[simp]: "scalar_join TReal a = a"
  by (cases a) simp_all

lemma scalar_join_TReal_right[simp]: "scalar_join a TReal = a"
  by (cases a) simp_all

fun T_op :: "binop \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> ty option" where
  "T_op _ (TScalar \<alpha>) (TScalar \<beta>) = Some (TScalar (scalar_join \<alpha> \<beta>))"
| "T_op Add (TVec \<alpha>s) (TVec \<beta>s) =
    (if \<alpha>s \<noteq> [] \<and> length \<alpha>s = length \<beta>s
     then Some (TVec (map2 scalar_join \<alpha>s \<beta>s))
     else None)"
| "T_op Sub (TVec \<alpha>s) (TVec \<beta>s) =
    (if \<alpha>s \<noteq> [] \<and> length \<alpha>s = length \<beta>s
     then Some (TVec (map2 scalar_join \<alpha>s \<beta>s))
     else None)"
| "T_op Mul (TVec \<alpha>s) (TScalar \<beta>) =
    (if \<alpha>s \<noteq> []
     then Some (TVec (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s))
     else None)"
| "T_op Mul (TScalar \<beta>) (TVec \<alpha>s) =
    (if \<alpha>s \<noteq> []
     then Some (TVec (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s))
     else None)"
| "T_op Div (TVec \<alpha>s) (TScalar \<beta>) =
    (if \<alpha>s \<noteq> []
     then Some (TVec (map (\<lambda>\<alpha>. scalar_join \<alpha> \<beta>) \<alpha>s))
     else None)"
| "T_op Mul (TVec \<alpha>s) (TVec \<beta>s) =
    (if \<alpha>s \<noteq> [] \<and> length \<alpha>s = length \<beta>s
     then Some (TScalar (foldl scalar_join TReal (map2 scalar_join \<alpha>s \<beta>s)))
     else None)"
| "T_op _ _ _ = None"

definition is_real_law :: "real measure \<Rightarrow> bool" where
  "is_real_law \<nu> \<longleftrightarrow> prob_space \<nu> \<and> sets \<nu> = sets borel"

type_synonym ty_env = "vname \<Rightarrow> ty option"

inductive has_type_e :: "ty_env \<Rightarrow> expr \<Rightarrow> ty \<Rightarrow> bool" where
  T_Real: "has_type_e \<Gamma> (EReal n) (TScalar TReal)"
| T_Var: "\<Gamma> x = Some \<tau> \<Longrightarrow> has_type_e \<Gamma> (EVar x) \<tau>"
| T_Dist: "is_real_law \<nu> \<Longrightarrow> has_type_e \<Gamma> (EDist \<nu>) (TScalar TDist)"
| T_Vector: "es \<noteq> [] \<Longrightarrow> list_all2 (\<lambda>e \<alpha>. has_type_e \<Gamma> e (TScalar \<alpha>)) es \<alpha>s \<Longrightarrow>
    has_type_e \<Gamma> (EVec es) (TVec \<alpha>s)"
| T_Op: "has_type_e \<Gamma> e1 \<tau>1 \<Longrightarrow> has_type_e \<Gamma> e2 \<tau>2 \<Longrightarrow> T_op bop \<tau>1 \<tau>2 = Some \<tau> \<Longrightarrow>
    has_type_e \<Gamma> (EOp bop e1 e2) \<tau>"
| T_Dist_Indep: "has_type_e \<Gamma> e (TScalar TDist) \<Longrightarrow>
    has_type_e \<Gamma> (EDistIndep e) (TScalar TDist)"

inductive has_type_s :: "ty_env \<Rightarrow> stmt \<Rightarrow> ty_env \<Rightarrow> bool" where
  T_Assign: "has_type_e \<Gamma> e \<tau> \<Longrightarrow> has_type_s \<Gamma> (SAssign x e) (\<Gamma>(x \<mapsto> \<tau>))"
| T_Update: "\<Gamma> x = Some \<tau>x \<Longrightarrow> has_type_e \<Gamma> e \<sigma> \<Longrightarrow> T_op bop \<tau>x \<sigma> = Some \<tau> \<Longrightarrow>
    (bop = Mul \<or> bop = Div \<Longrightarrow> is_scalar_ty \<sigma>) \<Longrightarrow>
    has_type_s \<Gamma> (SUpdate x bop e) (\<Gamma>(x \<mapsto> \<tau>))"
| T_Expr: "has_type_e \<Gamma> e \<tau> \<Longrightarrow> has_type_s \<Gamma> (SExpr e) \<Gamma>"

inductive has_type_p :: "ty_env \<Rightarrow> prog \<Rightarrow> bool" where
  T_Return: "has_type_e \<Gamma> e (TScalar \<alpha>) \<Longrightarrow> has_type_p \<Gamma> (PReturn e)"
| T_Sequence: "has_type_s \<Gamma> s \<Gamma>1 \<Longrightarrow> has_type_p \<Gamma>1 p \<Longrightarrow> has_type_p \<Gamma> (PSeq s p)"

end
