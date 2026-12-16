theory DistIR
  imports "Big_Step_RV_Semantics.HistoryReplay"
begin

section \<open>Executable Surface AST and Law-Environment Interpretation\<close>

text \<open>
  Defines the executable surface AST (\<open>ast_expr\<close>, \<open>ast_stmt\<close>, \<open>ast_prog\<close>),
  law-environment interpretation into Model B (\<open>interp_expr\<close>, \<open>interp_stmt\<close>,
  \<open>interp_ast_stmts\<close>, \<open>interp_prog\<close>), and the Value-Dist IR (\<open>ir_op\<close>, \<open>ir_prog\<close>)
  together with its big-step denotation \<open>denote_ir\<close>.
\<close>

datatype ast_expr =
  AEReal rat
| AEVar vname
| AEDist string
| AEDistIndep ast_expr
| AEOp binop ast_expr ast_expr
| AEVec "ast_expr list"

datatype ast_stmt =
  ASAssign vname ast_expr
| ASUpdate vname binop ast_expr
| ASExpr ast_expr

datatype ast_prog =
  AProg "ast_stmt list" ast_expr

type_synonym law_env = "string \<Rightarrow> real measure"

definition wf_law_env :: "law_env \<Rightarrow> bool" where
  "wf_law_env L \<longleftrightarrow> (\<forall>k. is_real_law (L k))"

fun interp_expr :: "law_env \<Rightarrow> ast_expr \<Rightarrow> expr" where
  "interp_expr _ (AEReal r) = EReal (of_rat r)"
| "interp_expr _ (AEVar x) = EVar x"
| "interp_expr L (AEDist k) = EDist (L k)"
| "interp_expr L (AEDistIndep e) = EDistIndep (interp_expr L e)"
| "interp_expr L (AEOp bop e1 e2) = EOp bop (interp_expr L e1) (interp_expr L e2)"
| "interp_expr L (AEVec es) = EVec (map (interp_expr L) es)"

fun interp_stmt :: "law_env \<Rightarrow> ast_stmt \<Rightarrow> stmt" where
  "interp_stmt L (ASAssign x e) = SAssign x (interp_expr L e)"
| "interp_stmt L (ASUpdate x bop e) = SUpdate x bop (interp_expr L e)"
| "interp_stmt L (ASExpr e) = SExpr (interp_expr L e)"

fun interp_ast_stmts :: "law_env \<Rightarrow> ast_stmt list \<Rightarrow> ast_expr \<Rightarrow> prog" where
  "interp_ast_stmts L [] e = PReturn (interp_expr L e)"
| "interp_ast_stmts L (s # ss) e = PSeq (interp_stmt L s) (interp_ast_stmts L ss e)"

definition interp_prog :: "law_env \<Rightarrow> ast_prog \<Rightarrow> prog" where
  "interp_prog L p = (case p of AProg ss e \<Rightarrow> interp_ast_stmts L ss e)"

section \<open>Value-Dist IR (Pre- and Post-mem2reg)\<close>

type_synonym ssa = string

datatype ir_op =
  IRAlloca ssa ty
| IRStore ssa ssa
| IRLoad ssa ssa ty
| IRConst ssa rat
| IRDist ssa string
| IROp ssa binop ssa ssa ty
| IRDot ssa ssa ssa ty
| IRVec ssa "ssa list" ty
| IRExtract ssa ssa nat ty
| IRInstance ssa ssa

datatype ir_prog =
  IRProg "ir_op list" ssa ty

type_synonym ssa_env = "ssa \<Rightarrow> val option"
type_synonym slot_env = "ssa \<Rightarrow> (ty \<times> val option) option"
type_synonym ir_state = "ssa_env \<times> slot_env \<times> law_table"

fun wf_ty :: "ty \<Rightarrow> bool" where
  "wf_ty (TScalar _) = True"
| "wf_ty (TVec ts) = (ts \<noteq> [])"

fun is_vec_val :: "val \<Rightarrow> bool" where
  "is_vec_val (VVec _) = True"
| "is_vec_val _ = False"

fun lookup_scalars :: "ssa_env \<Rightarrow> ssa list \<Rightarrow> scalar_val list option" where
  "lookup_scalars _ [] = Some []"
| "lookup_scalars ssa (x # xs) =
    (case ssa x of
       Some (VScalar a) \<Rightarrow> map_option (\<lambda>as. a # as) (lookup_scalars ssa xs)
     | _ \<Rightarrow> None)"

definition fresh_ssa :: "(ssa \<Rightarrow> 'a option) \<Rightarrow> (ssa \<Rightarrow> 'b option) \<Rightarrow> ssa \<Rightarrow> bool" where
  "fresh_ssa ssa slots x \<longleftrightarrow> x \<notin> dom ssa \<and> x \<notin> dom slots"

definition denote_ir_op :: "law_env \<Rightarrow> ir_state \<Rightarrow> ir_op \<Rightarrow> ir_state option" where
  "denote_ir_op L st op = (let (ssa, slots, \<Sigma>) = st in
    case op of
      IRAlloca slot \<tau> \<Rightarrow>
        if fresh_ssa ssa slots slot \<and> wf_ty \<tau>
        then Some (ssa, slots(slot \<mapsto> (\<tau>, None)), \<Sigma>)
        else None
    | IRStore v_ssa slot \<Rightarrow>
        (case (ssa v_ssa, slots slot) of
           (Some v, Some (\<tau>, _)) \<Rightarrow>
             if val_has_type \<Sigma> v \<tau>
             then Some (ssa, slots(slot \<mapsto> (\<tau>, Some v)), \<Sigma>)
             else None
         | _ \<Rightarrow> None)
    | IRLoad dst slot \<tau> \<Rightarrow>
        if fresh_ssa ssa slots dst
        then (case slots slot of
                Some (\<tau>', Some v) \<Rightarrow>
                  if \<tau>' = \<tau> \<and> val_has_type \<Sigma> v \<tau>
                  then Some (ssa(dst \<mapsto> v), slots, \<Sigma>)
                  else None
              | _ \<Rightarrow> None)
        else None
    | IRConst dst r \<Rightarrow>
        if fresh_ssa ssa slots dst
        then Some (ssa(dst \<mapsto> VScalar (SReal (Some (of_rat r)))), slots, \<Sigma>)
        else None
    | IRDist dst k \<Rightarrow>
        if fresh_ssa ssa slots dst \<and> is_real_law (L k)
        then let s = fresh_inst \<Sigma> in
             Some (ssa(dst \<mapsto> VScalar (SRV (proj_inst s))), slots, \<Sigma>(s \<mapsto> embed_real_law (L k)))
        else None
    | IROp dst bop lhs rhs res_\<tau> \<Rightarrow>
        if fresh_ssa ssa slots dst
        then (case (ssa lhs, ssa rhs) of
                (Some v1, Some v2) \<Rightarrow>
                  if \<not> (bop = Mul \<and> is_vec_val v1 \<and> is_vec_val v2)
                  then (case op_val v1 bop v2 of
                          Some v \<Rightarrow>
                            if val_has_type \<Sigma> v res_\<tau>
                            then Some (ssa(dst \<mapsto> v), slots, \<Sigma>)
                            else None
                        | None \<Rightarrow> None)
                  else None
              | _ \<Rightarrow> None)
        else None
    | IRDot dst lhs rhs res_\<tau> \<Rightarrow>
        if fresh_ssa ssa slots dst
        then (case (ssa lhs, ssa rhs) of
                (Some (VVec xs), Some (VVec ys)) \<Rightarrow>
                  (case op_val (VVec xs) Mul (VVec ys) of
                     Some v \<Rightarrow>
                       if val_has_type \<Sigma> v res_\<tau>
                       then Some (ssa(dst \<mapsto> v), slots, \<Sigma>)
                       else None
                   | None \<Rightarrow> None)
              | _ \<Rightarrow> None)
        else None
    | IRVec dst elems res_\<tau> \<Rightarrow>
        if fresh_ssa ssa slots dst \<and> elems \<noteq> []
        then (case lookup_scalars ssa elems of
                Some as \<Rightarrow>
                  if val_has_type \<Sigma> (VVec as) res_\<tau>
                  then Some (ssa(dst \<mapsto> VVec as), slots, \<Sigma>)
                  else None
              | None \<Rightarrow> None)
        else None
    | IRExtract dst v_ssa idx res_\<tau> \<Rightarrow>
        if fresh_ssa ssa slots dst
        then (case ssa v_ssa of
                Some (VVec vs) \<Rightarrow>
                  if idx < length vs \<and> val_has_type \<Sigma> (VScalar (vs ! idx)) res_\<tau>
                  then Some (ssa(dst \<mapsto> VScalar (vs ! idx)), slots, \<Sigma>)
                  else None
              | _ \<Rightarrow> None)
        else None
    | IRInstance dst src \<Rightarrow>
        if fresh_ssa ssa slots dst
        then (case ssa src of
                Some (VScalar a) \<Rightarrow>
                  if scalar_has_type \<Sigma> a TDist
                  then let (a', \<Sigma>') = fresh_scalar_inst \<Sigma> a in
                       Some (ssa(dst \<mapsto> VScalar a'), slots, \<Sigma>')
                  else None
              | _ \<Rightarrow> None)
        else None)"

fun denote_ir_ops :: "law_env \<Rightarrow> ir_state \<Rightarrow> ir_op list \<Rightarrow> ir_state option" where
  "denote_ir_ops _ st [] = Some st"
| "denote_ir_ops L st (op # ops) =
    (case denote_ir_op L st op of
       None \<Rightarrow> None
     | Some st' \<Rightarrow> denote_ir_ops L st' ops)"

definition denote_ir :: "law_env \<Rightarrow> ir_prog \<Rightarrow> real_err measure option" where
  "denote_ir L ir = (case ir of IRProg ops ret_ssa ret_\<tau> \<Rightarrow>
    (case denote_ir_ops L (Map.empty, Map.empty, Map.empty) ops of
       None \<Rightarrow> None
     | Some (ssa, _, \<Sigma>) \<Rightarrow>
         (case ssa ret_ssa of
            Some (VScalar a) \<Rightarrow>
              if is_scalar_ty ret_\<tau> \<and> val_has_type \<Sigma> (VScalar a) ret_\<tau>
              then Some (out_law \<Sigma> a)
              else None
          | _ \<Rightarrow> None)))"

section \<open>Empty-State Well-Formedness Helpers\<close>

lemma wf_table_empty[simp]: "wf_table Map.empty"
  unfolding wf_table_def by simp

lemma wf_state_empty[simp]: "wf_state Map.empty Map.empty"
  unfolding wf_state_def by simp

end
