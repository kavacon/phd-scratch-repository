theory Adequacy
  imports TypeSafety
begin

section \<open>Denotational Semantics for Representations\<close>

fun denote_e :: "val_env \<Rightarrow> law_table \<Rightarrow> expr \<Rightarrow> (val \<times> law_table) option"
  and denote_e_list :: "val_env \<Rightarrow> law_table \<Rightarrow> expr list \<Rightarrow> (scalar_val list \<times> law_table) option" where
  "denote_e \<eta> \<Sigma> (EReal n) = Some (VScalar (SReal (Some n)), \<Sigma>)"
| "denote_e \<eta> \<Sigma> (EVar x) = map_option (\<lambda>v. (v, \<Sigma>)) (\<eta> x)"
| "denote_e \<eta> \<Sigma> (EDist \<nu>) =
    (if is_real_law \<nu>
     then let s = fresh_inst \<Sigma> in Some (VScalar (SRV (proj_inst s)), \<Sigma>(s \<mapsto> embed_real_law \<nu>))
     else None)"
| "denote_e \<eta> \<Sigma> (EOp bop e1 e2) =
    (case denote_e \<eta> \<Sigma> e1 of
       None \<Rightarrow> None
     | Some (v1, \<Sigma>1) \<Rightarrow>
         (case denote_e \<eta> \<Sigma>1 e2 of
            None \<Rightarrow> None
          | Some (v2, \<Sigma>2) \<Rightarrow> map_option (\<lambda>v. (v, \<Sigma>2)) (op_val v1 bop v2)))"
| "denote_e \<eta> \<Sigma> (EVec es) =
    (if es = [] then None
     else map_option (\<lambda>(as, \<Sigma>'). (VVec as, \<Sigma>')) (denote_e_list \<eta> \<Sigma> es))"
| "denote_e_list \<eta> \<Sigma> [] = Some ([], \<Sigma>)"
| "denote_e_list \<eta> \<Sigma> (e # es) =
    (case denote_e \<eta> \<Sigma> e of
       None \<Rightarrow> None
     | Some (VScalar a, \<Sigma>1) \<Rightarrow>
         (case denote_e_list \<eta> \<Sigma>1 es of
            None \<Rightarrow> None
          | Some (as, \<Sigma>') \<Rightarrow> Some (a # as, \<Sigma>'))
     | Some (VVec _, _) \<Rightarrow> None)"

fun denote_vec_assign ::
  "val_env \<Rightarrow> law_table \<Rightarrow> expr list \<Rightarrow> (scalar_val list \<times> law_table) option" where
  "denote_vec_assign \<eta> \<Sigma> [] = Some ([], \<Sigma>)"
| "denote_vec_assign \<eta> \<Sigma> (e # es) =
    (case denote_e \<eta> \<Sigma> e of
       None \<Rightarrow> None
     | Some (VScalar a, \<Sigma>1) \<Rightarrow>
         (let (a', \<Sigma>2) = commit_assign_scalar e \<Sigma>1 a in
          (case denote_vec_assign \<eta> \<Sigma>2 es of
             None \<Rightarrow> None
           | Some (as, \<Sigma>') \<Rightarrow> Some (a' # as, \<Sigma>')))
     | Some (VVec _, _) \<Rightarrow> None)"

fun denote_s :: "val_env \<Rightarrow> law_table \<Rightarrow> stmt \<Rightarrow> (val_env \<times> law_table) option" where
  "denote_s \<eta> \<Sigma> (SAssign x (EVec es)) =
    (if es = [] then None
     else map_option (\<lambda>(as, \<Sigma>'). (\<eta>(x \<mapsto> VVec as), \<Sigma>')) (denote_vec_assign \<eta> \<Sigma> es))"
| "denote_s \<eta> \<Sigma> (SAssign x e) =
    (case denote_e \<eta> \<Sigma> e of
       None \<Rightarrow> None
     | Some (v, \<Sigma>1) \<Rightarrow>
         if is_var_or_dist e \<or> is_real_val v
         then Some (\<eta>(x \<mapsto> v), \<Sigma>1)
         else (case v of
                 VScalar (SRV X) \<Rightarrow>
                   let s = fresh_inst \<Sigma>1 in
                   Some (\<eta>(x \<mapsto> VScalar (SRV (proj_inst s))), \<Sigma>1(s \<mapsto> out_law \<Sigma>1 (SRV X)))
               | VScalar (SReal _) \<Rightarrow> None
               | VVec cs \<Rightarrow>
                   (case e of
                      EOp bop e1 e2 \<Rightarrow>
                        (case denote_e \<eta> \<Sigma> e1 of
                           Some (w, \<Sigma>a) \<Rightarrow>
                             (case denote_e \<eta> \<Sigma>a e2 of
                                Some (u, \<Sigma>0) \<Rightarrow>
                                  (case vec_op_scalars w bop u of
                                     Some cs0 \<Rightarrow>
                                       let (cs', \<Sigma>') = reprep_vec \<Sigma>0 cs0 in
                                       Some (\<eta>(x \<mapsto> VVec cs'), \<Sigma>')
                                   | None \<Rightarrow> None)
                              | None \<Rightarrow> None)
                         | None \<Rightarrow> None)
                    | _ \<Rightarrow> None)))"
| "denote_s \<eta> \<Sigma> (SUpdate x bop e) =
    (case \<eta> x of
       None \<Rightarrow> None
     | Some a \<Rightarrow>
         (case denote_e \<eta> \<Sigma> e of
            None \<Rightarrow> None
          | Some (b, \<Sigma>1) \<Rightarrow> map_option (\<lambda>u. (\<eta>(x \<mapsto> u), \<Sigma>1)) (op_val a bop b)))"
| "denote_s \<eta> \<Sigma> (SExpr e) =
    map_option (\<lambda>(_, \<Sigma>1). (\<eta>, \<Sigma>1)) (denote_e \<eta> \<Sigma> e)"

fun denote_p :: "val_env \<Rightarrow> law_table \<Rightarrow> prog \<Rightarrow> real_err measure option" where
  "denote_p \<eta> \<Sigma> (PReturn e) =
    (case denote_e \<eta> \<Sigma> e of
       Some (VScalar a, \<Sigma>1) \<Rightarrow> Some (out_law \<Sigma>1 a)
     | _ \<Rightarrow> None)"
| "denote_p \<eta> \<Sigma> (PSeq s p) =
    (case denote_s \<eta> \<Sigma> s of
       None \<Rightarrow> None
     | Some (\<eta>1, \<Sigma>1) \<Rightarrow> denote_p \<eta>1 \<Sigma>1 p)"

section \<open>A1: Adequacy for Representations\<close>

lemma A1_eval_e_mutual:
  shows "eval_e \<eta> \<Sigma> e v \<Sigma>' \<Longrightarrow> denote_e \<eta> \<Sigma> e = Some (v, \<Sigma>')"
    and "eval_e_list \<eta>2 \<Sigma>2 es as \<Sigma>2' \<Longrightarrow> denote_e_list \<eta>2 \<Sigma>2 es = Some (as, \<Sigma>2')"
  by (induction rule: eval_e_eval_e_list.inducts) (auto simp: Let_def)

lemma A1_denote_e_mutual:
  shows "denote_e \<eta> \<Sigma> e = Some (v, \<Sigma>') \<Longrightarrow> eval_e \<eta> \<Sigma> e v \<Sigma>'"
    and "denote_e_list \<eta>2 \<Sigma>2 es = Some (as, \<Sigma>2') \<Longrightarrow> eval_e_list \<eta>2 \<Sigma>2 es as \<Sigma>2'"
proof (induction \<eta> \<Sigma> e and \<eta>2 \<Sigma>2 es arbitrary: v \<Sigma>' and as \<Sigma>2' rule: denote_e_denote_e_list.induct)
  case (1 \<eta> \<Sigma> n)
  then show ?case by (auto intro: eval_e_eval_e_list.intros)
next
  case (2 \<eta> \<Sigma> x)
  then show ?case by (auto intro: eval_e_eval_e_list.intros)
next
  case (3 \<eta> \<Sigma> \<nu>)
  then show ?case by (auto simp: Let_def split: if_splits intro: eval_e_eval_e_list.intros)
next
  case (4 \<eta> \<Sigma> bop e1 e2)
  then obtain v1 \<Sigma>1 v2 where
    d1: "denote_e \<eta> \<Sigma> e1 = Some (v1, \<Sigma>1)" and
    d2: "denote_e \<eta> \<Sigma>1 e2 = Some (v2, \<Sigma>')" and
    op: "op_val v1 bop v2 = Some v"
    by (auto split: option.splits prod.splits)
  from 4(1)[OF d1] 4(2)[OF d1] d2 op show ?case
    by (auto intro: eval_e_eval_e_list.E_Op)
next
  case (5 \<eta> \<Sigma> es)
  then obtain as where ne: "es \<noteq> []" and ds: "denote_e_list \<eta> \<Sigma> es = Some (as, \<Sigma>')" and v: "v = VVec as"
    by (auto split: if_splits option.splits prod.splits)
  from 5(1)[OF ne ds] ne v show ?case
    by (auto intro: eval_e_eval_e_list.E_Vector)
next
  case (6 \<eta> \<Sigma>)
  then show ?case by (auto intro: eval_e_eval_e_list.E_List_Nil)
next
  case (7 \<eta> \<Sigma> e es)
  then obtain a \<Sigma>1 as' where
    d1: "denote_e \<eta> \<Sigma> e = Some (VScalar a, \<Sigma>1)" and
    d2: "denote_e_list \<eta> \<Sigma>1 es = Some (as', \<Sigma>2')" and
    as_eq: "as = a # as'"
    by (auto split: option.splits prod.splits val.splits)
  from 7(1)[OF d1] 7(2)[OF d1] d2 as_eq show ?case
    by (auto intro: eval_e_eval_e_list.E_List_Cons)
qed

lemma A1_adequacy_e:
  "eval_e \<eta> \<Sigma> e v \<Sigma>' \<longleftrightarrow> denote_e \<eta> \<Sigma> e = Some (v, \<Sigma>')"
  using A1_eval_e_mutual(1) A1_denote_e_mutual(1) by blast

lemma A1_adequacy_e_list:
  "eval_e_list \<eta> \<Sigma> es as \<Sigma>' \<longleftrightarrow> denote_e_list \<eta> \<Sigma> es = Some (as, \<Sigma>')"
  using A1_eval_e_mutual(2) A1_denote_e_mutual(2) by blast

lemma A1_adequacy_vec_assign:
  "eval_vec_assign \<eta> \<Sigma> es as \<Sigma>' \<longleftrightarrow> denote_vec_assign \<eta> \<Sigma> es = Some (as, \<Sigma>')"
proof
  show "eval_vec_assign \<eta> \<Sigma> es as \<Sigma>' \<Longrightarrow> denote_vec_assign \<eta> \<Sigma> es = Some (as, \<Sigma>')"
    by (induction rule: eval_vec_assign.induct) (auto simp: A1_adequacy_e)
next
  show "denote_vec_assign \<eta> \<Sigma> es = Some (as, \<Sigma>') \<Longrightarrow> eval_vec_assign \<eta> \<Sigma> es as \<Sigma>'"
  proof (induction es arbitrary: \<Sigma> as \<Sigma>')
    case Nil
    then show ?case by (auto intro: eval_vec_assign.EVA_Nil)
  next
    case (Cons e es)
    from Cons.prems obtain a \<Sigma>1 a' \<Sigma>2 as' where
      de: "denote_e \<eta> \<Sigma> e = Some (VScalar a, \<Sigma>1)" and
      com: "commit_assign_scalar e \<Sigma>1 a = (a', \<Sigma>2)" and
      des: "denote_vec_assign \<eta> \<Sigma>2 es = Some (as', \<Sigma>')" and
      as_eq: "as = a' # as'"
      by (auto split: option.splits prod.splits val.splits)
    from A1_adequacy_e[THEN iffD2, OF de] com Cons.IH[OF des] as_eq
    show ?case by (auto intro: eval_vec_assign.EVA_Cons)
  qed
qed

lemma A1_adequacy_s:
  "eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>' \<longleftrightarrow> denote_s \<eta> \<Sigma> s = Some (\<eta>', \<Sigma>')"
proof
  assume "eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>'"
  then show "denote_s \<eta> \<Sigma> s = Some (\<eta>', \<Sigma>')"
  proof (cases rule: eval_s.cases)
    case (S_Assign_Keep e v x)
    then show ?thesis
    proof (cases e)
      case (EVec es)
      with S_Assign_Keep have "eval_e \<eta> \<Sigma> (EVec es) v \<Sigma>'" by simp
      then obtain vs where "v = VVec vs" by (cases rule: eval_e.cases) auto
      with EVec S_Assign_Keep show ?thesis by simp
    qed (use S_Assign_Keep in \<open>auto simp: A1_adequacy_e\<close>)
  next
    case (S_Assign_Computed_Scalar e X \<Sigma>1 sa x)
    then show ?thesis
    proof (cases e)
      case (EVec es)
      with S_Assign_Computed_Scalar show ?thesis by simp
    qed (use S_Assign_Computed_Scalar in \<open>auto simp: A1_adequacy_e Let_def\<close>)
  next
    case (S_Assign_Vector es as x)
    then show ?thesis by (auto simp: A1_adequacy_vec_assign)
  next
    case (S_Assign_Computed_Vector e1 w \<Sigma>1 e2 u \<Sigma>0 bop cs cs' x)
    from S_Assign_Computed_Vector
    have ev: "eval_e \<eta> \<Sigma> (EOp bop e1 e2) (VVec cs) \<Sigma>0"
      by (auto intro: E_Op vec_op_scalars_eq_op_val)
    from S_Assign_Computed_Vector ev show ?thesis
      by (auto simp: A1_adequacy_e Let_def)
  next
    case (S_Update x a e b bop u)
    then show ?thesis by (auto simp: A1_adequacy_e)
  next
    case (S_Expr e v)
    then show ?thesis by (auto simp: A1_adequacy_e)
  qed
next
  assume d: "denote_s \<eta> \<Sigma> s = Some (\<eta>', \<Sigma>')"
  show "eval_s \<eta> \<Sigma> s \<eta>' \<Sigma>'"
  proof (cases s)
    case (SAssign x e)
    show ?thesis
    proof (cases e)
      case (EVec es)
      with SAssign d show ?thesis
        by (auto split: if_splits option.splits prod.splits
                 simp: A1_adequacy_vec_assign[symmetric]
                 intro: eval_s.S_Assign_Vector)
    next
      case (EReal n)
      with SAssign d show ?thesis
        by (auto intro!: eval_s.S_Assign_Keep eval_e_eval_e_list.E_Real)
    next
      case (EVar y)
      with SAssign d show ?thesis
        by (auto split: option.splits prod.splits
                 intro!: eval_s.S_Assign_Keep eval_e_eval_e_list.E_Var)
    next
      case (EDist \<nu>)
      with SAssign d show ?thesis
        by (auto simp: Let_def split: if_splits option.splits prod.splits
                 intro!: eval_s.S_Assign_Keep eval_e_eval_e_list.E_Dist)
    next
      case (EOp bop e1 e2)
      from SAssign EOp d obtain v \<Sigma>1 where
        de: "denote_e \<eta> \<Sigma> (EOp bop e1 e2) = Some (v, \<Sigma>1)"
        by (auto split: option.splits)
      show ?thesis
      proof (cases "is_real_val v")
        case True
        with SAssign EOp d de have "\<eta>' = \<eta>(x \<mapsto> v)" "\<Sigma>' = \<Sigma>1" by auto
        with A1_adequacy_e[THEN iffD2, OF de] True SAssign EOp show ?thesis
          by (auto intro: eval_s.S_Assign_Keep)
      next
        case False
        show ?thesis
        proof (cases v)
          case (VScalar a)
          with False obtain X where a_eq: "a = SRV X" by (cases a) auto
          from False SAssign EOp d de VScalar a_eq
          have eta': "\<eta>' = \<eta>(x \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>1))))"
            and sig': "\<Sigma>' = \<Sigma>1(fresh_inst \<Sigma>1 \<mapsto> out_law \<Sigma>1 (SRV X))"
            by (simp_all add: Let_def)
          from A1_adequacy_e[THEN iffD2, OF de] VScalar a_eq
          have ev: "eval_e \<eta> \<Sigma> (EOp bop e1 e2) (VScalar (SRV X)) \<Sigma>1" by simp
          have "eval_s \<eta> \<Sigma> (SAssign x (EOp bop e1 e2))
                  (\<eta>(x \<mapsto> VScalar (SRV (proj_inst (fresh_inst \<Sigma>1)))))
                  (\<Sigma>1(fresh_inst \<Sigma>1 \<mapsto> out_law \<Sigma>1 (SRV X)))"
            by (rule eval_s.S_Assign_Computed_Scalar[OF _ _ ev refl]) simp_all
          with eta' sig' SAssign EOp show ?thesis by simp
        next
          case (VVec cs)
          with SAssign EOp d de obtain w \<Sigma>a u \<Sigma>0 cs0 cs' where
            d1: "denote_e \<eta> \<Sigma> e1 = Some (w, \<Sigma>a)" and
            d2: "denote_e \<eta> \<Sigma>a e2 = Some (u, \<Sigma>0)" and
            vops: "vec_op_scalars w bop u = Some cs0" and
            rep: "reprep_vec \<Sigma>0 cs0 = (cs', \<Sigma>')" and
            eta': "\<eta>' = \<eta>(x \<mapsto> VVec cs')"
            by (cases "denote_e \<eta> \<Sigma> e1"; cases "denote_e \<eta> (snd (the (denote_e \<eta> \<Sigma> e1))) e2")
               (auto simp: Let_def split: option.split_asm prod.split_asm)
          from A1_adequacy_e[THEN iffD2, OF d1]
               A1_adequacy_e[THEN iffD2, OF d2] vops rep eta' SAssign EOp
          show ?thesis by (auto intro: eval_s.S_Assign_Computed_Vector)
        qed
      qed
    qed
  next
    case (SUpdate x bop e)
    from SUpdate d obtain a b u where
      hx: "\<eta> x = Some a" and
      de: "denote_e \<eta> \<Sigma> e = Some (b, \<Sigma>')" and
      op: "op_val a bop b = Some u" and
      eta': "\<eta>' = \<eta>(x \<mapsto> u)"
      by (cases "\<eta> x"; cases "denote_e \<eta> \<Sigma> e") (auto split: option.split_asm)
    from hx A1_adequacy_e[THEN iffD2, OF de] op eta' SUpdate
    show ?thesis by (auto intro: eval_s.S_Update)
  next
    case (SExpr e)
    from SExpr d obtain v where
      de: "denote_e \<eta> \<Sigma> e = Some (v, \<Sigma>')" and eta': "\<eta>' = \<eta>"
      by (cases "denote_e \<eta> \<Sigma> e") auto
    from A1_adequacy_e[THEN iffD2, OF de] eta' SExpr
    show ?thesis by (auto intro: eval_s.S_Expr)
  qed
qed

lemma A1_adequacy_p:
  "eval_p \<eta> \<Sigma> p \<rho> \<longleftrightarrow> denote_p \<eta> \<Sigma> p = Some \<rho>"
proof
  show "eval_p \<eta> \<Sigma> p \<rho> \<Longrightarrow> denote_p \<eta> \<Sigma> p = Some \<rho>"
    by (induction rule: eval_p.induct) (auto simp: A1_adequacy_e A1_adequacy_s)
next
  show "denote_p \<eta> \<Sigma> p = Some \<rho> \<Longrightarrow> eval_p \<eta> \<Sigma> p \<rho>"
  proof (induction p arbitrary: \<eta> \<Sigma>)
    case (PReturn e)
    then obtain a \<Sigma>1 where
      de: "denote_e \<eta> \<Sigma> e = Some (VScalar a, \<Sigma>1)" and rho: "\<rho> = out_law \<Sigma>1 a"
      by (cases "denote_e \<eta> \<Sigma> e") (auto split: val.splits)
    from A1_adequacy_e[THEN iffD2, OF de] rho show ?case
      by (auto intro: eval_p.P_Return)
  next
    case (PSeq s p)
    from PSeq.prems obtain \<eta>1 \<Sigma>1 where
      ds: "denote_s \<eta> \<Sigma> s = Some (\<eta>1, \<Sigma>1)" and dp: "denote_p \<eta>1 \<Sigma>1 p = Some \<rho>"
      by (cases "denote_s \<eta> \<Sigma> s") auto
    from A1_adequacy_s[THEN iffD2, OF ds] PSeq.IH[OF dp] show ?case
      by (auto intro: eval_p.P_Seq)
  qed
qed

section \<open>Observations and Observation Equivalence\<close>

datatype scalar_shape = ShReal real_err | ShRV
datatype val_shape = ShScalar scalar_shape | ShVec "scalar_shape list"
type_synonym state_shape = "vname \<Rightarrow> val_shape option"
type_synonym pos = "vname \<times> nat"

fun shape_scalar :: "scalar_val \<Rightarrow> scalar_shape" where
  "shape_scalar (SReal r) = ShReal r"
| "shape_scalar (SRV _) = ShRV"

fun shape_val :: "val \<Rightarrow> val_shape" where
  "shape_val (VScalar a) = ShScalar (shape_scalar a)"
| "shape_val (VVec vs) = ShVec (map shape_scalar vs)"

definition sh :: "val_env \<Rightarrow> state_shape" where
  "sh \<eta> x = map_option shape_val (\<eta> x)"

fun val_rv_pos :: "val \<Rightarrow> nat set" where
  "val_rv_pos (VScalar (SReal _)) = {}"
| "val_rv_pos (VScalar (SRV _)) = {0}"
| "val_rv_pos (VVec vs) = {j. j < length vs \<and> \<not> is_sreal (vs ! j)}"

definition rv_pos :: "val_env \<Rightarrow> pos set" where
  "rv_pos \<eta> = {(x, j). \<exists>v. \<eta> x = Some v \<and> j \<in> val_rv_pos v}"

fun val_at_pos :: "val \<Rightarrow> nat \<Rightarrow> scalar_val" where
  "val_at_pos (VScalar a) _ = a"
| "val_at_pos (VVec vs) j = vs ! j"

definition env_rv_tuple :: "val_env \<Rightarrow> outcome \<Rightarrow> pos \<Rightarrow> real_err" where
  "env_rv_tuple \<eta> \<omega> = restrict (\<lambda>q. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) (rv_pos \<eta>)"

definition obs_law :: "val_env \<Rightarrow> law_table \<Rightarrow> (pos \<Rightarrow> real_err) measure" where
  "obs_law \<eta> \<Sigma> = distr (P_table \<Sigma>) (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)) (env_rv_tuple \<eta>)"

definition obs :: "val_env \<times> law_table \<Rightarrow> state_shape \<times> (pos \<Rightarrow> real_err) measure" where
  "obs S = (sh (fst S), obs_law (fst S) (snd S))"

definition obs_equiv :: "val_env \<times> law_table \<Rightarrow> val_env \<times> law_table \<Rightarrow> bool" (infix "\<approx>" 50) where
  "S1 \<approx> S2 \<longleftrightarrow> obs S1 = obs S2"

definition val_rv_tuple :: "val \<Rightarrow> outcome \<Rightarrow> nat \<Rightarrow> real_err" where
  "val_rv_tuple v \<omega> = restrict (\<lambda>j. at_val (val_at_pos v j) \<omega>) (val_rv_pos v)"

definition val_rv_law :: "law_table \<Rightarrow> val \<Rightarrow> (nat \<Rightarrow> real_err) measure" where
  "val_rv_law \<Sigma> v = distr (P_table \<Sigma>) (PiM (val_rv_pos v) (\<lambda>_. real_err_M)) (val_rv_tuple v)"

lemma shape_scalar_eq_is_sreal:
  "shape_scalar a = shape_scalar b \<Longrightarrow> is_sreal a \<longleftrightarrow> is_sreal b"
  by (cases a; cases b) simp_all

lemma shape_val_eq_val_rv_pos:
  assumes "shape_val v1 = shape_val v2"
  shows "val_rv_pos v1 = val_rv_pos v2"
  using assms
proof (cases v1; cases v2)
  fix a b assume "v1 = VScalar a" "v2 = VScalar b" "shape_val v1 = shape_val v2"
  then show ?thesis by (cases a; cases b) simp_all
next
  fix vs1 vs2 assume v: "v1 = VVec vs1" "v2 = VVec vs2" and eq: "shape_val v1 = shape_val v2"
  from v eq have map_eq: "map shape_scalar vs1 = map shape_scalar vs2" by simp
  from map_eq_imp_length_eq[OF this] have len: "length vs1 = length vs2" .
  have nth_eq: "\<And>j. j < length vs1 \<Longrightarrow> is_sreal (vs1 ! j) \<longleftrightarrow> is_sreal (vs2 ! j)"
  proof -
    fix j assume j: "j < length vs1"
    from arg_cong[OF map_eq, of "\<lambda>xs. xs ! j"] j len
    have "shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)" by simp
    then show "is_sreal (vs1 ! j) \<longleftrightarrow> is_sreal (vs2 ! j)"
      by (rule shape_scalar_eq_is_sreal)
  qed
  from v len nth_eq show ?thesis by auto
qed simp_all

lemma sh_eq_dom:
  assumes "sh \<eta>1 = sh \<eta>2"
  shows "dom \<eta>1 = dom \<eta>2"
proof (intro set_eqI)
  fix x
  show "x \<in> dom \<eta>1 \<longleftrightarrow> x \<in> dom \<eta>2"
    using fun_cong[OF assms, of x] by (cases "\<eta>1 x"; cases "\<eta>2 x") (simp_all add: sh_def dom_def)
qed

lemma sh_eq_rv_pos:
  assumes "sh \<eta>1 = sh \<eta>2"
  shows "rv_pos \<eta>1 = rv_pos \<eta>2"
proof -
  have "\<And>x v1 v2. \<eta>1 x = Some v1 \<Longrightarrow> \<eta>2 x = Some v2 \<Longrightarrow> val_rv_pos v1 = val_rv_pos v2"
  proof -
    fix x v1 v2 assume "\<eta>1 x = Some v1" "\<eta>2 x = Some v2"
    with fun_cong[OF assms, of x] have "shape_val v1 = shape_val v2" by (simp add: sh_def)
    then show "val_rv_pos v1 = val_rv_pos v2" by (rule shape_val_eq_val_rv_pos)
  qed
  moreover from sh_eq_dom[OF assms] have "dom \<eta>1 = dom \<eta>2" .
  ultimately show ?thesis unfolding rv_pos_def by blast
qed

lemma rv_pos_remove: "rv_pos (\<eta>(x := None)) = {q \<in> rv_pos \<eta>. fst q \<noteq> x}"
  unfolding rv_pos_def by (auto split: if_splits)

lemma rv_pos_upd_notin:
  assumes "\<zeta> \<notin> dom \<eta>"
  shows "rv_pos (\<eta>(\<zeta> \<mapsto> v)) = rv_pos \<eta> \<union> ({\<zeta>} \<times> val_rv_pos v)"
  using assms unfolding rv_pos_def dom_def by (auto split: if_splits)

lemma val_at_pos_rv:
  assumes "wf_val v" "reads_only_val T v" "j \<in> val_rv_pos v"
  shows "\<exists>X. val_at_pos v j = SRV X \<and> is_rv X \<and> reads_only_rv T X"
  using assms
proof (cases v)
  case (VScalar a)
  with assms show ?thesis by (cases a) auto
next
  case (VVec vs)
  with assms have j: "j < length vs" "\<not> is_sreal (vs ! j)"
    and wf: "wf_scalar (vs ! j)" and ro: "reads_only_scalar T (vs ! j)" by auto
  from j(2) obtain X where "vs ! j = SRV X" by (cases "vs ! j") auto
  with VVec wf ro show ?thesis by simp
qed

lemma env_rv_pos_mem:
  assumes "wf_state \<eta> \<Sigma>" "q \<in> rv_pos \<eta>"
  shows "\<exists>X. val_at_pos (the (\<eta> (fst q))) (snd q) = SRV X \<and> is_rv X \<and> reads_only_rv (dom \<Sigma>) X"
proof -
  obtain x j v where q: "q = (x, j)" and hx: "\<eta> x = Some v" and hj: "j \<in> val_rv_pos v"
    using assms(2) unfolding rv_pos_def by auto
  from assms(1) hx have "wf_val v" "reads_only_val (dom \<Sigma>) v" unfolding wf_state_def by auto
  from val_at_pos_rv[OF this hj] q hx show ?thesis by simp
qed

lemma measurable_env_rv_tuple:
  assumes "wf_state \<eta> \<Sigma>"
  shows "env_rv_tuple \<eta> \<in> measurable (P_table \<Sigma>) (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M))"
  unfolding env_rv_tuple_def
proof (rule measurable_restrict)
  fix q assume q: "q \<in> rv_pos \<eta>"
  from env_rv_pos_mem[OF assms q] obtain X where
    eq: "val_at_pos (the (\<eta> (fst q))) (snd q) = SRV X" and rv: "is_rv X" by blast
  from assms have "wf_table \<Sigma>" unfolding wf_state_def by simp
  with is_rv_measurable_P_table[OF _ rv] eq show
    "(\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<in> measurable (P_table \<Sigma>) real_err_M"
    by simp
qed

lemma measurable_val_rv_tuple:
  assumes "wf_table \<Sigma>" "wf_val v"
  shows "val_rv_tuple v \<in> measurable (P_table \<Sigma>) (PiM (val_rv_pos v) (\<lambda>_. real_err_M))"
  unfolding val_rv_tuple_def
proof (rule measurable_restrict)
  fix j assume j: "j \<in> val_rv_pos v"
  from assms(2) j obtain X where eq: "val_at_pos v j = SRV X" and rv: "is_rv X"
    by (cases v; cases "val_at_pos v j") (auto, metis nth_mem wf_scalar.simps(2))
  from is_rv_measurable_P_table[OF assms(1) rv] eq
  show "(\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>) \<in> measurable (P_table \<Sigma>) real_err_M" by simp
qed

lemma F1_factor_PiM:
  assumes "finite T" "\<forall>q \<in> Q. is_rv (Ys q) \<and> reads_only_rv T (Ys q)"
  shows "\<exists>G \<in> measurable (PiM T (\<lambda>_. real_err_M)) (PiM Q (\<lambda>_. real_err_M)).
           \<forall>\<omega>. restrict (\<lambda>q. Ys q \<omega>) Q = G (restrict \<omega> T)"
proof -
  have "\<forall>q. \<exists>g. q \<in> Q \<longrightarrow>
          g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and> (\<forall>\<omega>. Ys q \<omega> = g (restrict \<omega> T))"
  proof
    fix q show "\<exists>g. q \<in> Q \<longrightarrow>
        g \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and> (\<forall>\<omega>. Ys q \<omega> = g (restrict \<omega> T))"
      using assms F1_factor[OF _ \<open>finite T\<close>, of "Ys q"] by (cases "q \<in> Q") auto
  qed
  then obtain g where g_prop: "\<And>q. q \<in> Q \<Longrightarrow>
      g q \<in> measurable (PiM T (\<lambda>_. real_err_M)) real_err_M \<and> (\<forall>\<omega>. Ys q \<omega> = g q (restrict \<omega> T))"
    by (metis choice)
  define G where "G y = restrict (\<lambda>q. g q y) Q" for y
  have G_meas: "G \<in> measurable (PiM T (\<lambda>_. real_err_M)) (PiM Q (\<lambda>_. real_err_M))"
    unfolding G_def by (rule measurable_restrict) (simp add: g_prop)
  have "\<forall>\<omega>. restrict (\<lambda>q. Ys q \<omega>) Q = G (restrict \<omega> T)"
    unfolding G_def using g_prop by (auto simp: restrict_def)
  with G_meas show ?thesis by blast
qed

section \<open>A2: Observation Steps\<close>

lemma A2_forgetting:
  assumes "wf_state \<eta>1 \<Sigma>1" "wf_state \<eta>2 \<Sigma>2" "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
  shows "(\<eta>1(x := None), \<Sigma>1) \<approx> (\<eta>2(x := None), \<Sigma>2) \<and>
         wf_state (\<eta>1(x := None)) \<Sigma>1 \<and> wf_state (\<eta>2(x := None)) \<Sigma>2"
proof -
  from assms(3) have sh_eq: "sh \<eta>1 = sh \<eta>2" and law_eq: "obs_law \<eta>1 \<Sigma>1 = obs_law \<eta>2 \<Sigma>2"
    by (simp_all add: obs_equiv_def obs_def)
  have sh': "sh (\<eta>1(x := None)) = sh (\<eta>2(x := None))"
    using fun_cong[OF sh_eq] by (intro ext) (simp add: sh_def)
  from sh_eq_rv_pos[OF sh'] have Q'_eq: "rv_pos (\<eta>1(x := None)) = rv_pos (\<eta>2(x := None))" .
  have law': "\<And>\<eta> \<Sigma>. wf_state \<eta> \<Sigma> \<Longrightarrow>
    obs_law (\<eta>(x := None)) \<Sigma> =
      distr (obs_law \<eta> \<Sigma>) (PiM (rv_pos (\<eta>(x := None))) (\<lambda>_. real_err_M))
        (\<lambda>y. restrict y (rv_pos (\<eta>(x := None))))"
  proof -
    fix \<eta> \<Sigma> assume wf: "wf_state \<eta> \<Sigma>"
    have sub: "rv_pos (\<eta>(x := None)) \<subseteq> rv_pos \<eta>" by (simp add: rv_pos_remove subset_iff)
    have r_meas: "(\<lambda>y. restrict y (rv_pos (\<eta>(x := None)))) \<in>
                    measurable (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M))
                               (PiM (rv_pos (\<eta>(x := None))) (\<lambda>_. real_err_M))"
      by (rule measurable_restrict_subset[OF sub])
    have comp_eq: "(\<lambda>y. restrict y (rv_pos (\<eta>(x := None)))) \<circ> env_rv_tuple \<eta> = env_rv_tuple (\<eta>(x := None))"
    proof (intro ext)
      fix \<omega> q
      show "((\<lambda>y. restrict y (rv_pos (\<eta>(x := None)))) \<circ> env_rv_tuple \<eta>) \<omega> q = env_rv_tuple (\<eta>(x := None)) \<omega> q"
        using sub by (cases "q \<in> rv_pos (\<eta>(x := None))") (auto simp: env_rv_tuple_def rv_pos_remove)
    qed
    have "distr (obs_law \<eta> \<Sigma>) (PiM (rv_pos (\<eta>(x := None))) (\<lambda>_. real_err_M))
            (\<lambda>y. restrict y (rv_pos (\<eta>(x := None)))) =
          distr (P_table \<Sigma>) (PiM (rv_pos (\<eta>(x := None))) (\<lambda>_. real_err_M))
            ((\<lambda>y. restrict y (rv_pos (\<eta>(x := None)))) \<circ> env_rv_tuple \<eta>)"
      unfolding obs_law_def by (rule distr_distr[OF r_meas measurable_env_rv_tuple[OF wf]])
    also have "\<dots> = obs_law (\<eta>(x := None)) \<Sigma>" by (simp add: obs_law_def comp_eq)
    finally show "obs_law (\<eta>(x := None)) \<Sigma> =
      distr (obs_law \<eta> \<Sigma>) (PiM (rv_pos (\<eta>(x := None))) (\<lambda>_. real_err_M))
        (\<lambda>y. restrict y (rv_pos (\<eta>(x := None))))" ..
  qed
  from law'[OF assms(1)] law'[OF assms(2)] law_eq Q'_eq
  have "obs_law (\<eta>1(x := None)) \<Sigma>1 = obs_law (\<eta>2(x := None)) \<Sigma>2" by simp
  moreover have "wf_state (\<eta>1(x := None)) \<Sigma>1" "wf_state (\<eta>2(x := None)) \<Sigma>2"
    using assms(1,2) unfolding wf_state_def by auto
  ultimately show ?thesis using sh' by (simp add: obs_equiv_def obs_def)
qed

lemma A2_computing_wf:
  assumes wf: "wf_state \<eta> \<Sigma>" and nmem: "\<zeta> \<notin> dom \<eta>"
    and ne: "v \<noteq> VVec []"
    and h_ok: "\<forall>j \<in> val_rv_pos v. h j \<in> measurable (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)) real_err_M \<and>
                 (\<forall>\<omega>. at_val (val_at_pos v j) \<omega> = h j (env_rv_tuple \<eta> \<omega>))"
  shows "wf_state (\<eta>(\<zeta> \<mapsto> v)) \<Sigma>"
proof -
  from wf have finD: "finite (dom \<Sigma>)" unfolding wf_state_def wf_table_def by simp
  have Ys_ok: "\<forall>q \<in> rv_pos \<eta>. is_rv (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<and>
                               reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>)"
  proof
    fix q assume "q \<in> rv_pos \<eta>"
    from env_rv_pos_mem[OF wf this] obtain X where
      "val_at_pos (the (\<eta> (fst q))) (snd q) = SRV X" "is_rv X" "reads_only_rv (dom \<Sigma>) X" by blast
    then show "is_rv (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<and>
               reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>)" by simp
  qed
  from F1_factor_PiM[OF finD Ys_ok] obtain G where
    G_meas: "G \<in> measurable (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M))"
    and G_eq_raw: "\<forall>\<omega>. restrict (\<lambda>q. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) (rv_pos \<eta>) =
                       G (restrict \<omega> (dom \<Sigma>))"
    by blast
  have G_eq: "\<forall>\<omega>. env_rv_tuple \<eta> \<omega> = G (restrict \<omega> (dom \<Sigma>))"
    unfolding env_rv_tuple_def using G_eq_raw by simp
  have sc_ok: "\<And>j. j \<in> val_rv_pos v \<Longrightarrow>
      is_rv (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>) \<and> reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)"
  proof -
    fix j assume j: "j \<in> val_rv_pos v"
    with h_ok have hj_m: "h j \<in> measurable (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)) real_err_M"
      and hj_e: "\<forall>\<omega>. at_val (val_at_pos v j) \<omega> = (h j \<circ> G) (restrict \<omega> (dom \<Sigma>))"
      using G_eq by auto
    have comp_m: "(h j \<circ> G) \<in> measurable (PiM (dom \<Sigma>) (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_comp[OF G_meas hj_m])
    have "is_rv (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)"
      unfolding is_rv_def using finD comp_m hj_e by blast
    moreover have "reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)"
      unfolding reads_only_rv_def using hj_e by metis
    ultimately show "is_rv (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>) \<and>
                     reads_only_rv (dom \<Sigma>) (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)" ..
  qed
  have "wf_val v \<and> reads_only_val (dom \<Sigma>) v"
  proof (cases v)
    case (VScalar a)
    then show ?thesis using sc_ok[of 0] by (cases a) simp_all
  next
    case (VVec vs)
    with ne have vs_ne: "vs \<noteq> []" by simp
    have "\<forall>a \<in> set vs. wf_scalar a \<and> reads_only_scalar (dom \<Sigma>) a"
    proof
      fix a assume "a \<in> set vs"
      then obtain j where j: "j < length vs" "vs ! j = a" by (meson in_set_conv_nth)
      show "wf_scalar a \<and> reads_only_scalar (dom \<Sigma>) a"
      proof (cases a)
        case (SReal r) thus ?thesis by simp
      next
        case (SRV X)
        with VVec j have "j \<in> val_rv_pos v" by simp
        from sc_ok[OF this] VVec j SRV show ?thesis by simp
      qed
    qed
    with VVec vs_ne show ?thesis by simp
  qed
  then show ?thesis using wf_state_upd[OF wf] by blast
qed

lemma A2_computing:
  assumes "wf_state \<eta>1 \<Sigma>1" "wf_state \<eta>2 \<Sigma>2" "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    "\<zeta> \<notin> dom \<eta>1" "shape_val v1 = shape_val v2" "v1 \<noteq> VVec []"
    "\<forall>j \<in> val_rv_pos v1. h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos v1 j) \<omega> = h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos v2 j) \<omega> = h j (env_rv_tuple \<eta>2 \<omega>))"
  shows "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2"
proof -
  from assms(3) have sh_eq: "sh \<eta>1 = sh \<eta>2" and law_eq: "obs_law \<eta>1 \<Sigma>1 = obs_law \<eta>2 \<Sigma>2"
    by (simp_all add: obs_equiv_def obs_def)
  from sh_eq_dom[OF sh_eq] assms(4) have notin2: "\<zeta> \<notin> dom \<eta>2" by simp
  have sh': "sh (\<eta>1(\<zeta> \<mapsto> v1)) = sh (\<eta>2(\<zeta> \<mapsto> v2))"
  proof (intro ext)
    fix x
    show "sh (\<eta>1(\<zeta> \<mapsto> v1)) x = sh (\<eta>2(\<zeta> \<mapsto> v2)) x"
      using fun_cong[OF sh_eq, of x] assms(5) by (simp add: sh_def)
  qed
  from sh_eq_rv_pos[OF sh_eq] have Q_eq: "rv_pos \<eta>1 = rv_pos \<eta>2" .
  from sh_eq_rv_pos[OF sh'] have Q'_eq: "rv_pos (\<eta>1(\<zeta> \<mapsto> v1)) = rv_pos (\<eta>2(\<zeta> \<mapsto> v2))" .
  from shape_val_eq_val_rv_pos[OF assms(5)] have J_eq: "val_rv_pos v1 = val_rv_pos v2" .
  have ne2: "v2 \<noteq> VVec []"
    using assms(5,6) by (cases v1; cases v2) (auto dest: map_eq_imp_length_eq)

  have wf1': "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1"
    using A2_computing_wf[OF assms(1,4,6)] assms(7) by blast
  have wf2': "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2"
    using A2_computing_wf[OF assms(2) notin2 ne2, of h] assms(7) Q_eq J_eq by simp

  let ?Q' = "rv_pos (\<eta>1(\<zeta> \<mapsto> v1))"
  define H :: "(pos \<Rightarrow> real_err) \<Rightarrow> pos \<Rightarrow> real_err" where
    "H y = restrict (\<lambda>q. if fst q = \<zeta> then h (snd q) y else y q) ?Q'" for y
  have H_meas: "H \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) (PiM ?Q' (\<lambda>_. real_err_M))"
    unfolding H_def
  proof (rule measurable_restrict)
    fix q assume q: "q \<in> ?Q'"
    show "(\<lambda>y. if fst q = \<zeta> then h (snd q) y else y q)
            \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
    proof (cases "fst q = \<zeta>")
      case True
      with q assms(4) have "snd q \<in> val_rv_pos v1"
        by (auto simp: rv_pos_upd_notin rv_pos_def)
      with True assms(7) show ?thesis by simp
    next
      case False
      with q assms(4) have "q \<in> rv_pos \<eta>1" by (auto simp: rv_pos_upd_notin)
      with False show ?thesis by (simp add: measurable_component_singleton)
    qed
  qed
  have law': "\<And>\<eta> \<Sigma> v. wf_state \<eta> \<Sigma> \<Longrightarrow> \<zeta> \<notin> dom \<eta> \<Longrightarrow>
      rv_pos \<eta> = rv_pos \<eta>1 \<Longrightarrow> rv_pos (\<eta>(\<zeta> \<mapsto> v)) = ?Q' \<Longrightarrow>
      (\<forall>j \<in> val_rv_pos v1. \<forall>\<omega>. at_val (val_at_pos v j) \<omega> = h j (env_rv_tuple \<eta> \<omega>)) \<Longrightarrow>
      obs_law (\<eta>(\<zeta> \<mapsto> v)) \<Sigma> = distr (obs_law \<eta> \<Sigma>) (PiM ?Q' (\<lambda>_. real_err_M)) H"
  proof -
    fix \<eta> \<Sigma> v assume wf: "wf_state \<eta> \<Sigma>" and nmem: "\<zeta> \<notin> dom \<eta>"
      and Qeq: "rv_pos \<eta> = rv_pos \<eta>1" and Q'eq: "rv_pos (\<eta>(\<zeta> \<mapsto> v)) = ?Q'"
      and h_eq: "\<forall>j \<in> val_rv_pos v1. \<forall>\<omega>. at_val (val_at_pos v j) \<omega> = h j (env_rv_tuple \<eta> \<omega>)"
    have comp_eq: "H \<circ> env_rv_tuple \<eta> = env_rv_tuple (\<eta>(\<zeta> \<mapsto> v))"
    proof (intro ext)
      fix \<omega> q
      show "(H \<circ> env_rv_tuple \<eta>) \<omega> q = env_rv_tuple (\<eta>(\<zeta> \<mapsto> v)) \<omega> q"
      proof (cases "q \<in> ?Q'")
        case False
        then show ?thesis using Q'eq by (simp add: H_def env_rv_tuple_def)
      next
        case True
        show ?thesis
        proof (cases "fst q = \<zeta>")
          case True_f: True
          with True assms(4) have "snd q \<in> val_rv_pos v1"
            by (auto simp: rv_pos_upd_notin rv_pos_def)
          from True True_f h_eq[rule_format, OF this, of \<omega>] Q'eq
          show ?thesis by (simp add: H_def env_rv_tuple_def)
        next
          case False_f: False
          with True Q'eq nmem have "q \<in> rv_pos \<eta>" by (auto simp: rv_pos_upd_notin)
          with True False_f Q'eq show ?thesis by (simp add: H_def env_rv_tuple_def)
        qed
      qed
    qed
    have H_m: "H \<in> measurable (PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)) (PiM ?Q' (\<lambda>_. real_err_M))"
      using H_meas Qeq by simp
    have "distr (obs_law \<eta> \<Sigma>) (PiM ?Q' (\<lambda>_. real_err_M)) H =
          distr (P_table \<Sigma>) (PiM ?Q' (\<lambda>_. real_err_M)) (H \<circ> env_rv_tuple \<eta>)"
      unfolding obs_law_def by (rule distr_distr[OF H_m measurable_env_rv_tuple[OF wf]])
    also have "\<dots> = obs_law (\<eta>(\<zeta> \<mapsto> v)) \<Sigma>" by (simp add: obs_law_def Q'eq comp_eq)
    finally show "obs_law (\<eta>(\<zeta> \<mapsto> v)) \<Sigma> =
      distr (obs_law \<eta> \<Sigma>) (PiM ?Q' (\<lambda>_. real_err_M)) H" ..
  qed
  have h1: "\<forall>j \<in> val_rv_pos v1. \<forall>\<omega>. at_val (val_at_pos v1 j) \<omega> = h j (env_rv_tuple \<eta>1 \<omega>)"
    and h2: "\<forall>j \<in> val_rv_pos v1. \<forall>\<omega>. at_val (val_at_pos v2 j) \<omega> = h j (env_rv_tuple \<eta>2 \<omega>)"
    using assms(7) by blast+
  from law'[OF assms(1,4) refl refl h1]
       law'[OF assms(2) notin2 Q_eq[symmetric] Q'_eq[symmetric] h2]
       law_eq sh'
  show ?thesis using wf1' wf2' by (simp add: obs_equiv_def obs_def)
qed

definition combine_pos ::
  "vname \<Rightarrow> pos set \<Rightarrow> (pos \<Rightarrow> real_err) \<times> (nat \<Rightarrow> real_err) \<Rightarrow> pos \<Rightarrow> real_err" where
  "combine_pos \<zeta> Q' p = restrict (\<lambda>q. if fst q = \<zeta> then snd p (snd q) else fst p q) Q'"

lemma obs_law_extend_indep:
  assumes wf: "wf_state \<eta> \<Sigma>" and nmem: "\<zeta> \<notin> dom \<eta>"
    and wf': "wf_table \<Sigma>'" and ext: "\<Sigma> \<sqsubseteq> \<Sigma>'"
    and wfv: "wf_val v" and rov: "reads_only_val (dom \<Sigma>' - dom \<Sigma>) v"
  shows "obs_law (\<eta>(\<zeta> \<mapsto> v)) \<Sigma>' =
         distr (obs_law \<eta> \<Sigma> \<Otimes>\<^sub>M val_rv_law \<Sigma>' v)
               (PiM (rv_pos (\<eta>(\<zeta> \<mapsto> v))) (\<lambda>_. real_err_M))
               (combine_pos \<zeta> (rv_pos (\<eta>(\<zeta> \<mapsto> v))))"
proof -
  let ?T1 = "dom \<Sigma>"
  let ?T2 = "dom \<Sigma>' - dom \<Sigma>"
  let ?R1 = "PiM ?T1 (\<lambda>_. real_err_M)"
  let ?R2 = "PiM ?T2 (\<lambda>_. real_err_M)"
  let ?NQ = "PiM (rv_pos \<eta>) (\<lambda>_. real_err_M)"
  let ?NJ = "PiM (val_rv_pos v) (\<lambda>_. real_err_M)"
  let ?Q' = "rv_pos (\<eta>(\<zeta> \<mapsto> v))"
  from wf have wfT: "wf_table \<Sigma>" and fin1: "finite ?T1" unfolding wf_state_def wf_table_def by simp_all
  from wf' have fin2: "finite ?T2" unfolding wf_table_def by simp
  have disj: "?T1 \<inter> ?T2 = {}" by blast

  have Ys_ok: "\<forall>q \<in> rv_pos \<eta>. is_rv (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<and>
                               reads_only_rv ?T1 (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>)"
  proof
    fix q assume "q \<in> rv_pos \<eta>"
    from env_rv_pos_mem[OF wf this] obtain X where
      "val_at_pos (the (\<eta> (fst q))) (snd q) = SRV X" "is_rv X" "reads_only_rv ?T1 X" by blast
    then show "is_rv (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) \<and>
               reads_only_rv ?T1 (\<lambda>\<omega>. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>)" by simp
  qed
  from F1_factor_PiM[OF fin1 Ys_ok] obtain G where
    G_meas: "G \<in> measurable ?R1 ?NQ"
    and G_eq_raw: "\<forall>\<omega>. restrict (\<lambda>q. at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega>) (rv_pos \<eta>) =
                       G (restrict \<omega> ?T1)"
    by blast
  have G_eq: "\<forall>\<omega>. env_rv_tuple \<eta> \<omega> = G (restrict \<omega> ?T1)"
    unfolding env_rv_tuple_def using G_eq_raw by simp

  have Zs_ok: "\<forall>j \<in> val_rv_pos v. is_rv (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>) \<and>
                                  reads_only_rv ?T2 (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)"
  proof
    fix j assume "j \<in> val_rv_pos v"
    from val_at_pos_rv[OF wfv rov this] obtain X where
      "val_at_pos v j = SRV X" "is_rv X" "reads_only_rv ?T2 X" by blast
    then show "is_rv (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>) \<and>
               reads_only_rv ?T2 (\<lambda>\<omega>. at_val (val_at_pos v j) \<omega>)" by simp
  qed
  from F1_factor_PiM[OF fin2 Zs_ok] obtain H where
    H_meas: "H \<in> measurable ?R2 ?NJ"
    and H_eq_raw: "\<forall>\<omega>. restrict (\<lambda>j. at_val (val_at_pos v j) \<omega>) (val_rv_pos v) = H (restrict \<omega> ?T2)"
    by blast
  have H_eq: "\<forall>\<omega>. val_rv_tuple v \<omega> = H (restrict \<omega> ?T2)"
    unfolding val_rv_tuple_def using H_eq_raw by simp

  let ?M1 = "distr (P_table \<Sigma>') ?R1 (\<lambda>\<omega>. restrict \<omega> ?T1)"
  let ?M2 = "distr (P_table \<Sigma>') ?R2 (\<lambda>\<omega>. restrict \<omega> ?T2)"
  have M1_eq: "?M1 = distr (P_table \<Sigma>) ?R1 (\<lambda>\<omega>. restrict \<omega> ?T1)"
    by (rule F2_ext_marginal[OF wfT wf' ext subset_refl])
  have r1_m: "(\<lambda>\<omega>. restrict \<omega> ?T1) \<in> measurable (P_table \<Sigma>') ?R1" by (rule measurable_restrict_P_table[OF wf'])
  have r2_m: "(\<lambda>\<omega>. restrict \<omega> ?T2) \<in> measurable (P_table \<Sigma>') ?R2" by (rule measurable_restrict_P_table[OF wf'])
  have r12_m: "(\<lambda>\<omega>. (restrict \<omega> ?T1, restrict \<omega> ?T2)) \<in> measurable (P_table \<Sigma>') (?R1 \<Otimes>\<^sub>M ?R2)"
    by (intro measurable_Pair r1_m r2_m)
  have GH_m: "(\<lambda>(x, y). (G x, H y)) \<in> measurable (?R1 \<Otimes>\<^sub>M ?R2) (?NQ \<Otimes>\<^sub>M ?NJ)"
  proof -
    have "(\<lambda>p. G (fst p)) \<in> measurable (?R1 \<Otimes>\<^sub>M ?R2) ?NQ"
      using measurable_comp[OF measurable_fst G_meas] by (simp add: comp_def)
    moreover have "(\<lambda>p. H (snd p)) \<in> measurable (?R1 \<Otimes>\<^sub>M ?R2) ?NJ"
      using measurable_comp[OF measurable_snd H_meas] by (simp add: comp_def)
    ultimately show ?thesis unfolding case_prod_beta by (rule measurable_Pair)
  qed
  have G_meas_M1: "G \<in> measurable ?M1 ?NQ" using G_meas by simp
  have H_meas_M2: "H \<in> measurable ?M2 ?NJ" using H_meas by simp
  have sf_H: "sigma_finite_measure (distr ?M2 ?NJ H)"
    by (rule prob_space_imp_sigma_finite[OF prob_space.prob_space_distr[OF
             prob_space.prob_space_distr[OF prob_space_P_table[OF wf'] r2_m] H_meas_M2]])
  have p_comp: "(\<lambda>(x, y). (G x, H y)) \<circ> (\<lambda>\<omega>. (restrict \<omega> ?T1, restrict \<omega> ?T2)) =
                (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>))"
    using G_eq H_eq by (auto simp: comp_def fun_eq_iff)
  have G_comp: "G \<circ> (\<lambda>\<omega>. restrict \<omega> ?T1) = env_rv_tuple \<eta>"
    using G_eq by (auto simp: comp_def fun_eq_iff)
  have H_comp: "H \<circ> (\<lambda>\<omega>. restrict \<omega> ?T2) = val_rv_tuple v"
    using H_eq by (auto simp: comp_def fun_eq_iff)

  have indep: "distr (P_table \<Sigma>') (?NQ \<Otimes>\<^sub>M ?NJ) (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)) =
               obs_law \<eta> \<Sigma> \<Otimes>\<^sub>M val_rv_law \<Sigma>' v"
  proof -
    have "distr (P_table \<Sigma>') (?NQ \<Otimes>\<^sub>M ?NJ) (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)) =
          distr (P_table \<Sigma>') (?NQ \<Otimes>\<^sub>M ?NJ)
            ((\<lambda>(x, y). (G x, H y)) \<circ> (\<lambda>\<omega>. (restrict \<omega> ?T1, restrict \<omega> ?T2)))"
      by (simp add: p_comp)
    also have "\<dots> = distr (distr (P_table \<Sigma>') (?R1 \<Otimes>\<^sub>M ?R2) (\<lambda>\<omega>. (restrict \<omega> ?T1, restrict \<omega> ?T2)))
                          (?NQ \<Otimes>\<^sub>M ?NJ) (\<lambda>(x, y). (G x, H y))"
      by (rule distr_distr[symmetric, OF GH_m r12_m])
    also have "\<dots> = distr (?M1 \<Otimes>\<^sub>M ?M2) (?NQ \<Otimes>\<^sub>M ?NJ) (\<lambda>(x, y). (G x, H y))"
      by (simp add: F2_disjoint_blocks[OF wf' fin1 fin2 disj])
    also have "\<dots> = distr ?M1 ?NQ G \<Otimes>\<^sub>M distr ?M2 ?NJ H"
      by (rule pair_measure_distr[symmetric, OF G_meas_M1 H_meas_M2 sf_H])
    also have "\<dots> = distr (P_table \<Sigma>) ?NQ (G \<circ> (\<lambda>\<omega>. restrict \<omega> ?T1)) \<Otimes>\<^sub>M
                    distr (P_table \<Sigma>') ?NJ (H \<circ> (\<lambda>\<omega>. restrict \<omega> ?T2))"
      by (simp add: M1_eq distr_distr[OF G_meas measurable_restrict_P_table[OF wfT]]
                    distr_distr[OF H_meas r2_m])
    also have "\<dots> = obs_law \<eta> \<Sigma> \<Otimes>\<^sub>M val_rv_law \<Sigma>' v"
      by (simp add: obs_law_def val_rv_law_def G_comp H_comp)
    finally show ?thesis .
  qed

  have C_meas: "combine_pos \<zeta> ?Q' \<in> measurable (?NQ \<Otimes>\<^sub>M ?NJ) (PiM ?Q' (\<lambda>_. real_err_M))"
    unfolding combine_pos_def
  proof (rule measurable_restrict)
    fix q assume q: "q \<in> ?Q'"
    show "(\<lambda>p. if fst q = \<zeta> then snd p (snd q) else fst p q)
            \<in> measurable (?NQ \<Otimes>\<^sub>M ?NJ) real_err_M"
    proof (cases "fst q = \<zeta>")
      case True
      with q nmem have sm: "snd q \<in> val_rv_pos v"
        by (auto simp: rv_pos_upd_notin rv_pos_def)
      have "(\<lambda>p. snd p (snd q)) = (\<lambda>u. u (snd q)) \<circ> snd" by (simp add: comp_def)
      also have "\<dots> \<in> measurable (?NQ \<Otimes>\<^sub>M ?NJ) real_err_M"
        by (rule measurable_comp[OF measurable_snd measurable_component_singleton[OF sm]])
      finally show ?thesis using True by simp
    next
      case False
      with q nmem have qm: "q \<in> rv_pos \<eta>" by (auto simp: rv_pos_upd_notin)
      have "(\<lambda>p. fst p q) = (\<lambda>y. y q) \<circ> fst" by (simp add: comp_def)
      also have "\<dots> \<in> measurable (?NQ \<Otimes>\<^sub>M ?NJ) real_err_M"
        by (rule measurable_comp[OF measurable_fst measurable_component_singleton[OF qm]])
      finally show ?thesis using False by simp
    qed
  qed

  have C_comp: "combine_pos \<zeta> ?Q' \<circ> (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)) = env_rv_tuple (\<eta>(\<zeta> \<mapsto> v))"
  proof (intro HOL.ext)
    fix \<omega> q
    show "(combine_pos \<zeta> ?Q' \<circ> (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>))) \<omega> q =
          env_rv_tuple (\<eta>(\<zeta> \<mapsto> v)) \<omega> q"
    proof (cases "q \<in> ?Q'")
      case False
      then show ?thesis by (simp add: combine_pos_def env_rv_tuple_def)
    next
      case True
      show ?thesis
      proof (cases "fst q = \<zeta>")
        case True_f: True
        with True nmem have "snd q \<in> val_rv_pos v"
          by (auto simp: rv_pos_upd_notin rv_pos_def)
        with True True_f show ?thesis
          by (simp add: combine_pos_def env_rv_tuple_def val_rv_tuple_def)
      next
        case False_f: False
        with True nmem have "q \<in> rv_pos \<eta>" by (auto simp: rv_pos_upd_notin)
        with True False_f show ?thesis
          by (simp add: combine_pos_def env_rv_tuple_def)
      qed
    qed
  qed

  have pair_m: "(\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)) \<in> measurable (P_table \<Sigma>') (?NQ \<Otimes>\<^sub>M ?NJ)"
    by (intro measurable_Pair measurable_env_rv_tuple[OF wf_state_ext[OF wf wf' ext]]
              measurable_val_rv_tuple[OF wf' wfv])
  have "distr (obs_law \<eta> \<Sigma> \<Otimes>\<^sub>M val_rv_law \<Sigma>' v) (PiM ?Q' (\<lambda>_. real_err_M)) (combine_pos \<zeta> ?Q') =
        distr (distr (P_table \<Sigma>') (?NQ \<Otimes>\<^sub>M ?NJ) (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)))
              (PiM ?Q' (\<lambda>_. real_err_M)) (combine_pos \<zeta> ?Q')"
    by (simp add: indep)
  also have "\<dots> = distr (P_table \<Sigma>') (PiM ?Q' (\<lambda>_. real_err_M))
                        (combine_pos \<zeta> ?Q' \<circ> (\<lambda>\<omega>. (env_rv_tuple \<eta> \<omega>, val_rv_tuple v \<omega>)))"
    by (rule distr_distr[OF C_meas pair_m])
  also have "\<dots> = obs_law (\<eta>(\<zeta> \<mapsto> v)) \<Sigma>'" by (simp add: obs_law_def C_comp)
  finally show ?thesis ..
qed

lemma A2_new_instances:
  assumes "wf_state \<eta>1 \<Sigma>1" "wf_state \<eta>2 \<Sigma>2" "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    "\<zeta> \<notin> dom \<eta>1" "wf_table \<Sigma>1'" "wf_table \<Sigma>2'" "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" "\<Sigma>2 \<sqsubseteq> \<Sigma>2'"
    "shape_val v1 = shape_val v2" "wf_val v1" "wf_val v2"
    "reads_only_val (dom \<Sigma>1' - dom \<Sigma>1) v1" "reads_only_val (dom \<Sigma>2' - dom \<Sigma>2) v2"
    "val_rv_law \<Sigma>1' v1 = val_rv_law \<Sigma>2' v2"
  shows "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'"
proof -
  from assms(3) have sh_eq: "sh \<eta>1 = sh \<eta>2" and law_eq: "obs_law \<eta>1 \<Sigma>1 = obs_law \<eta>2 \<Sigma>2"
    by (simp_all add: obs_equiv_def obs_def)
  from sh_eq_dom[OF sh_eq] assms(4) have notin2: "\<zeta> \<notin> dom \<eta>2" by simp
  have sh': "sh (\<eta>1(\<zeta> \<mapsto> v1)) = sh (\<eta>2(\<zeta> \<mapsto> v2))"
  proof (intro ext)
    fix x
    show "sh (\<eta>1(\<zeta> \<mapsto> v1)) x = sh (\<eta>2(\<zeta> \<mapsto> v2)) x"
      using fun_cong[OF sh_eq, of x] assms(9) by (simp add: sh_def)
  qed
  from sh_eq_rv_pos[OF sh'] have Q'_eq: "rv_pos (\<eta>1(\<zeta> \<mapsto> v1)) = rv_pos (\<eta>2(\<zeta> \<mapsto> v2))" .
  have wf1': "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1'"
    by (rule wf_state_upd[OF wf_state_ext[OF assms(1,5,7)] assms(10)
          F1_enlarge[OF assms(12) Diff_subset]])
  have wf2': "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'"
    by (rule wf_state_upd[OF wf_state_ext[OF assms(2,6,8)] assms(11)
          F1_enlarge[OF assms(13) Diff_subset]])
  from obs_law_extend_indep[OF assms(1,4,5,7,10,12)]
       obs_law_extend_indep[OF assms(2) notin2 assms(6,8,11,13)]
       Q'_eq law_eq assms(14) sh' wf1' wf2'
  show ?thesis by (simp add: obs_equiv_def obs_def)
qed

section \<open>A3: Expression Abstraction\<close>

lemma ex_fresh_vname:
  assumes "finite (S :: vname set)"
  shows "\<exists>\<zeta>. \<zeta> \<notin> S"
  using assms ex_new_if_finite infinite_UNIV_listI by blast

lemma A2_replace_var:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2)"
    and wfe1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1" and wfe2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2"
    and nmem: "\<zeta> \<notin> dom \<eta>1" and nmem2: "\<zeta> \<notin> dom \<eta>2" and neq: "\<zeta> \<noteq> x" and nev: "v1 \<noteq> VVec []"
  shows "(\<eta>1(x \<mapsto> v1), \<Sigma>1) \<approx> (\<eta>2(x \<mapsto> v2), \<Sigma>2) \<and>
         wf_state (\<eta>1(x \<mapsto> v1)) \<Sigma>1 \<and> wf_state (\<eta>2(x \<mapsto> v2)) \<Sigma>2"
proof -
  from eq have sh_eq: "sh (\<eta>1(\<zeta> \<mapsto> v1)) = sh (\<eta>2(\<zeta> \<mapsto> v2))" by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of \<zeta>] have shv: "shape_val v1 = shape_val v2" by (simp add: sh_def)
  from A2_forgetting[OF wfe1 wfe2 eq, of x]
  have eq_rm: "((\<eta>1(\<zeta> \<mapsto> v1))(x := None), \<Sigma>1) \<approx> ((\<eta>2(\<zeta> \<mapsto> v2))(x := None), \<Sigma>2)"
    and wfrm1: "wf_state ((\<eta>1(\<zeta> \<mapsto> v1))(x := None)) \<Sigma>1"
    and wfrm2: "wf_state ((\<eta>2(\<zeta> \<mapsto> v2))(x := None)) \<Sigma>2" by blast+
  have x_notin: "x \<notin> dom ((\<eta>1(\<zeta> \<mapsto> v1))(x := None))" by simp
  let ?h = "\<lambda>j y. y (\<zeta>, j)"
  have h_ok: "\<forall>j \<in> val_rv_pos v1. ?h j \<in> measurable (PiM (rv_pos ((\<eta>1(\<zeta> \<mapsto> v1))(x := None))) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos v1 j) \<omega> = ?h j (env_rv_tuple ((\<eta>1(\<zeta> \<mapsto> v1))(x := None)) \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos v2 j) \<omega> = ?h j (env_rv_tuple ((\<eta>2(\<zeta> \<mapsto> v2))(x := None)) \<omega>))"
  proof (intro ballI conjI allI)
    fix j assume j: "j \<in> val_rv_pos v1"
    from shape_val_eq_val_rv_pos[OF shv] j have j2: "j \<in> val_rv_pos v2" by simp
    from neq j have q1: "(\<zeta>, j) \<in> rv_pos ((\<eta>1(\<zeta> \<mapsto> v1))(x := None))"
      unfolding rv_pos_def by auto
    from neq j2 have q2: "(\<zeta>, j) \<in> rv_pos ((\<eta>2(\<zeta> \<mapsto> v2))(x := None))"
      unfolding rv_pos_def by auto
    show "?h j \<in> measurable (PiM (rv_pos ((\<eta>1(\<zeta> \<mapsto> v1))(x := None))) (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_component_singleton[OF q1])
    fix \<omega>
    show "at_val (val_at_pos v1 j) \<omega> = ?h j (env_rv_tuple ((\<eta>1(\<zeta> \<mapsto> v1))(x := None)) \<omega>)"
      using q1 neq by (simp add: env_rv_tuple_def)
    show "at_val (val_at_pos v2 j) \<omega> = ?h j (env_rv_tuple ((\<eta>2(\<zeta> \<mapsto> v2))(x := None)) \<omega>)"
      using q2 neq by (simp add: env_rv_tuple_def)
  qed
  from A2_computing[OF wfrm1 wfrm2 eq_rm x_notin shv nev h_ok]
  have eq_add: "(((\<eta>1(\<zeta> \<mapsto> v1))(x := None))(x \<mapsto> v1), \<Sigma>1) \<approx> (((\<eta>2(\<zeta> \<mapsto> v2))(x := None))(x \<mapsto> v2), \<Sigma>2)"
    and wfadd1: "wf_state (((\<eta>1(\<zeta> \<mapsto> v1))(x := None))(x \<mapsto> v1)) \<Sigma>1"
    and wfadd2: "wf_state (((\<eta>2(\<zeta> \<mapsto> v2))(x := None))(x \<mapsto> v2)) \<Sigma>2" by blast+
  from A2_forgetting[OF wfadd1 wfadd2 eq_add, of \<zeta>] nmem nmem2 neq
  have "((((\<eta>1(\<zeta> \<mapsto> v1))(x := None))(x \<mapsto> v1))(\<zeta> := None)) = \<eta>1(x \<mapsto> v1)"
       "((((\<eta>2(\<zeta> \<mapsto> v2))(x := None))(x \<mapsto> v2))(\<zeta> := None)) = \<eta>2(x \<mapsto> v2)"
    by (auto simp: fun_eq_iff dom_def)
  with A2_forgetting[OF wfadd1 wfadd2 eq_add, of \<zeta>] show ?thesis by simp
qed

lemma shape_scalar_is_sreal_eq:
  "shape_scalar a = shape_scalar b \<Longrightarrow> is_sreal a \<Longrightarrow> a = b"
  by (cases a; cases b) simp_all

lemma shape_scalar_op_scalar:
  "shape_scalar a1 = shape_scalar a2 \<Longrightarrow> shape_scalar b1 = shape_scalar b2 \<Longrightarrow>
   shape_scalar (op_scalar a1 bop b1) = shape_scalar (op_scalar a2 bop b2)"
  by (cases a1; cases a2; cases b1; cases b2) simp_all

definition sc_proj :: "scalar_shape \<Rightarrow> pos \<Rightarrow> (pos \<Rightarrow> real_err) \<Rightarrow> real_err" where
  "sc_proj s q y = (case s of ShReal r \<Rightarrow> r | ShRV \<Rightarrow> y q)"

lemma measurable_sc_proj:
  "(s = ShRV \<Longrightarrow> q \<in> Q) \<Longrightarrow> sc_proj s q \<in> measurable (PiM Q (\<lambda>_. real_err_M)) real_err_M"
  unfolding sc_proj_def by (cases s) (simp_all add: measurable_component_singleton)

lemma sc_proj_eval:
  assumes "shape_scalar a = s" "s = ShRV \<Longrightarrow> q \<in> rv_pos \<eta> \<and> at_val (val_at_pos (the (\<eta> (fst q))) (snd q)) \<omega> = at_val a \<omega>"
  shows "at_val a \<omega> = sc_proj s q (env_rv_tuple \<eta> \<omega>)"
  using assms(2) unfolding assms(1)[symmetric] by (cases a) (auto simp: sc_proj_def env_rv_tuple_def)

lemma shape_val_VVec_eq_len:
  "shape_val (VVec xs) = shape_val (VVec ys) \<Longrightarrow> length xs = length ys"
  by (metis length_map shape_val.simps(2) val_shape.inject(2))

lemma shape_val_map2_op:
  assumes l1: "length vs1 = length ws1" and l2: "length vs1 = length vs2" and l3: "length ws1 = length ws2"
    and sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
    and sb: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (ws1 ! j) = shape_scalar (ws2 ! j)"
  shows "shape_val (VVec (map2 (\<lambda>a b. op_scalar a bop b) vs1 ws1)) =
         shape_val (VVec (map2 (\<lambda>a b. op_scalar a bop b) vs2 ws2))"
proof -
  let ?xs = "map shape_scalar (map2 (\<lambda>a b. op_scalar a bop b) vs1 ws1)"
  let ?ys = "map shape_scalar (map2 (\<lambda>a b. op_scalar a bop b) vs2 ws2)"
  have "?xs = ?ys"
  proof (rule nth_equalityI)
    show "length ?xs = length ?ys" using l1 l2 l3 by simp
  next
    fix i assume "i < length ?xs"
    with l1 l2 l3 have i: "i < length vs1" "i < length ws1" "i < length vs2" "i < length ws2" by simp_all
    from i show "?xs ! i = ?ys ! i"
      by (simp add: shape_scalar_op_scalar[OF sa[OF i(1)] sb[OF i(1)]])
  qed
  thus ?thesis by simp
qed

lemma shape_val_map_op:
  assumes l2: "length vs1 = length vs2" and sc: "shape_scalar c1 = shape_scalar c2"
    and sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
  shows "shape_val (VVec (map (\<lambda>a. op_scalar a bop c1) vs1)) =
         shape_val (VVec (map (\<lambda>a. op_scalar a bop c2) vs2))"
proof -
  let ?xs = "map shape_scalar (map (\<lambda>a. op_scalar a bop c1) vs1)"
  let ?ys = "map shape_scalar (map (\<lambda>a. op_scalar a bop c2) vs2)"
  have "?xs = ?ys"
  proof (rule nth_equalityI)
    show "length ?xs = length ?ys" using l2 by simp
  next
    fix i assume "i < length ?xs"
    with l2 have i: "i < length vs1" "i < length vs2" by simp_all
    from i show "?xs ! i = ?ys ! i"
      by (simp add: shape_scalar_op_scalar[OF sa[OF i(1)] sc])
  qed
  thus ?thesis by simp
qed

lemma map_shape_scalar_nth:
  "map shape_scalar xs = map shape_scalar ys \<Longrightarrow> j < length xs \<Longrightarrow> shape_scalar (xs ! j) = shape_scalar (ys ! j)"
  by (metis map_eq_imp_length_eq nth_map)

lemma A3_op_val_computing:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h11: "\<eta>1 z1 = Some v11" and h12: "\<eta>2 z1 = Some v12"
    and h21: "\<eta>1 z2 = Some v21" and h22: "\<eta>2 z2 = Some v22"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "(op_val v11 bop v21 \<noteq> None) \<longleftrightarrow> (op_val v12 bop v22 \<noteq> None)"
    and "op_val v11 bop v21 = Some w1 \<Longrightarrow> op_val v12 bop v22 = Some w2 \<Longrightarrow>
         (\<eta>1(\<zeta> \<mapsto> w1), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> w2), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> w1)) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta> \<mapsto> w2)) \<Sigma>2"
proof -
  from eq have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of z1] h11 h12 have shv1: "shape_val v11 = shape_val v12" by (simp add: sh_def)
  from fun_cong[OF sh_eq, of z2] h21 h22 have shv2: "shape_val v21 = shape_val v22" by (simp add: sh_def)
  have op_none_iff: "(op_val v11 bop v21 \<noteq> None) \<longleftrightarrow> (op_val v12 bop v22 \<noteq> None)"
  proof (cases v11; cases v21)
    fix a b assume "v11 = VScalar a" "v21 = VScalar b"
    with shv1 shv2 obtain a' b' where "v12 = VScalar a'" "v22 = VScalar b'"
      by (cases v12; cases v22) auto
    with \<open>v11 = _\<close> \<open>v21 = _\<close> show ?thesis by (cases bop) simp_all
  next
    fix a vs assume "v11 = VScalar a" "v21 = VVec vs"
    with shv1 shv2 obtain a' ws where "v12 = VScalar a'" "v22 = VVec ws" "length vs = length ws"
      by (cases v12; cases v22) (auto dest: map_eq_imp_length_eq)
    then have neq: "(vs = []) \<longleftrightarrow> (ws = [])" by (cases vs; cases ws; simp)
    with \<open>v11 = _\<close> \<open>v21 = _\<close> \<open>v12 = _\<close> \<open>v22 = _\<close> show ?thesis by (cases bop) auto
  next
    fix vs b assume "v11 = VVec vs" "v21 = VScalar b"
    with shv1 shv2 obtain ws b' where "v12 = VVec ws" "v22 = VScalar b'" "length vs = length ws"
      by (cases v12; cases v22) (auto dest: map_eq_imp_length_eq)
    then have neq: "(vs = []) \<longleftrightarrow> (ws = [])" by (cases vs; cases ws; simp)
    with \<open>v11 = _\<close> \<open>v21 = _\<close> \<open>v12 = _\<close> \<open>v22 = _\<close> show ?thesis by (cases bop) auto
  next
    fix vs ws assume "v11 = VVec vs" "v21 = VVec ws"
    with shv1 shv2 obtain vs' ws' where "v12 = VVec vs'" "v22 = VVec ws'"
      "length vs = length vs'" "length ws = length ws'"
      by (cases v12; cases v22) (auto dest: map_eq_imp_length_eq)
    then have neq: "(vs = []) \<longleftrightarrow> (vs' = [])" by (cases vs; cases vs'; simp)
    moreover have mul_vv: "\<And>xs ys. (op_val (VVec xs) Mul (VVec ys) \<noteq> None) \<longleftrightarrow> (xs \<noteq> [] \<and> length xs = length ys)"
      by (simp split: if_splits)
    ultimately show ?thesis using \<open>v11 = _\<close> \<open>v21 = _\<close> \<open>v12 = _\<close> \<open>v22 = _\<close>
      \<open>length vs = length vs'\<close> \<open>length ws = length ws'\<close>
      by (cases bop) (simp_all add: mul_vv)
  qed
  then show "(op_val v11 bop v21 \<noteq> None) \<longleftrightarrow> (op_val v12 bop v22 \<noteq> None)" .

  assume w1: "op_val v11 bop v21 = Some w1" and w2: "op_val v12 bop v22 = Some w2"
  have op_sc_ok: "\<And>a1 a2 b1 b2 q1 q2 b'.
      shape_scalar a1 = shape_scalar a2 \<Longrightarrow> shape_scalar b1 = shape_scalar b2 \<Longrightarrow>
      (shape_scalar a1 = ShRV \<Longrightarrow> q1 \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 (fst q1))) (snd q1)) \<omega> = at_val a1 \<omega>)) \<Longrightarrow>
      (shape_scalar a2 = ShRV \<Longrightarrow> q1 \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 (fst q1))) (snd q1)) \<omega> = at_val a2 \<omega>)) \<Longrightarrow>
      (shape_scalar b1 = ShRV \<Longrightarrow> q2 \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 (fst q2))) (snd q2)) \<omega> = at_val b1 \<omega>)) \<Longrightarrow>
      (shape_scalar b2 = ShRV \<Longrightarrow> q2 \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 (fst q2))) (snd q2)) \<omega> = at_val b2 \<omega>)) \<Longrightarrow>
      (\<lambda>y. strict_op b' (sc_proj (shape_scalar a1) q1 y) (sc_proj (shape_scalar b1) q2 y))
        \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
      (\<forall>\<omega>. at_val (op_scalar a1 b' b1) \<omega> =
        strict_op b' (sc_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>1 \<omega>))
                     (sc_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>1 \<omega>))) \<and>
      (\<forall>\<omega>. at_val (op_scalar a2 b' b2) \<omega> =
        strict_op b' (sc_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>2 \<omega>))
                     (sc_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>2 \<omega>)))"
  proof (intro conjI allI)
    fix a1 a2 b1 b2 :: scalar_val and q1 q2 :: pos and b' :: binop
    assume sa: "shape_scalar a1 = shape_scalar a2" and sb: "shape_scalar b1 = shape_scalar b2"
      and qa1: "shape_scalar a1 = ShRV \<Longrightarrow> q1 \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 (fst q1))) (snd q1)) \<omega> = at_val a1 \<omega>)"
      and qa2: "shape_scalar a2 = ShRV \<Longrightarrow> q1 \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 (fst q1))) (snd q1)) \<omega> = at_val a2 \<omega>)"
      and qb1: "shape_scalar b1 = ShRV \<Longrightarrow> q2 \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 (fst q2))) (snd q2)) \<omega> = at_val b1 \<omega>)"
      and qb2: "shape_scalar b2 = ShRV \<Longrightarrow> q2 \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 (fst q2))) (snd q2)) \<omega> = at_val b2 \<omega>)"
    show "(\<lambda>y. strict_op b' (sc_proj (shape_scalar a1) q1 y) (sc_proj (shape_scalar b1) q2 y))
            \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_strict_op_comp[OF measurable_sc_proj measurable_sc_proj])
         (use qa1 qb1 in auto)
    fix \<omega>
    have e1: "at_val a1 \<omega> = sc_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>1 \<omega>)"
      using sc_proj_eval[OF refl, of a1 q1 \<eta>1 \<omega>] qa1 by auto
    have e2: "at_val b1 \<omega> = sc_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>1 \<omega>)"
      using sc_proj_eval[OF refl, of b1 q2 \<eta>1 \<omega>] qb1 by auto
    have e3: "at_val a2 \<omega> = sc_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>2 \<omega>)"
      using sc_proj_eval[OF sa[symmetric], of q1 \<eta>2 \<omega>] sa qa2 by auto
    have e4: "at_val b2 \<omega> = sc_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>2 \<omega>)"
      using sc_proj_eval[OF sb[symmetric], of q2 \<eta>2 \<omega>] sb qb2 by auto
    show "at_val (op_scalar a1 b' b1) \<omega> =
          strict_op b' (sc_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>1 \<omega>))
                       (sc_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>1 \<omega>))"
      using e1 e2 by (cases a1; cases b1) simp_all
    show "at_val (op_scalar a2 b' b2) \<omega> =
          strict_op b' (sc_proj (shape_scalar a1) q1 (env_rv_tuple \<eta>2 \<omega>))
                       (sc_proj (shape_scalar b1) q2 (env_rv_tuple \<eta>2 \<omega>))"
      using e3 e4 by (cases a2; cases b2) simp_all
  qed

  have "\<exists>h. shape_val w1 = shape_val w2 \<and> w1 \<noteq> VVec [] \<and>
    (\<forall>j \<in> val_rv_pos w1. h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = h j (env_rv_tuple \<eta>2 \<omega>)))"
  proof (cases "(v11, bop, v21)" rule: op_val.cases)
    case (1 sa1 b' sb1)
    with shv1 shv2 obtain sa2 sb2 where
      v12: "v12 = VScalar sa2" and v22: "v22 = VScalar sb2"
      and sa: "shape_scalar sa1 = shape_scalar sa2"
      and sb: "shape_scalar sb1 = shape_scalar sb2"
      by (cases v12; cases v22) auto
    from 1 w1 w2 v12 v22 have w1_eq: "w1 = VScalar (op_scalar sa1 b' sb1)"
      and w2_eq: "w2 = VScalar (op_scalar sa2 b' sb2)" by simp_all
    have q11: "shape_scalar sa1 = ShRV \<Longrightarrow> (z1, 0) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z1)) 0) \<omega> = at_val sa1 \<omega>)"
      using 1 h11 by (cases sa1) (auto simp: rv_pos_def)
    have q12: "shape_scalar sa2 = ShRV \<Longrightarrow> (z1, 0) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z1)) 0) \<omega> = at_val sa2 \<omega>)"
      using v12 h12 by (cases sa2) (auto simp: rv_pos_def)
    have q21: "shape_scalar sb1 = ShRV \<Longrightarrow> (z2, 0) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z2)) 0) \<omega> = at_val sb1 \<omega>)"
      using 1 h21 by (cases sb1) (auto simp: rv_pos_def)
    have q22: "shape_scalar sb2 = ShRV \<Longrightarrow> (z2, 0) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z2)) 0) \<omega> = at_val sb2 \<omega>)"
      using v22 h22 by (cases sb2) (auto simp: rv_pos_def)
    from op_sc_ok[OF sa sb, of "(z1, 0)" "(z2, 0)" b'] q11 q12 q21 q22
         shape_scalar_op_scalar[OF sa sb, of b'] w1_eq w2_eq
    show ?thesis by (intro exI[of _ "\<lambda>_ y. strict_op b' (sc_proj (shape_scalar sa1) (z1, 0) y) (sc_proj (shape_scalar sb1) (z2, 0) y)"]) auto
  next
    case (2 vs1 ws1)
    with shv1 shv2 obtain vs2 ws2 where v12: "v12 = VVec vs2" and v22: "v22 = VVec ws2"
      by (cases v12; cases v22) auto
    from 2 w1 have ne: "vs1 \<noteq> []" and l1: "length vs1 = length ws1" by (auto split: if_splits)
    have l2: "length vs1 = length vs2" by (rule shape_val_VVec_eq_len) (use shv1 2 v12 in simp)
    have l3: "length ws1 = length ws2" by (rule shape_val_VVec_eq_len) (use shv2 2 v22 in simp)
    have sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
      using shv1 2 v12 by (auto intro: map_shape_scalar_nth)
    have sb: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (ws1 ! j) = shape_scalar (ws2 ! j)"
      using shv2 2 v22 l1 by (auto intro: map_shape_scalar_nth)
    from 2 w1 w2 v12 v22 ne l1 l2 l3
    have w1_eq: "w1 = VVec (map2 (\<lambda>a b. op_scalar a Add b) vs1 ws1)"
      and w2_eq: "w2 = VVec (map2 (\<lambda>a b. op_scalar a Add b) vs2 ws2)" by (auto split: if_splits)
    let ?h = "\<lambda>j y. strict_op Add (sc_proj (shape_scalar (vs1 ! j)) (z1, j) y)
                                   (sc_proj (shape_scalar (ws1 ! j)) (z2, j) y)"
    have shw: "shape_val w1 = shape_val w2"
      unfolding w1_eq w2_eq by (rule shape_val_map2_op[OF l1 l2 l3 sa sb])
    have h_ok: "\<forall>j \<in> val_rv_pos w1. ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
                  (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
                  (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
    proof
      fix j assume hj: "j \<in> val_rv_pos w1"
      with w1_eq l1 have j: "j < length vs1" by simp
      have q11: "shape_scalar (vs1 ! j) = ShRV \<Longrightarrow> (z1, j) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z1)) j) \<omega> = at_val (vs1 ! j) \<omega>)"
        using 2 h11 j by (cases "vs1 ! j") (auto simp: rv_pos_def)
      have q12: "shape_scalar (vs2 ! j) = ShRV \<Longrightarrow> (z1, j) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z1)) j) \<omega> = at_val (vs2 ! j) \<omega>)"
        using v12 h12 j l2 by (cases "vs2 ! j") (auto simp: rv_pos_def)
      have q21: "shape_scalar (ws1 ! j) = ShRV \<Longrightarrow> (z2, j) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z2)) j) \<omega> = at_val (ws1 ! j) \<omega>)"
        using 2 h21 j l1 by (cases "ws1 ! j") (auto simp: rv_pos_def)
      have q22: "shape_scalar (ws2 ! j) = ShRV \<Longrightarrow> (z2, j) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z2)) j) \<omega> = at_val (ws2 ! j) \<omega>)"
        using v22 h22 j l1 l3 by (cases "ws2 ! j") (auto simp: rv_pos_def)
      have j2: "j < length ws1" "j < length vs2" "j < length ws2" using j l1 l2 l3 by simp_all
      from op_sc_ok[OF sa[OF j] sb[OF j], of "(z1, j)" "(z2, j)" Add] q11 q12 q21 q22 j j2 w1_eq w2_eq
      show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
            (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
            (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))" by simp
    qed
    have ne_ws: "ws1 \<noteq> []" using ne l1 by (cases vs1; cases ws1) simp_all
    from shw h_ok w1_eq ne ne_ws l1 show ?thesis by (intro exI[of _ ?h]) simp
  next
    case (3 vs1 ws1)
    with shv1 shv2 obtain vs2 ws2 where v12: "v12 = VVec vs2" and v22: "v22 = VVec ws2"
      by (cases v12; cases v22) auto
    from 3 w1 have ne: "vs1 \<noteq> []" and l1: "length vs1 = length ws1" by (auto split: if_splits)
    have l2: "length vs1 = length vs2" by (rule shape_val_VVec_eq_len) (use shv1 3 v12 in simp)
    have l3: "length ws1 = length ws2" by (rule shape_val_VVec_eq_len) (use shv2 3 v22 in simp)
    have sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
      using shv1 3 v12 by (auto intro: map_shape_scalar_nth)
    have sb: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (ws1 ! j) = shape_scalar (ws2 ! j)"
      using shv2 3 v22 l1 by (auto intro: map_shape_scalar_nth)
    from 3 w1 w2 v12 v22 ne l1 l2 l3
    have w1_eq: "w1 = VVec (map2 (\<lambda>a b. op_scalar a Sub b) vs1 ws1)"
      and w2_eq: "w2 = VVec (map2 (\<lambda>a b. op_scalar a Sub b) vs2 ws2)" by (auto split: if_splits)
    let ?h = "\<lambda>j y. strict_op Sub (sc_proj (shape_scalar (vs1 ! j)) (z1, j) y)
                                   (sc_proj (shape_scalar (ws1 ! j)) (z2, j) y)"
    have shw: "shape_val w1 = shape_val w2"
      unfolding w1_eq w2_eq by (rule shape_val_map2_op[OF l1 l2 l3 sa sb])
    have h_ok: "\<forall>j \<in> val_rv_pos w1. ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
                  (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
                  (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
    proof
      fix j assume hj: "j \<in> val_rv_pos w1"
      with w1_eq l1 have j: "j < length vs1" by simp
      have q11: "shape_scalar (vs1 ! j) = ShRV \<Longrightarrow> (z1, j) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z1)) j) \<omega> = at_val (vs1 ! j) \<omega>)"
        using 3 h11 j by (cases "vs1 ! j") (auto simp: rv_pos_def)
      have q12: "shape_scalar (vs2 ! j) = ShRV \<Longrightarrow> (z1, j) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z1)) j) \<omega> = at_val (vs2 ! j) \<omega>)"
        using v12 h12 j l2 by (cases "vs2 ! j") (auto simp: rv_pos_def)
      have q21: "shape_scalar (ws1 ! j) = ShRV \<Longrightarrow> (z2, j) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z2)) j) \<omega> = at_val (ws1 ! j) \<omega>)"
        using 3 h21 j l1 by (cases "ws1 ! j") (auto simp: rv_pos_def)
      have q22: "shape_scalar (ws2 ! j) = ShRV \<Longrightarrow> (z2, j) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z2)) j) \<omega> = at_val (ws2 ! j) \<omega>)"
        using v22 h22 j l1 l3 by (cases "ws2 ! j") (auto simp: rv_pos_def)
      have j2: "j < length ws1" "j < length vs2" "j < length ws2" using j l1 l2 l3 by simp_all
      from op_sc_ok[OF sa[OF j] sb[OF j], of "(z1, j)" "(z2, j)" Sub] q11 q12 q21 q22 j j2 w1_eq w2_eq
      show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
            (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
            (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))" by simp
    qed
    have ne_ws: "ws1 \<noteq> []" using ne l1 by (cases vs1; cases ws1) simp_all
    from shw h_ok w1_eq ne ne_ws l1 show ?thesis by (intro exI[of _ ?h]) simp
  next
    case (4 vs1 c1)
    with shv1 shv2 obtain vs2 c2 where v12: "v12 = VVec vs2" and v22: "v22 = VScalar c2"
      by (cases v12; cases v22) auto
    from 4 w1 have ne: "vs1 \<noteq> []" by (auto split: if_splits)
    have l2: "length vs1 = length vs2" by (rule shape_val_VVec_eq_len) (use shv1 4 v12 in simp)
    have sb: "shape_scalar c1 = shape_scalar c2" using shv2 4 v22 by simp
    have sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
      using shv1 4 v12 by (auto intro: map_shape_scalar_nth)
    from 4 w1 w2 v12 v22 ne l2
    have w1_eq: "w1 = VVec (map (\<lambda>a. op_scalar a Mul c1) vs1)"
      and w2_eq: "w2 = VVec (map (\<lambda>a. op_scalar a Mul c2) vs2)" by (auto split: if_splits)
    let ?h = "\<lambda>j y. strict_op Mul (sc_proj (shape_scalar (vs1 ! j)) (z1, j) y)
                                   (sc_proj (shape_scalar c1) (z2, 0) y)"
    have shw: "shape_val w1 = shape_val w2"
      unfolding w1_eq w2_eq by (rule shape_val_map_op[OF l2 sb sa])
    have h_ok: "\<forall>j \<in> val_rv_pos w1. ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
                  (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
                  (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
    proof
      fix j assume hj: "j \<in> val_rv_pos w1"
      with w1_eq have j: "j < length vs1" by simp
      have q11: "shape_scalar (vs1 ! j) = ShRV \<Longrightarrow> (z1, j) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z1)) j) \<omega> = at_val (vs1 ! j) \<omega>)"
        using 4 h11 j by (cases "vs1 ! j") (auto simp: rv_pos_def)
      have q12: "shape_scalar (vs2 ! j) = ShRV \<Longrightarrow> (z1, j) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z1)) j) \<omega> = at_val (vs2 ! j) \<omega>)"
        using v12 h12 j l2 by (cases "vs2 ! j") (auto simp: rv_pos_def)
      have q21: "shape_scalar c1 = ShRV \<Longrightarrow> (z2, 0) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z2)) 0) \<omega> = at_val c1 \<omega>)"
        using 4 h21 by (cases c1) (auto simp: rv_pos_def)
      have q22: "shape_scalar c2 = ShRV \<Longrightarrow> (z2, 0) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z2)) 0) \<omega> = at_val c2 \<omega>)"
        using v22 h22 by (cases c2) (auto simp: rv_pos_def)
      have j2: "j < length vs2" using j l2 by simp
      from op_sc_ok[OF sa[OF j] sb, of "(z1, j)" "(z2, 0)" Mul] q11 q12 q21 q22 j j2 w1_eq w2_eq
      show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
            (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
            (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))" by simp
    qed
    from shw h_ok w1_eq ne show ?thesis by (intro exI[of _ ?h]) simp
  next
    case (5 c1 vs1)
    with shv1 shv2 obtain c2 vs2 where v12: "v12 = VScalar c2" and v22: "v22 = VVec vs2"
      by (cases v12; cases v22) auto
    from 5 w1 have ne: "vs1 \<noteq> []" by (auto split: if_splits)
    have l2: "length vs1 = length vs2" by (rule shape_val_VVec_eq_len) (use shv2 5 v22 in simp)
    have sb: "shape_scalar c1 = shape_scalar c2" using shv1 5 v12 by simp
    have sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
      using shv2 5 v22 by (auto intro: map_shape_scalar_nth)
    from 5 w1 w2 v12 v22 ne l2
    have w1_eq: "w1 = VVec (map (\<lambda>a. op_scalar a Mul c1) vs1)"
      and w2_eq: "w2 = VVec (map (\<lambda>a. op_scalar a Mul c2) vs2)" by (auto split: if_splits)
    let ?h = "\<lambda>j y. strict_op Mul (sc_proj (shape_scalar (vs1 ! j)) (z2, j) y)
                                   (sc_proj (shape_scalar c1) (z1, 0) y)"
    have shw: "shape_val w1 = shape_val w2"
      unfolding w1_eq w2_eq by (rule shape_val_map_op[OF l2 sb sa])
    have h_ok: "\<forall>j \<in> val_rv_pos w1. ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
                  (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
                  (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
    proof
      fix j assume hj: "j \<in> val_rv_pos w1"
      with w1_eq have j: "j < length vs1" by simp
      have q11: "shape_scalar (vs1 ! j) = ShRV \<Longrightarrow> (z2, j) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z2)) j) \<omega> = at_val (vs1 ! j) \<omega>)"
        using 5 h21 j by (cases "vs1 ! j") (auto simp: rv_pos_def)
      have q12: "shape_scalar (vs2 ! j) = ShRV \<Longrightarrow> (z2, j) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z2)) j) \<omega> = at_val (vs2 ! j) \<omega>)"
        using v22 h22 j l2 by (cases "vs2 ! j") (auto simp: rv_pos_def)
      have q21: "shape_scalar c1 = ShRV \<Longrightarrow> (z1, 0) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z1)) 0) \<omega> = at_val c1 \<omega>)"
        using 5 h11 by (cases c1) (auto simp: rv_pos_def)
      have q22: "shape_scalar c2 = ShRV \<Longrightarrow> (z1, 0) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z1)) 0) \<omega> = at_val c2 \<omega>)"
        using v12 h12 by (cases c2) (auto simp: rv_pos_def)
      have j2: "j < length vs2" using j l2 by simp
      from op_sc_ok[OF sa[OF j] sb, of "(z2, j)" "(z1, 0)" Mul] q11 q12 q21 q22 j j2 w1_eq w2_eq
      show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
            (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
            (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))" by simp
    qed
    from shw h_ok w1_eq ne show ?thesis by (intro exI[of _ ?h]) simp
  next
    case (6 vs1 c1)
    with shv1 shv2 obtain vs2 c2 where v12: "v12 = VVec vs2" and v22: "v22 = VScalar c2"
      by (cases v12; cases v22) auto
    from 6 w1 have ne: "vs1 \<noteq> []" by (auto split: if_splits)
    have l2: "length vs1 = length vs2" by (rule shape_val_VVec_eq_len) (use shv1 6 v12 in simp)
    have sb: "shape_scalar c1 = shape_scalar c2" using shv2 6 v22 by simp
    have sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
      using shv1 6 v12 by (auto intro: map_shape_scalar_nth)
    from 6 w1 w2 v12 v22 ne l2
    have w1_eq: "w1 = VVec (map (\<lambda>a. op_scalar a Div c1) vs1)"
      and w2_eq: "w2 = VVec (map (\<lambda>a. op_scalar a Div c2) vs2)" by (auto split: if_splits)
    let ?h = "\<lambda>j y. strict_op Div (sc_proj (shape_scalar (vs1 ! j)) (z1, j) y)
                                   (sc_proj (shape_scalar c1) (z2, 0) y)"
    have shw: "shape_val w1 = shape_val w2"
      unfolding w1_eq w2_eq by (rule shape_val_map_op[OF l2 sb sa])
    have h_ok: "\<forall>j \<in> val_rv_pos w1. ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
                  (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
                  (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
    proof
      fix j assume hj: "j \<in> val_rv_pos w1"
      with w1_eq have j: "j < length vs1" by simp
      have q11: "shape_scalar (vs1 ! j) = ShRV \<Longrightarrow> (z1, j) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z1)) j) \<omega> = at_val (vs1 ! j) \<omega>)"
        using 6 h11 j by (cases "vs1 ! j") (auto simp: rv_pos_def)
      have q12: "shape_scalar (vs2 ! j) = ShRV \<Longrightarrow> (z1, j) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z1)) j) \<omega> = at_val (vs2 ! j) \<omega>)"
        using v12 h12 j l2 by (cases "vs2 ! j") (auto simp: rv_pos_def)
      have q21: "shape_scalar c1 = ShRV \<Longrightarrow> (z2, 0) \<in> rv_pos \<eta>1 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>1 z2)) 0) \<omega> = at_val c1 \<omega>)"
        using 6 h21 by (cases c1) (auto simp: rv_pos_def)
      have q22: "shape_scalar c2 = ShRV \<Longrightarrow> (z2, 0) \<in> rv_pos \<eta>2 \<and> (\<forall>\<omega>. at_val (val_at_pos (the (\<eta>2 z2)) 0) \<omega> = at_val c2 \<omega>)"
        using v22 h22 by (cases c2) (auto simp: rv_pos_def)
      have j2: "j < length vs2" using j l2 by simp
      from op_sc_ok[OF sa[OF j] sb, of "(z1, j)" "(z2, 0)" Div] q11 q12 q21 q22 j j2 w1_eq w2_eq
      show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
            (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
            (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))" by simp
    qed
    from shw h_ok w1_eq ne show ?thesis by (intro exI[of _ ?h]) simp
  next
    case (7 vs1 ws1)
    with shv1 shv2 obtain vs2 ws2 where v12: "v12 = VVec vs2" and v22: "v22 = VVec ws2"
      by (cases v12; cases v22) auto
    from 7 w1 have ne: "vs1 \<noteq> []" and l1: "length vs1 = length ws1" by (auto split: if_splits)
    have l2: "length vs1 = length vs2" by (rule shape_val_VVec_eq_len) (use shv1 7 v12 in simp)
    have l3: "length ws1 = length ws2" by (rule shape_val_VVec_eq_len) (use shv2 7 v22 in simp)
    have sa: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (vs1 ! j) = shape_scalar (vs2 ! j)"
      using shv1 7 v12 by (auto intro: map_shape_scalar_nth)
    have sb: "\<And>j. j < length vs1 \<Longrightarrow> shape_scalar (ws1 ! j) = shape_scalar (ws2 ! j)"
      using shv2 7 v22 l1 by (auto intro: map_shape_scalar_nth)
    have rv_eq1: "(\<forall>a \<in> set vs1. is_sreal a) \<longleftrightarrow> (\<forall>a \<in> set vs2. is_sreal a)"
      using l2 sa by (auto simp: all_set_conv_all_nth) (meson shape_scalar_eq_is_sreal)+
    have rv_eq2: "(\<forall>b \<in> set ws1. is_sreal b) \<longleftrightarrow> (\<forall>b \<in> set ws2. is_sreal b)"
      using l1 l3 sb by (auto simp: all_set_conv_all_nth) (meson shape_scalar_eq_is_sreal)+
    have real_iff: "((\<forall>a \<in> set vs1. is_sreal a) \<and> (\<forall>b \<in> set ws1. is_sreal b)) \<longleftrightarrow>
                    ((\<forall>a \<in> set vs2. is_sreal a) \<and> (\<forall>b \<in> set ws2. is_sreal b))"
      using rv_eq1 rv_eq2 by blast
    show ?thesis
    proof (cases "(\<forall>a \<in> set vs1. is_sreal a) \<and> (\<forall>b \<in> set ws1. is_sreal b)")
      case True
      have eq_v: "vs1 = vs2"
      proof (rule nth_equalityI)
        show "length vs1 = length vs2" by (rule l2)
      next
        fix j assume j: "j < length vs1"
        from True nth_mem[OF j] have "is_sreal (vs1 ! j)" by blast
        from shape_scalar_is_sreal_eq[OF sa[OF j] this] show "vs1 ! j = vs2 ! j" .
      qed
      have eq_w: "ws1 = ws2"
      proof (rule nth_equalityI)
        show "length ws1 = length ws2" by (rule l3)
      next
        fix j assume j: "j < length ws1"
        from True nth_mem[OF j] j l1 have "is_sreal (ws1 ! j)" and j1: "j < length vs1" by auto
        from shape_scalar_is_sreal_eq[OF sb[OF j1] this(1)] show "ws1 ! j = ws2 ! j" .
      qed
      with 7 v12 v22 w1 w2 True eq_v eq_w show ?thesis by (auto split: if_splits)
    next
      case False
      with 7 v12 v22 w1 w2 ne l1 l2 l3 real_iff obtain r1 r2 where
        w1_eq: "w1 = VScalar (SRV r1)" and w2_eq: "w2 = VScalar (SRV r2)"
        and r1_def: "r1 = (\<lambda>\<omega>. strict_sum (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs1 ws1))"
        and r2_def: "r2 = (\<lambda>\<omega>. strict_sum (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs2 ws2))"
        by (auto split: if_splits)
      let ?fs = "map (\<lambda>k y. strict_op Mul (sc_proj (shape_scalar (vs1 ! k)) (z1, k) y)
                                          (sc_proj (shape_scalar (ws1 ! k)) (z2, k) y)) [0..<length vs1]"
      let ?h = "\<lambda>_ y. strict_sum (map (\<lambda>f. f y) ?fs)"
      have fs_m: "\<And>f. f \<in> set ?fs \<Longrightarrow> f \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
      proof -
        fix f assume "f \<in> set ?fs"
        then obtain k where k: "k < length vs1"
          and fk: "f = (\<lambda>y. strict_op Mul (sc_proj (shape_scalar (vs1 ! k)) (z1, k) y)
                                          (sc_proj (shape_scalar (ws1 ! k)) (z2, k) y))" by auto
        have q1: "shape_scalar (vs1 ! k) = ShRV \<Longrightarrow> (z1, k) \<in> rv_pos \<eta>1"
          using 7 h11 k by (cases "vs1 ! k") (auto simp: rv_pos_def)
        have q2: "shape_scalar (ws1 ! k) = ShRV \<Longrightarrow> (z2, k) \<in> rv_pos \<eta>1"
          using 7 h21 k l1 by (cases "ws1 ! k") (auto simp: rv_pos_def)
        show "f \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
          unfolding fk by (rule measurable_strict_op_comp[OF measurable_sc_proj measurable_sc_proj])
                          (use q1 q2 in auto)
      qed
      have h_m: "?h 0 \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
        unfolding strict_sum_def by (rule measurable_foldl_strict_op[OF _ fs_m]) simp
      have e1: "\<And>\<omega>. r1 \<omega> = ?h 0 (env_rv_tuple \<eta>1 \<omega>)"
      proof -
        fix \<omega>
        have "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs1 ws1 =
              map (\<lambda>f. f (env_rv_tuple \<eta>1 \<omega>)) ?fs"
        proof (rule nth_equalityI)
          fix k assume k: "k < length (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs1 ws1)"
          with l1 have kv: "k < length vs1" by simp
          have q11: "shape_scalar (vs1 ! k) = ShRV \<Longrightarrow> (z1, k) \<in> rv_pos \<eta>1 \<and> at_val (val_at_pos (the (\<eta>1 z1)) k) \<omega> = at_val (vs1 ! k) \<omega>"
            using 7 h11 kv by (cases "vs1 ! k") (auto simp: rv_pos_def)
          have q21: "shape_scalar (ws1 ! k) = ShRV \<Longrightarrow> (z2, k) \<in> rv_pos \<eta>1 \<and> at_val (val_at_pos (the (\<eta>1 z2)) k) \<omega> = at_val (ws1 ! k) \<omega>"
            using 7 h21 kv l1 by (cases "ws1 ! k") (auto simp: rv_pos_def)
          show "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs1 ws1 ! k =
                map (\<lambda>f. f (env_rv_tuple \<eta>1 \<omega>)) ?fs ! k"
            using kv l1 sc_proj_eval[OF refl, of "vs1 ! k" "(z1, k)" \<eta>1 \<omega>]
                  sc_proj_eval[OF refl, of "ws1 ! k" "(z2, k)" \<eta>1 \<omega>] q11 q21 by simp
        qed (simp add: l1)
        then show "r1 \<omega> = ?h 0 (env_rv_tuple \<eta>1 \<omega>)" by (simp add: r1_def)
      qed
      have e2: "\<And>\<omega>. r2 \<omega> = ?h 0 (env_rv_tuple \<eta>2 \<omega>)"
      proof -
        fix \<omega>
        have "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs2 ws2 =
              map (\<lambda>f. f (env_rv_tuple \<eta>2 \<omega>)) ?fs"
        proof (rule nth_equalityI)
          fix k assume k: "k < length (map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs2 ws2)"
          with l1 l2 l3 have kv: "k < length vs1" by simp
          have q12: "shape_scalar (vs2 ! k) = ShRV \<Longrightarrow> (z1, k) \<in> rv_pos \<eta>2 \<and> at_val (val_at_pos (the (\<eta>2 z1)) k) \<omega> = at_val (vs2 ! k) \<omega>"
            using v12 h12 kv l2 by (cases "vs2 ! k") (auto simp: rv_pos_def)
          have q22: "shape_scalar (ws2 ! k) = ShRV \<Longrightarrow> (z2, k) \<in> rv_pos \<eta>2 \<and> at_val (val_at_pos (the (\<eta>2 z2)) k) \<omega> = at_val (ws2 ! k) \<omega>"
            using v22 h22 kv l1 l3 by (cases "ws2 ! k") (auto simp: rv_pos_def)
          have kv2: "k < length vs2" "k < length ws2" using kv l1 l2 l3 by simp_all
          show "map2 (\<lambda>v w. strict_op Mul (at_val v \<omega>) (at_val w \<omega>)) vs2 ws2 ! k =
                map (\<lambda>f. f (env_rv_tuple \<eta>2 \<omega>)) ?fs ! k"
            using kv kv2 sa[OF kv] sb[OF kv]
                  sc_proj_eval[OF sa[OF kv, symmetric], of "(z1, k)" \<eta>2 \<omega>]
                  sc_proj_eval[OF sb[OF kv, symmetric], of "(z2, k)" \<eta>2 \<omega>]
                  q12 q22 by simp
        qed (use l1 l2 l3 in auto)
        then show "r2 \<omega> = ?h 0 (env_rv_tuple \<eta>2 \<omega>)" by (simp add: r2_def)
      qed
      from w1_eq w2_eq h_m e1 e2 show ?thesis by (intro exI[of _ ?h]) simp
    qed
  qed (use w1 in auto)
  then obtain h where shw: "shape_val w1 = shape_val w2" and nev: "w1 \<noteq> VVec []"
    and h_ok: "\<forall>j \<in> val_rv_pos w1. h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos w1 j) \<omega> = h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos w2 j) \<omega> = h j (env_rv_tuple \<eta>2 \<omega>))" by blast
  from A2_computing[OF wf1 wf2 eq nmem shw nev h_ok] show
    "(\<eta>1(\<zeta> \<mapsto> w1), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> w2), \<Sigma>2) \<and> wf_state (\<eta>1(\<zeta> \<mapsto> w1)) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta> \<mapsto> w2)) \<Sigma>2" .
qed

lemma val_rv_law_proj_inst:
  assumes wfT: "wf_table \<Sigma>" and s: "s \<notin> dom \<Sigma>" and law: "is_err_law \<mu>"
  shows "val_rv_law (\<Sigma>(s \<mapsto> \<mu>)) (VScalar (SRV (proj_inst s))) = PiM {0} (\<lambda>_. \<mu>)"
proof -
  let ?\<Sigma>' = "\<Sigma>(s \<mapsto> \<mu>)"
  from F4_ext_single[OF wfT s law] have wfT': "wf_table ?\<Sigma>'" by simp
  have inj: "inj_on (\<lambda>_::nat. s) {0}" by (simp add: inj_on_def)
  have hat: "hat_table ?\<Sigma>' s = \<mu>" by (simp add: hat_table_def)
  have sets_eq: "sets (PiM {0} (\<lambda>_. hat_table ?\<Sigma>' s)) = sets (PiM {0} (\<lambda>_. real_err_M))"
    by (rule sets_PiM_cong) (simp_all add: sets_hat_table[OF wfT'])
  have tup: "val_rv_tuple (VScalar (SRV (proj_inst s))) = (\<lambda>\<omega>. restrict (\<lambda>_. \<omega> s) {0})"
    by (intro HOL.ext) (simp add: val_rv_tuple_def proj_inst_def restrict_def)
  have "val_rv_law ?\<Sigma>' (VScalar (SRV (proj_inst s))) =
        distr (PiM UNIV (hat_table ?\<Sigma>')) (PiM {0} (\<lambda>_. hat_table ?\<Sigma>' s)) (\<lambda>\<omega>. restrict (\<lambda>_. \<omega> s) {0})"
    unfolding val_rv_law_def P_table_def tup
    by (simp, rule distr_cong[OF refl sets_eq[symmetric] refl])
  also have "\<dots> = PiM {0} (\<lambda>_. hat_table ?\<Sigma>' s)"
    by (rule distr_PiM_reindex[OF prob_space_hat_table[OF wfT'] inj]) simp
  finally show ?thesis using hat by simp
qed

lemma denote_e_names_agree:
  assumes "\<forall>y \<in> expr_names e. \<eta> y = \<eta>' y"
  shows "denote_e \<eta> \<Sigma> e = denote_e \<eta>' \<Sigma> e"
proof (cases "denote_e \<eta> \<Sigma> e"; cases "denote_e \<eta>' \<Sigma> e")
  fix a b assume "denote_e \<eta> \<Sigma> e = Some a" "denote_e \<eta>' \<Sigma> e = Some b"
  with A1_adequacy_e E2_eval_e_names[OF assms] eval_e_det
  show ?thesis by (metis prod.collapse)
next
  fix a assume "denote_e \<eta> \<Sigma> e = Some a" "denote_e \<eta>' \<Sigma> e = None"
  with A1_adequacy_e E2_eval_e_names[OF assms] show ?thesis by (metis prod.collapse)
next
  fix b assume "denote_e \<eta> \<Sigma> e = None" "denote_e \<eta>' \<Sigma> e = Some b"
  with A1_adequacy_e E2_eval_e_names[OF assms] show ?thesis by (metis prod.collapse)
qed simp

lemma denote_e_list_names_agree:
  assumes "\<forall>e \<in> set es. \<forall>y \<in> expr_names e. \<eta> y = \<eta>' y"
  shows "denote_e_list \<eta> \<Sigma> es = denote_e_list \<eta>' \<Sigma> es"
  using assms
proof (induction es arbitrary: \<Sigma>)
  case Nil thus ?case by simp
next
  case (Cons e es)
  from Cons.prems have h1: "\<forall>y \<in> expr_names e. \<eta> y = \<eta>' y"
    and h2: "\<forall>e' \<in> set es. \<forall>y \<in> expr_names e'. \<eta> y = \<eta>' y" by simp_all
  show ?case
    by (cases "denote_e \<eta>' \<Sigma> e")
       (auto simp: denote_e_names_agree[OF h1] Cons.IH[OF h2] split: val.splits)
qed

lemma finite_expr_names[simp]: "finite (expr_names e)"
  by (induction e) simp_all

definition abs_ok ::
  "(val_env \<Rightarrow> law_table \<Rightarrow> ('a \<times> law_table) option) \<Rightarrow> ('a \<Rightarrow> val) \<Rightarrow>
   val_env \<Rightarrow> law_table \<Rightarrow> val_env \<Rightarrow> law_table \<Rightarrow> bool" where
  "abs_ok f wrap \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 \<longleftrightarrow>
     ((\<exists>v1 \<Sigma>1'. f \<eta>1 \<Sigma>1 = Some (v1, \<Sigma>1')) \<longleftrightarrow> (\<exists>v2 \<Sigma>2'. f \<eta>2 \<Sigma>2 = Some (v2, \<Sigma>2'))) \<and>
     (\<forall>v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>. f \<eta>1 \<Sigma>1 = Some (v1, \<Sigma>1') \<longrightarrow> f \<eta>2 \<Sigma>2 = Some (v2, \<Sigma>2') \<longrightarrow>
        \<zeta> \<notin> dom \<eta>1 \<longrightarrow>
        (\<eta>1(\<zeta> \<mapsto> wrap v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> wrap v2), \<Sigma>2') \<and>
        wf_state (\<eta>1(\<zeta> \<mapsto> wrap v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> wrap v2)) \<Sigma>2' \<and>
        \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2')"

lemma abs_ok_I:
  assumes "((\<exists>v1 \<Sigma>1'. f \<eta>1 \<Sigma>1 = Some (v1, \<Sigma>1')) \<longleftrightarrow> (\<exists>v2 \<Sigma>2'. f \<eta>2 \<Sigma>2 = Some (v2, \<Sigma>2')))"
    and "\<And>v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>. f \<eta>1 \<Sigma>1 = Some (v1, \<Sigma>1') \<Longrightarrow> f \<eta>2 \<Sigma>2 = Some (v2, \<Sigma>2') \<Longrightarrow>
           \<zeta> \<notin> dom \<eta>1 \<Longrightarrow>
           (\<eta>1(\<zeta> \<mapsto> wrap v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> wrap v2), \<Sigma>2') \<and>
           wf_state (\<eta>1(\<zeta> \<mapsto> wrap v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> wrap v2)) \<Sigma>2' \<and>
           \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
  shows "abs_ok f wrap \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2"
  using assms unfolding abs_ok_def by blast

lemma A3_expr_abstraction_abs:
  "\<forall>\<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2. wf_state \<eta>1 \<Sigma>1 \<longrightarrow> wf_state \<eta>2 \<Sigma>2 \<longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<longrightarrow>
     abs_ok (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2"
proof (induction e)
  case (EReal n)
  show ?case
  proof (intro allI impI, rule abs_ok_I)
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    show "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 (EReal n) = Some (v1, \<Sigma>1')) \<longleftrightarrow>
          (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 (EReal n) = Some (v2, \<Sigma>2'))" by simp
  next
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>
    assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
      and d1: "denote_e \<eta>1 \<Sigma>1 (EReal n) = Some (v1, \<Sigma>1')"
      and d2: "denote_e \<eta>2 \<Sigma>2 (EReal n) = Some (v2, \<Sigma>2')"
      and nmem: "\<zeta> \<notin> dom \<eta>1"
    from d1 d2 have v: "v1 = VScalar (SReal (Some n))" "v2 = VScalar (SReal (Some n))"
      and s: "\<Sigma>1' = \<Sigma>1" "\<Sigma>2' = \<Sigma>2" by simp_all
    from A2_computing[OF wf1 wf2 eq nmem, of v1 v2 "\<lambda>_ _. None"] v s
    show "(\<eta>1(\<zeta> \<mapsto> id v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> id v2), \<Sigma>2') \<and>
          wf_state (\<eta>1(\<zeta> \<mapsto> id v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> id v2)) \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
  qed
next
  case (EVar x)
  show ?case
  proof (intro allI impI, rule abs_ok_I)
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    from eq have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
    from sh_eq_dom[OF sh_eq] show "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 (EVar x) = Some (v1, \<Sigma>1')) \<longleftrightarrow>
          (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 (EVar x) = Some (v2, \<Sigma>2'))" by (auto simp: dom_def)
  next
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>
    assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
      and d1: "denote_e \<eta>1 \<Sigma>1 (EVar x) = Some (v1, \<Sigma>1')"
      and d2: "denote_e \<eta>2 \<Sigma>2 (EVar x) = Some (v2, \<Sigma>2')"
      and nmem: "\<zeta> \<notin> dom \<eta>1"
    from eq have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
    from d1 d2 have h1: "\<eta>1 x = Some v1" and h2: "\<eta>2 x = Some v2"
      and s: "\<Sigma>1' = \<Sigma>1" "\<Sigma>2' = \<Sigma>2" by auto
    from fun_cong[OF sh_eq, of x] h1 h2 have shv: "shape_val v1 = shape_val v2" by (simp add: sh_def)
    from wf1 h1 have "wf_val v1" unfolding wf_state_def by blast
    then have nev: "v1 \<noteq> VVec []" by (cases v1) auto
    let ?h = "\<lambda>j y. y (x, j)"
    have h_ok: "\<forall>j \<in> val_rv_pos v1. ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
       (\<forall>\<omega>. at_val (val_at_pos v1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
       (\<forall>\<omega>. at_val (val_at_pos v2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
    proof (intro ballI conjI allI)
      fix j assume j: "j \<in> val_rv_pos v1"
      from shape_val_eq_val_rv_pos[OF shv] j have j2: "j \<in> val_rv_pos v2" by simp
      from h1 j have q1: "(x, j) \<in> rv_pos \<eta>1" unfolding rv_pos_def by auto
      from h2 j2 have q2: "(x, j) \<in> rv_pos \<eta>2" unfolding rv_pos_def by auto
      show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
        by (rule measurable_component_singleton[OF q1])
      fix \<omega>
      show "at_val (val_at_pos v1 j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)"
        using q1 h1 by (simp add: env_rv_tuple_def)
      show "at_val (val_at_pos v2 j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>)"
        using q2 h2 by (simp add: env_rv_tuple_def)
    qed
    from A2_computing[OF wf1 wf2 eq nmem shv nev h_ok] s
    show "(\<eta>1(\<zeta> \<mapsto> id v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> id v2), \<Sigma>2') \<and>
          wf_state (\<eta>1(\<zeta> \<mapsto> id v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> id v2)) \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
  qed
next
  case (EDist \<nu>)
  show ?case
  proof (intro allI impI, rule abs_ok_I)
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    show "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 (EDist \<nu>) = Some (v1, \<Sigma>1')) \<longleftrightarrow>
          (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 (EDist \<nu>) = Some (v2, \<Sigma>2'))" by (simp add: Let_def)
  next
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>
    assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
      and d1: "denote_e \<eta>1 \<Sigma>1 (EDist \<nu>) = Some (v1, \<Sigma>1')"
      and d2: "denote_e \<eta>2 \<Sigma>2 (EDist \<nu>) = Some (v2, \<Sigma>2')"
      and nmem: "\<zeta> \<notin> dom \<eta>1"
    from d1 d2 obtain s1 s2 where law: "is_real_law \<nu>"
      and s1: "s1 = fresh_inst \<Sigma>1" "v1 = VScalar (SRV (proj_inst s1))" "\<Sigma>1' = \<Sigma>1(s1 \<mapsto> embed_real_law \<nu>)"
      and s2: "s2 = fresh_inst \<Sigma>2" "v2 = VScalar (SRV (proj_inst s2))" "\<Sigma>2' = \<Sigma>2(s2 \<mapsto> embed_real_law \<nu>)"
      by (auto simp: Let_def split: if_splits)
    from wf1 have wfT1: "wf_table \<Sigma>1" and fin1: "finite (dom \<Sigma>1)" unfolding wf_state_def wf_table_def by simp_all
    from wf2 have wfT2: "wf_table \<Sigma>2" and fin2: "finite (dom \<Sigma>2)" unfolding wf_state_def wf_table_def by simp_all
    note elaw = is_err_law_embed_real_law[OF law]
    from fresh_inst_notin_dom[OF fin1] s1(1) have n1: "s1 \<notin> dom \<Sigma>1" by simp
    from fresh_inst_notin_dom[OF fin2] s2(1) have n2: "s2 \<notin> dom \<Sigma>2" by simp
    from E1_new_inst[OF wfT1 elaw s1(1,3)]
    have wfT1': "wf_table \<Sigma>1'" and ext1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and wf_v1: "wf_val v1" using s1(2) by auto
    from E1_new_inst[OF wfT2 elaw s2(1,3)]
    have wfT2': "wf_table \<Sigma>2'" and ext2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" and wf_v2: "wf_val v2" using s2(2) by auto
    from s1(3) n1 have d1_sub: "{s1} \<subseteq> dom \<Sigma>1' - dom \<Sigma>1" by auto
    from s2(3) n2 have d2_sub: "{s2} \<subseteq> dom \<Sigma>2' - dom \<Sigma>2" by auto
    from F1_enlarge_rv[OF _ d1_sub] F4_proj_rv[of s1] s1(2)
    have ro1: "reads_only_val (dom \<Sigma>1' - dom \<Sigma>1) v1" by simp
    from F1_enlarge_rv[OF _ d2_sub] F4_proj_rv[of s2] s2(2)
    have ro2: "reads_only_val (dom \<Sigma>2' - dom \<Sigma>2) v2" by simp
    from val_rv_law_proj_inst[OF wfT1 n1 elaw] val_rv_law_proj_inst[OF wfT2 n2 elaw] s1(2,3) s2(2,3)
    have vlaw_eq: "val_rv_law \<Sigma>1' v1 = val_rv_law \<Sigma>2' v2" by simp
    from s1(2) s2(2) have shv: "shape_val v1 = shape_val v2" by simp
    from A2_new_instances[OF wf1 wf2 eq nmem wfT1' wfT2' ext1 ext2 shv wf_v1 wf_v2 ro1 ro2 vlaw_eq]
         ext1 ext2
    show "(\<eta>1(\<zeta> \<mapsto> id v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> id v2), \<Sigma>2') \<and>
          wf_state (\<eta>1(\<zeta> \<mapsto> id v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> id v2)) \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
  qed
next
  case (EOp bop e1 e2)
  show ?case
  proof (intro allI impI, rule abs_ok_I)
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
    from ex_fresh_vname[of "dom \<eta>1 \<union> expr_names e2"] fin1 obtain \<zeta>1 where
      z1_n: "\<zeta>1 \<notin> dom \<eta>1" and z1_e2: "\<zeta>1 \<notin> expr_names e2" by auto
    from EOp.IH(1)[rule_format, OF wf1 wf2 eq]
    have ih1: "abs_ok (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e1) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2" .
    show "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 (EOp bop e1 e2) = Some (v1, \<Sigma>1')) \<longleftrightarrow>
          (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 (EOp bop e1 e2) = Some (v2, \<Sigma>2'))"
    proof (cases "denote_e \<eta>1 \<Sigma>1 e1")
      case None
      with ih1 have "denote_e \<eta>2 \<Sigma>2 e1 = None" unfolding abs_ok_def by (cases "denote_e \<eta>2 \<Sigma>2 e1") auto
      with None show ?thesis by simp
    next
      case (Some p1)
      then obtain v11 \<Sigma>1a where d11: "denote_e \<eta>1 \<Sigma>1 e1 = Some (v11, \<Sigma>1a)" by (cases p1) auto
      with ih1 obtain v12 \<Sigma>2a where d12: "denote_e \<eta>2 \<Sigma>2 e1 = Some (v12, \<Sigma>2a)" unfolding abs_ok_def by blast
      from ih1 d11 d12 z1_n have eq1: "(\<eta>1(\<zeta>1 \<mapsto> v11), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> v12), \<Sigma>2a)"
        and wfa1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> v11)) \<Sigma>1a" and wfa2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> v12)) \<Sigma>2a"
        unfolding abs_ok_def by auto
      have ag1: "denote_e (\<eta>1(\<zeta>1 \<mapsto> v11)) \<Sigma>1a e2 = denote_e \<eta>1 \<Sigma>1a e2"
        using z1_e2 by (intro denote_e_names_agree) auto
      have ag2: "denote_e (\<eta>2(\<zeta>1 \<mapsto> v12)) \<Sigma>2a e2 = denote_e \<eta>2 \<Sigma>2a e2"
        using z1_e2 by (intro denote_e_names_agree) auto
      from EOp.IH(2)[rule_format, OF wfa1 wfa2 eq1]
      have ih2: "abs_ok (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e2) id (\<eta>1(\<zeta>1 \<mapsto> v11)) \<Sigma>1a (\<eta>2(\<zeta>1 \<mapsto> v12)) \<Sigma>2a" .
      show ?thesis
      proof (cases "denote_e \<eta>1 \<Sigma>1a e2")
        case None
        with ih2 ag1 ag2 have "denote_e \<eta>2 \<Sigma>2a e2 = None" unfolding abs_ok_def by (cases "denote_e \<eta>2 \<Sigma>2a e2") auto
        with d11 d12 None show ?thesis by simp
      next
        case (Some p2)
        then obtain v21 \<Sigma>1' where d21: "denote_e \<eta>1 \<Sigma>1a e2 = Some (v21, \<Sigma>1')" by (cases p2) auto
        from ih2 ag1 ag2 d21 obtain v22 \<Sigma>2' where d22: "denote_e \<eta>2 \<Sigma>2a e2 = Some (v22, \<Sigma>2')"
          unfolding abs_ok_def by auto
        from ex_fresh_vname[of "{\<zeta>1} \<union> dom \<eta>1"] fin1 obtain \<zeta>2 where z2_n: "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> v11))" by auto
        from ih2 ag1 ag2 d21 d22 z2_n
        have eq2: "(\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22), \<Sigma>2')"
          and wfb1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21)) \<Sigma>1'"
          and wfb2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22)) \<Sigma>2'" unfolding abs_ok_def by auto
        from ex_fresh_vname[of "{\<zeta>1, \<zeta>2} \<union> dom \<eta>1"] fin1 obtain \<zeta>3 where z3_n: "\<zeta>3 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21))" by auto
        have h11: "(\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21)) \<zeta>1 = Some v11" and h12: "(\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22)) \<zeta>1 = Some v12"
          using z2_n by auto
        have h21: "(\<eta>1(\<zeta>1 \<mapsto> v11, \<zeta>2 \<mapsto> v21)) \<zeta>2 = Some v21" and h22: "(\<eta>2(\<zeta>1 \<mapsto> v12, \<zeta>2 \<mapsto> v22)) \<zeta>2 = Some v22"
          by simp_all
        from A3_op_val_computing(1)[OF wfb1 wfb2 eq2 h11 h12 h21 h22 z3_n, of bop]
             d11 d12 d21 d22 show ?thesis by auto
      qed
    qed
  next
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>
    assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
      and d1: "denote_e \<eta>1 \<Sigma>1 (EOp bop e1 e2) = Some (v1, \<Sigma>1')"
      and d2: "denote_e \<eta>2 \<Sigma>2 (EOp bop e1 e2) = Some (v2, \<Sigma>2')"
      and nmem: "\<zeta> \<notin> dom \<eta>1"
    from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
    from eq have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
    from d1 obtain v11 \<Sigma>1a v21 where
      d11: "denote_e \<eta>1 \<Sigma>1 e1 = Some (v11, \<Sigma>1a)" and
      d21: "denote_e \<eta>1 \<Sigma>1a e2 = Some (v21, \<Sigma>1')" and
      op1: "op_val v11 bop v21 = Some v1"
      by (cases "denote_e \<eta>1 \<Sigma>1 e1"; cases "denote_e \<eta>1 (snd (the (denote_e \<eta>1 \<Sigma>1 e1))) e2")
         (auto split: option.split_asm)
    from d2 obtain v12 \<Sigma>2a v22 where
      d12: "denote_e \<eta>2 \<Sigma>2 e1 = Some (v12, \<Sigma>2a)" and
      d22: "denote_e \<eta>2 \<Sigma>2a e2 = Some (v22, \<Sigma>2')" and
      op2: "op_val v12 bop v22 = Some v2"
      by (cases "denote_e \<eta>2 \<Sigma>2 e1"; cases "denote_e \<eta>2 (snd (the (denote_e \<eta>2 \<Sigma>2 e1))) e2")
         (auto split: option.split_asm)
    from ex_fresh_vname[of "{\<zeta>} \<union> expr_names e2 \<union> dom \<eta>1"] fin1 obtain \<zeta>1' where
      z1'n: "\<zeta>1' \<notin> dom \<eta>1" and z1'ne: "\<zeta>1' \<noteq> \<zeta>" and z1'e2: "\<zeta>1' \<notin> expr_names e2" by auto
    from EOp.IH(1)[rule_format, OF wf1 wf2 eq] d11 d12 z1'n
    have eq1: "(\<eta>1(\<zeta>1' \<mapsto> v11), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1' \<mapsto> v12), \<Sigma>2a)"
      and wfa1: "wf_state (\<eta>1(\<zeta>1' \<mapsto> v11)) \<Sigma>1a" and wfa2: "wf_state (\<eta>2(\<zeta>1' \<mapsto> v12)) \<Sigma>2a"
      and ext1a: "\<Sigma>1 \<sqsubseteq> \<Sigma>1a" and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" unfolding abs_ok_def by auto
    have ag1: "denote_e (\<eta>1(\<zeta>1' \<mapsto> v11)) \<Sigma>1a e2 = denote_e \<eta>1 \<Sigma>1a e2"
      using z1'e2 by (intro denote_e_names_agree) auto
    have ag2: "denote_e (\<eta>2(\<zeta>1' \<mapsto> v12)) \<Sigma>2a e2 = denote_e \<eta>2 \<Sigma>2a e2"
      using z1'e2 by (intro denote_e_names_agree) auto
    from ex_fresh_vname[of "{\<zeta>, \<zeta>1'} \<union> dom \<eta>1"] fin1 obtain \<zeta>2' where
      z2'n: "\<zeta>2' \<notin> dom (\<eta>1(\<zeta>1' \<mapsto> v11))" and z2'ne: "\<zeta>2' \<noteq> \<zeta>" and z2'1: "\<zeta>2' \<noteq> \<zeta>1'" by auto
    from EOp.IH(2)[rule_format, OF wfa1 wfa2 eq1] ag1 ag2 d21 d22 z2'n
    have eq2: "(\<eta>1(\<zeta>1' \<mapsto> v11, \<zeta>2' \<mapsto> v21), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1' \<mapsto> v12, \<zeta>2' \<mapsto> v22), \<Sigma>2')"
      and wfb1: "wf_state (\<eta>1(\<zeta>1' \<mapsto> v11, \<zeta>2' \<mapsto> v21)) \<Sigma>1'"
      and wfb2: "wf_state (\<eta>2(\<zeta>1' \<mapsto> v12, \<zeta>2' \<mapsto> v22)) \<Sigma>2'"
      and ext1b: "\<Sigma>1a \<sqsubseteq> \<Sigma>1'" and ext2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2'" unfolding abs_ok_def by auto
    from nmem z1'ne z2'ne have z_n: "\<zeta> \<notin> dom (\<eta>1(\<zeta>1' \<mapsto> v11, \<zeta>2' \<mapsto> v21))" by simp
    have h11: "(\<eta>1(\<zeta>1' \<mapsto> v11, \<zeta>2' \<mapsto> v21)) \<zeta>1' = Some v11"
      and h12: "(\<eta>2(\<zeta>1' \<mapsto> v12, \<zeta>2' \<mapsto> v22)) \<zeta>1' = Some v12" using z2'1 by auto
    have h21: "(\<eta>1(\<zeta>1' \<mapsto> v11, \<zeta>2' \<mapsto> v21)) \<zeta>2' = Some v21"
      and h22: "(\<eta>2(\<zeta>1' \<mapsto> v12, \<zeta>2' \<mapsto> v22)) \<zeta>2' = Some v22" by simp_all
    from A3_op_val_computing(2)[OF wfb1 wfb2 eq2 h11 h12 h21 h22 z_n op1 op2]
    have eq3: "(\<eta>1(\<zeta>1' \<mapsto> v11, \<zeta>2' \<mapsto> v21, \<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1' \<mapsto> v12, \<zeta>2' \<mapsto> v22, \<zeta> \<mapsto> v2), \<Sigma>2')"
      and wfc1: "wf_state (\<eta>1(\<zeta>1' \<mapsto> v11, \<zeta>2' \<mapsto> v21, \<zeta> \<mapsto> v1)) \<Sigma>1'"
      and wfc2: "wf_state (\<eta>2(\<zeta>1' \<mapsto> v12, \<zeta>2' \<mapsto> v22, \<zeta> \<mapsto> v2)) \<Sigma>2'" by (auto simp: fun_upd_def)
    from A2_forgetting[OF wfc1 wfc2 eq3, of \<zeta>2']
    have eq4: "((\<eta>1(\<zeta>1' \<mapsto> v11, \<zeta>2' \<mapsto> v21, \<zeta> \<mapsto> v1))(\<zeta>2' := None), \<Sigma>1') \<approx>
               ((\<eta>2(\<zeta>1' \<mapsto> v12, \<zeta>2' \<mapsto> v22, \<zeta> \<mapsto> v2))(\<zeta>2' := None), \<Sigma>2')"
      and wfd1: "wf_state ((\<eta>1(\<zeta>1' \<mapsto> v11, \<zeta>2' \<mapsto> v21, \<zeta> \<mapsto> v1))(\<zeta>2' := None)) \<Sigma>1'"
      and wfd2: "wf_state ((\<eta>2(\<zeta>1' \<mapsto> v12, \<zeta>2' \<mapsto> v22, \<zeta> \<mapsto> v2))(\<zeta>2' := None)) \<Sigma>2'" by blast+
    have n1': "\<eta>1 \<zeta>1' = None" "\<eta>1 \<zeta>2' = None" using z1'n z2'n by (auto simp: domIff)
    have n2': "\<eta>2 \<zeta>1' = None" "\<eta>2 \<zeta>2' = None" using n1' sh_eq_dom[OF sh_eq] by (auto simp: domIff)
    have e_upd1: "((\<eta>1(\<zeta>1' \<mapsto> v11, \<zeta>2' \<mapsto> v21, \<zeta> \<mapsto> v1))(\<zeta>2' := None, \<zeta>1' := None)) = \<eta>1(\<zeta> \<mapsto> v1)"
      using n1' z1'ne z2'ne z2'1 by (intro HOL.ext) (auto simp: fun_upd_def)
    have e_upd2: "((\<eta>2(\<zeta>1' \<mapsto> v12, \<zeta>2' \<mapsto> v22, \<zeta> \<mapsto> v2))(\<zeta>2' := None, \<zeta>1' := None)) = \<eta>2(\<zeta> \<mapsto> v2)"
      using n2' z1'ne z2'ne z2'1 by (intro HOL.ext) (auto simp: fun_upd_def)
    from A2_forgetting[OF wfd1 wfd2 eq4, of \<zeta>1', unfolded e_upd1 e_upd2]
    have eq5: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2')"
      and wfe1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1'" and wfe2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'" by blast+
    from eq5 wfe1 wfe2 table_ext_trans[OF ext1a ext1b] table_ext_trans[OF ext2a ext2b]
    show "(\<eta>1(\<zeta> \<mapsto> id v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> id v2), \<Sigma>2') \<and>
          wf_state (\<eta>1(\<zeta> \<mapsto> id v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> id v2)) \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
  qed
next
  case (EVec es)
  have list_ok:
    "es \<noteq> [] \<Longrightarrow> (\<forall>e \<in> set es. \<forall>\<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2. wf_state \<eta>1 \<Sigma>1 \<longrightarrow> wf_state \<eta>2 \<Sigma>2 \<longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<longrightarrow>
       abs_ok (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2) \<Longrightarrow>
     (\<forall>\<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2. wf_state \<eta>1 \<Sigma>1 \<longrightarrow> wf_state \<eta>2 \<Sigma>2 \<longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<longrightarrow>
       abs_ok (\<lambda>\<eta> \<Sigma>. denote_e_list \<eta> \<Sigma> es) VVec \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2)"
  proof (induction es)
    case Nil thus ?case by simp
  next
    case (Cons e es')
    show ?case
    proof (cases "es' = []")
      case True
      show ?thesis
      proof (intro allI impI, rule abs_ok_I)
        fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
        from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
        from Cons.prems(2) wf1 wf2 eq have ih_e: "abs_ok (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2" by (auto simp: id_def)
        from ex_fresh_vname[of "dom \<eta>1"] fin1 obtain \<zeta>0 where z0: "\<zeta>0 \<notin> dom \<eta>1" by blast
        show "(\<exists>as1 \<Sigma>1'. denote_e_list \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')) \<longleftrightarrow>
              (\<exists>as2 \<Sigma>2'. denote_e_list \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2'))"
        proof (cases "denote_e \<eta>1 \<Sigma>1 e")
          case None
          with ih_e have "denote_e \<eta>2 \<Sigma>2 e = None" unfolding abs_ok_def by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
          with None True show ?thesis by simp
        next
          case (Some p1)
          then obtain v1 \<Sigma>1' where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1')" by (cases p1) auto
          with ih_e obtain v2 \<Sigma>2' where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2')" unfolding abs_ok_def by blast
          from ih_e d1 d2 z0 have "(\<eta>1(\<zeta>0 \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta>0 \<mapsto> v2), \<Sigma>2')" unfolding abs_ok_def by auto
          then have "sh (\<eta>1(\<zeta>0 \<mapsto> v1)) \<zeta>0 = sh (\<eta>2(\<zeta>0 \<mapsto> v2)) \<zeta>0" by (simp add: obs_equiv_def obs_def)
          then have "shape_val v1 = shape_val v2" by (simp add: sh_def)
          then have "(\<exists>a1. v1 = VScalar a1) \<longleftrightarrow> (\<exists>a2. v2 = VScalar a2)" by (cases v1; cases v2) simp_all
          with d1 d2 True show ?thesis by (cases v1; cases v2) simp_all
        qed
      next
        fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 as1 \<Sigma>1' as2 \<Sigma>2' \<zeta>
        assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
          and dl1: "denote_e_list \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')"
          and dl2: "denote_e_list \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2')"
          and nmem: "\<zeta> \<notin> dom \<eta>1"
        from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
        from Cons.prems(2) wf1 wf2 eq have ih_e: "abs_ok (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2" by (auto simp: id_def)
        from dl1 dl2 True obtain a1 a2 where
          d1: "denote_e \<eta>1 \<Sigma>1 e = Some (VScalar a1, \<Sigma>1')" and as1: "as1 = [a1]" and
          d2: "denote_e \<eta>2 \<Sigma>2 e = Some (VScalar a2, \<Sigma>2')" and as2: "as2 = [a2]"
          by (cases "denote_e \<eta>1 \<Sigma>1 e"; cases "denote_e \<eta>2 \<Sigma>2 e")
             (auto split: option.split_asm prod.split_asm val.split_asm)
        from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom \<eta>1" and z1ne: "\<zeta>1 \<noteq> \<zeta>" by auto
        from ih_e d1 d2 z1n have eq1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar a2), \<Sigma>2')"
          and wfa1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1'"
          and wfa2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2)) \<Sigma>2'"
          and ext1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ext2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" unfolding abs_ok_def by auto
        from eq1 have sh1: "sh (\<eta>1(\<zeta>1 \<mapsto> VScalar a1)) = sh (\<eta>2(\<zeta>1 \<mapsto> VScalar a2))" by (simp add: obs_equiv_def obs_def)
        from fun_cong[OF sh1, of \<zeta>1] have sha: "shape_scalar a1 = shape_scalar a2" by (simp add: sh_def)
        from nmem z1ne have z_n1: "\<zeta> \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar a1))" by simp
        let ?h = "\<lambda>_ y. y (\<zeta>1, 0)"
        have h_ok: "\<forall>j \<in> val_rv_pos (VVec [a1]). ?h j \<in> measurable (PiM (rv_pos (\<eta>1(\<zeta>1 \<mapsto> VScalar a1))) (\<lambda>_. real_err_M)) real_err_M \<and>
            (\<forall>\<omega>. at_val (val_at_pos (VVec [a1]) j) \<omega> = ?h j (env_rv_tuple (\<eta>1(\<zeta>1 \<mapsto> VScalar a1)) \<omega>)) \<and>
            (\<forall>\<omega>. at_val (val_at_pos (VVec [a2]) j) \<omega> = ?h j (env_rv_tuple (\<eta>2(\<zeta>1 \<mapsto> VScalar a2)) \<omega>))"
        proof (intro ballI conjI allI)
          fix j assume hj: "j \<in> val_rv_pos (VVec [a1])"
          then have j0: "j = 0" and ns1: "\<not> is_sreal a1" by auto
          from shape_scalar_eq_is_sreal[OF sha] ns1 have ns2: "\<not> is_sreal a2" by simp
          from ns1 obtain X1 where a1_eq: "a1 = SRV X1" by (cases a1) auto
          from ns2 obtain X2 where a2_eq: "a2 = SRV X2" by (cases a2) auto
          have q1: "(\<zeta>1, 0) \<in> rv_pos (\<eta>1(\<zeta>1 \<mapsto> VScalar a1))" using a1_eq by (simp add: rv_pos_def)
          have q2: "(\<zeta>1, 0) \<in> rv_pos (\<eta>2(\<zeta>1 \<mapsto> VScalar a2))" using a2_eq by (simp add: rv_pos_def)
          show "?h j \<in> measurable (PiM (rv_pos (\<eta>1(\<zeta>1 \<mapsto> VScalar a1))) (\<lambda>_. real_err_M)) real_err_M"
            by (rule measurable_component_singleton[OF q1])
          fix \<omega>
          show "at_val (val_at_pos (VVec [a1]) j) \<omega> = ?h j (env_rv_tuple (\<eta>1(\<zeta>1 \<mapsto> VScalar a1)) \<omega>)"
            using j0 q1 by (simp add: env_rv_tuple_def)
          show "at_val (val_at_pos (VVec [a2]) j) \<omega> = ?h j (env_rv_tuple (\<eta>2(\<zeta>1 \<mapsto> VScalar a2)) \<omega>)"
            using j0 q2 by (simp add: env_rv_tuple_def)
        qed
        have shv: "shape_val (VVec [a1]) = shape_val (VVec [a2])" using sha by simp
        from A2_computing[OF wfa1 wfa2 eq1 z_n1 shv _ h_ok]
        have eq2: "((\<eta>1(\<zeta>1 \<mapsto> VScalar a1))(\<zeta> \<mapsto> VVec [a1]), \<Sigma>1') \<approx>
                   ((\<eta>2(\<zeta>1 \<mapsto> VScalar a2))(\<zeta> \<mapsto> VVec [a2]), \<Sigma>2')"
          and wfb1: "wf_state ((\<eta>1(\<zeta>1 \<mapsto> VScalar a1))(\<zeta> \<mapsto> VVec [a1])) \<Sigma>1'"
          and wfb2: "wf_state ((\<eta>2(\<zeta>1 \<mapsto> VScalar a2))(\<zeta> \<mapsto> VVec [a2])) \<Sigma>2'" by auto
        from eq have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
        from sh_eq_dom[OF sh_eq] z1n have z1n2: "\<zeta>1 \<notin> dom \<eta>2" by auto
        have n1': "\<eta>1 \<zeta>1 = None" and n2': "\<eta>2 \<zeta>1 = None" using z1n z1n2 by (auto simp: domIff)
        have e_upd1: "(((\<eta>1(\<zeta>1 \<mapsto> VScalar a1))(\<zeta> \<mapsto> VVec [a1]))(\<zeta>1 := None)) = \<eta>1(\<zeta> \<mapsto> VVec [a1])"
          using n1' z1ne by (intro HOL.ext) (auto simp: fun_upd_def)
        have e_upd2: "(((\<eta>2(\<zeta>1 \<mapsto> VScalar a2))(\<zeta> \<mapsto> VVec [a2]))(\<zeta>1 := None)) = \<eta>2(\<zeta> \<mapsto> VVec [a2])"
          using n2' z1ne by (intro HOL.ext) (auto simp: fun_upd_def)
        from A2_forgetting[OF wfb1 wfb2 eq2, of \<zeta>1, unfolded e_upd1 e_upd2] as1 as2 ext1 ext2
        show "(\<eta>1(\<zeta> \<mapsto> VVec as1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec as2), \<Sigma>2') \<and>
              wf_state (\<eta>1(\<zeta> \<mapsto> VVec as1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> VVec as2)) \<Sigma>2' \<and>
              \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
      qed
    next
      case False
      from Cons.IH[OF False] Cons.prems(2) have ih_es:
        "\<forall>\<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2. wf_state \<eta>1 \<Sigma>1 \<longrightarrow> wf_state \<eta>2 \<Sigma>2 \<longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<longrightarrow>
           abs_ok (\<lambda>\<eta> \<Sigma>. denote_e_list \<eta> \<Sigma> es') VVec \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2" by simp
      show ?thesis
      proof (intro allI impI, rule abs_ok_I)
        fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
        from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
        from Cons.prems(2) wf1 wf2 eq have ih_e: "abs_ok (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2" by (auto simp: id_def)
        have fin_nes: "finite (\<Union>x\<in>set es'. expr_names x)" by simp
        from ex_fresh_vname[of "dom \<eta>1 \<union> (\<Union>x\<in>set es'. expr_names x)"] fin1 fin_nes
        obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom \<eta>1" and z1es: "\<forall>x\<in>set es'. \<zeta>1 \<notin> expr_names x" by auto
        show "(\<exists>as1 \<Sigma>1'. denote_e_list \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')) \<longleftrightarrow>
              (\<exists>as2 \<Sigma>2'. denote_e_list \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2'))"
        proof (cases "denote_e \<eta>1 \<Sigma>1 e")
          case None
          with ih_e have "denote_e \<eta>2 \<Sigma>2 e = None" unfolding abs_ok_def by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
          with None show ?thesis by simp
        next
          case (Some p1)
          then obtain v1 \<Sigma>1a where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1a)" by (cases p1) auto
          with ih_e obtain v2 \<Sigma>2a where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2a)" unfolding abs_ok_def by blast
          from ih_e d1 d2 z1n have eq1: "(\<eta>1(\<zeta>1 \<mapsto> v1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> v2), \<Sigma>2a)"
            and wfa1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> v1)) \<Sigma>1a" and wfa2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> v2)) \<Sigma>2a"
            unfolding abs_ok_def by auto
          from eq1 have "sh (\<eta>1(\<zeta>1 \<mapsto> v1)) \<zeta>1 = sh (\<eta>2(\<zeta>1 \<mapsto> v2)) \<zeta>1" by (simp add: obs_equiv_def obs_def)
          then have shv: "shape_val v1 = shape_val v2" by (simp add: sh_def)
          have ag1: "denote_e_list (\<eta>1(\<zeta>1 \<mapsto> v1)) \<Sigma>1a es' = denote_e_list \<eta>1 \<Sigma>1a es'"
            using z1es by (intro denote_e_list_names_agree) auto
          have ag2: "denote_e_list (\<eta>2(\<zeta>1 \<mapsto> v2)) \<Sigma>2a es' = denote_e_list \<eta>2 \<Sigma>2a es'"
            using z1es by (intro denote_e_list_names_agree) auto
          from ih_es[rule_format, OF wfa1 wfa2 eq1] ag1 ag2
          have "(\<exists>as1 \<Sigma>1'. denote_e_list \<eta>1 \<Sigma>1a es' = Some (as1, \<Sigma>1')) \<longleftrightarrow>
                (\<exists>as2 \<Sigma>2'. denote_e_list \<eta>2 \<Sigma>2a es' = Some (as2, \<Sigma>2'))" unfolding abs_ok_def by simp
          with d1 d2 shv show ?thesis by (cases v1; cases v2) (auto split: option.split prod.split)
        qed
      next
        fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 as1 \<Sigma>1' as2 \<Sigma>2' \<zeta>
        assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
          and dl1: "denote_e_list \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')"
          and dl2: "denote_e_list \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2')"
          and nmem: "\<zeta> \<notin> dom \<eta>1"
        from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
        from Cons.prems(2) wf1 wf2 eq have ih_e: "abs_ok (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2" by (auto simp: id_def)
        have fin_nes: "finite (\<Union>x\<in>set es'. expr_names x)" by simp
        from dl1 obtain a1 \<Sigma>1a as1' where
          d1: "denote_e \<eta>1 \<Sigma>1 e = Some (VScalar a1, \<Sigma>1a)" and
          ds1: "denote_e_list \<eta>1 \<Sigma>1a es' = Some (as1', \<Sigma>1')" and as1: "as1 = a1 # as1'"
          by (cases "denote_e \<eta>1 \<Sigma>1 e"; cases "denote_e_list \<eta>1 (snd (the (denote_e \<eta>1 \<Sigma>1 e))) es'")
             (auto split: option.split_asm prod.split_asm val.split_asm)
        from dl2 obtain a2 \<Sigma>2a as2' where
          d2: "denote_e \<eta>2 \<Sigma>2 e = Some (VScalar a2, \<Sigma>2a)" and
          ds2: "denote_e_list \<eta>2 \<Sigma>2a es' = Some (as2', \<Sigma>2')" and as2: "as2 = a2 # as2'"
          by (cases "denote_e \<eta>2 \<Sigma>2 e"; cases "denote_e_list \<eta>2 (snd (the (denote_e \<eta>2 \<Sigma>2 e))) es'")
             (auto split: option.split_asm prod.split_asm val.split_asm)
        from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1 \<union> (\<Union>x\<in>set es'. expr_names x)"] fin1 fin_nes
        obtain \<zeta>1' where z1'n: "\<zeta>1' \<notin> dom \<eta>1" and z1'ne: "\<zeta>1' \<noteq> \<zeta>" and z1'es: "\<forall>x\<in>set es'. \<zeta>1' \<notin> expr_names x" by auto
        from ih_e d1 d2 z1'n
        have eq1: "(\<eta>1(\<zeta>1' \<mapsto> VScalar a1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1' \<mapsto> VScalar a2), \<Sigma>2a)"
          and wfa1: "wf_state (\<eta>1(\<zeta>1' \<mapsto> VScalar a1)) \<Sigma>1a"
          and wfa2: "wf_state (\<eta>2(\<zeta>1' \<mapsto> VScalar a2)) \<Sigma>2a"
          and ext1a: "\<Sigma>1 \<sqsubseteq> \<Sigma>1a" and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" unfolding abs_ok_def by auto
        have ag1: "denote_e_list (\<eta>1(\<zeta>1' \<mapsto> VScalar a1)) \<Sigma>1a es' = denote_e_list \<eta>1 \<Sigma>1a es'"
          using z1'es by (intro denote_e_list_names_agree) auto
        have ag2: "denote_e_list (\<eta>2(\<zeta>1' \<mapsto> VScalar a2)) \<Sigma>2a es' = denote_e_list \<eta>2 \<Sigma>2a es'"
          using z1'es by (intro denote_e_list_names_agree) auto
        from ex_fresh_vname[of "{\<zeta>, \<zeta>1'} \<union> dom \<eta>1"] fin1 obtain \<zeta>2' where
          z2'n: "\<zeta>2' \<notin> dom (\<eta>1(\<zeta>1' \<mapsto> VScalar a1))" and z2'ne: "\<zeta>2' \<noteq> \<zeta>" and z2'1: "\<zeta>2' \<noteq> \<zeta>1'" by auto
        from ih_es[rule_format, OF wfa1 wfa2 eq1] ag1 ag2 ds1 ds2 z2'n
        have eq2: "(\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2'), \<Sigma>2')"
          and wfb1: "wf_state (\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1')) \<Sigma>1'"
          and wfb2: "wf_state (\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2')) \<Sigma>2'"
          and ext1b: "\<Sigma>1a \<sqsubseteq> \<Sigma>1'" and ext2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2'" unfolding abs_ok_def by auto
        from eq2 have sh2: "sh (\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1')) = sh (\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2'))"
          by (simp add: obs_equiv_def obs_def)
        from fun_cong[OF sh2, of \<zeta>1'] z2'1 have sha: "shape_scalar a1 = shape_scalar a2" by (simp add: sh_def)
        from fun_cong[OF sh2, of \<zeta>2'] have shas: "shape_val (VVec as1') = shape_val (VVec as2')" by (simp add: sh_def)
        have shv: "shape_val (VVec as1) = shape_val (VVec as2)" using sha shas as1 as2 by simp
        from nmem z1'ne z2'ne have z_n2: "\<zeta> \<notin> dom (\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))" by simp
        let ?h = "\<lambda>j y. if j = 0 then y (\<zeta>1', 0) else y (\<zeta>2', j - 1)"
        have h_ok: "\<forall>j \<in> val_rv_pos (VVec as1).
            ?h j \<in> measurable (PiM (rv_pos (\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))) (\<lambda>_. real_err_M)) real_err_M \<and>
            (\<forall>\<omega>. at_val (val_at_pos (VVec as1) j) \<omega> = ?h j (env_rv_tuple (\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1')) \<omega>)) \<and>
            (\<forall>\<omega>. at_val (val_at_pos (VVec as2) j) \<omega> = ?h j (env_rv_tuple (\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2')) \<omega>))"
        proof (intro ballI conjI allI)
          fix j assume hj: "j \<in> val_rv_pos (VVec as1)"
          from shape_val_eq_val_rv_pos[OF shv] hj have hj2: "j \<in> val_rv_pos (VVec as2)" by simp
          show "?h j \<in> measurable (PiM (rv_pos (\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))) (\<lambda>_. real_err_M)) real_err_M"
          proof (cases "j = 0")
            case True
            with hj as1 have "\<not> is_sreal a1" by simp
            then have q1: "(\<zeta>1', 0) \<in> rv_pos (\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))"
              using z2'1 by (cases a1) (auto simp: rv_pos_def)
            with True show ?thesis by (simp add: measurable_component_singleton)
          next
            case False
            with hj as1 have "j - 1 < length as1'" "\<not> is_sreal (as1' ! (j - 1))" by auto
            then have q1: "(\<zeta>2', j - 1) \<in> rv_pos (\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))"
              by (auto simp: rv_pos_def)
            with False show ?thesis by (simp add: measurable_component_singleton)
          qed
          fix \<omega>
          show "at_val (val_at_pos (VVec as1) j) \<omega> = ?h j (env_rv_tuple (\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1')) \<omega>)"
          proof (cases "j = 0")
            case True
            with hj as1 have "\<not> is_sreal a1" by simp
            then have q1: "(\<zeta>1', 0) \<in> rv_pos (\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))"
              using z2'1 by (cases a1) (auto simp: rv_pos_def)
            with True as1 z2'1 show ?thesis by (simp add: env_rv_tuple_def)
          next
            case False
            with hj as1 have "j - 1 < length as1'" "\<not> is_sreal (as1' ! (j - 1))" by auto
            then have q1: "(\<zeta>2', j - 1) \<in> rv_pos (\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))"
              by (auto simp: rv_pos_def)
            with False as1 show ?thesis by (simp add: env_rv_tuple_def)
          qed
          show "at_val (val_at_pos (VVec as2) j) \<omega> = ?h j (env_rv_tuple (\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2')) \<omega>)"
          proof (cases "j = 0")
            case True
            with hj2 as2 have "\<not> is_sreal a2" by simp
            then have q2: "(\<zeta>1', 0) \<in> rv_pos (\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2'))"
              using z2'1 by (cases a2) (auto simp: rv_pos_def)
            with True as2 z2'1 show ?thesis by (simp add: env_rv_tuple_def)
          next
            case False
            with hj2 as2 have "j - 1 < length as2'" "\<not> is_sreal (as2' ! (j - 1))" by auto
            then have q2: "(\<zeta>2', j - 1) \<in> rv_pos (\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2'))"
              by (auto simp: rv_pos_def)
            with False as2 show ?thesis by (simp add: env_rv_tuple_def)
          qed
        qed
        from as1 have nev: "VVec as1 \<noteq> VVec []" by simp
        from A2_computing[OF wfb1 wfb2 eq2 z_n2 shv nev h_ok]
        have eq3: "((\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))(\<zeta> \<mapsto> VVec as1), \<Sigma>1') \<approx>
                   ((\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2'))(\<zeta> \<mapsto> VVec as2), \<Sigma>2')"
          and wfc1: "wf_state ((\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))(\<zeta> \<mapsto> VVec as1)) \<Sigma>1'"
          and wfc2: "wf_state ((\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2'))(\<zeta> \<mapsto> VVec as2)) \<Sigma>2'" by blast+
        from eq have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
        from sh_eq_dom[OF sh_eq] z1'n z2'n have z1'n2: "\<zeta>1' \<notin> dom \<eta>2" and z2'n2: "\<zeta>2' \<notin> dom \<eta>2" by auto
        from A2_forgetting[OF wfc1 wfc2 eq3, of \<zeta>2']
        have eq4: "(((\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))(\<zeta> \<mapsto> VVec as1))(\<zeta>2' := None), \<Sigma>1') \<approx>
                   (((\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2'))(\<zeta> \<mapsto> VVec as2))(\<zeta>2' := None), \<Sigma>2')"
          and wfd1: "wf_state (((\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))(\<zeta> \<mapsto> VVec as1))(\<zeta>2' := None)) \<Sigma>1'"
          and wfd2: "wf_state (((\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2'))(\<zeta> \<mapsto> VVec as2))(\<zeta>2' := None)) \<Sigma>2'" by blast+
        have n1': "\<eta>1 \<zeta>1' = None" "\<eta>1 \<zeta>2' = None" using z1'n z2'n by (auto simp: domIff)
        have n2': "\<eta>2 \<zeta>1' = None" "\<eta>2 \<zeta>2' = None" using z1'n2 z2'n2 by (auto simp: domIff)
        have e_upd1: "(((\<eta>1(\<zeta>1' \<mapsto> VScalar a1, \<zeta>2' \<mapsto> VVec as1'))(\<zeta> \<mapsto> VVec as1))(\<zeta>2' := None, \<zeta>1' := None)) =
                      \<eta>1(\<zeta> \<mapsto> VVec as1)"
          using n1' z1'ne z2'ne z2'1 by (intro HOL.ext) (auto simp: fun_upd_def)
        have e_upd2: "(((\<eta>2(\<zeta>1' \<mapsto> VScalar a2, \<zeta>2' \<mapsto> VVec as2'))(\<zeta> \<mapsto> VVec as2))(\<zeta>2' := None, \<zeta>1' := None)) =
                      \<eta>2(\<zeta> \<mapsto> VVec as2)"
          using n2' z1'ne z2'ne z2'1 by (intro HOL.ext) (auto simp: fun_upd_def)
        from A2_forgetting[OF wfd1 wfd2 eq4, of \<zeta>1', unfolded e_upd1 e_upd2]
             table_ext_trans[OF ext1a ext1b] table_ext_trans[OF ext2a ext2b]
        show "(\<eta>1(\<zeta> \<mapsto> VVec as1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec as2), \<Sigma>2') \<and>
              wf_state (\<eta>1(\<zeta> \<mapsto> VVec as1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> VVec as2)) \<Sigma>2' \<and>
              \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
      qed
    qed
  qed
  have ih_all: "\<forall>e \<in> set es. \<forall>\<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2. wf_state \<eta>1 \<Sigma>1 \<longrightarrow> wf_state \<eta>2 \<Sigma>2 \<longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<longrightarrow>
     abs_ok (\<lambda>\<eta> \<Sigma>. denote_e \<eta> \<Sigma> e) id \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2"
    using EVec.IH by (auto simp: id_def)
  show ?case
  proof (intro allI impI, rule abs_ok_I)
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    show "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 (EVec es) = Some (v1, \<Sigma>1')) \<longleftrightarrow>
          (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 (EVec es) = Some (v2, \<Sigma>2'))"
    proof (cases "es = []")
      case True thus ?thesis by simp
    next
      case False
      from list_ok[OF False ih_all, rule_format, OF wf1 wf2 eq] False show ?thesis
        by (cases "denote_e_list \<eta>1 \<Sigma>1 es"; cases "denote_e_list \<eta>2 \<Sigma>2 es") (auto simp: abs_ok_def)
    qed
  next
    fix \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 v1 \<Sigma>1' v2 \<Sigma>2' \<zeta>
    assume wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
      and d1: "denote_e \<eta>1 \<Sigma>1 (EVec es) = Some (v1, \<Sigma>1')"
      and d2: "denote_e \<eta>2 \<Sigma>2 (EVec es) = Some (v2, \<Sigma>2')"
      and nmem: "\<zeta> \<notin> dom \<eta>1"
    from d1 d2 obtain as1 as2 where ne: "es \<noteq> []"
      and dl1: "denote_e_list \<eta>1 \<Sigma>1 es = Some (as1, \<Sigma>1')" and v1: "v1 = VVec as1"
      and dl2: "denote_e_list \<eta>2 \<Sigma>2 es = Some (as2, \<Sigma>2')" and v2: "v2 = VVec as2"
      by (auto split: if_splits option.split_asm prod.split_asm)
    from list_ok[OF ne ih_all, rule_format, OF wf1 wf2 eq] dl1 dl2 nmem v1 v2
    show "(\<eta>1(\<zeta> \<mapsto> id v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> id v2), \<Sigma>2') \<and>
          wf_state (\<eta>1(\<zeta> \<mapsto> id v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> id v2)) \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
      unfolding abs_ok_def by auto
  qed
qed

lemma A3_expr_abstraction:
  assumes "wf_state \<eta>1 \<Sigma>1" "wf_state \<eta>2 \<Sigma>2" "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
  shows "(\<exists>v1 \<Sigma>1'. denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1')) \<longleftrightarrow>
         (\<exists>v2 \<Sigma>2'. denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2'))"
    and "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1') \<Longrightarrow> denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2') \<Longrightarrow>
         \<zeta> \<notin> dom \<eta>1 \<Longrightarrow>
         (\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2' \<and>
         \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
  using A3_expr_abstraction_abs[rule_format, OF assms] unfolding abs_ok_def by auto

section \<open>A4: Statement and Program Abstraction\<close>

lemma out_law_eq_of_obs_equiv:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 \<zeta> = Some (VScalar (SRV X1))"
    and h2: "\<eta>2 \<zeta> = Some (VScalar (SRV X2))"
  shows "out_law \<Sigma>1 (SRV X1) = out_law \<Sigma>2 (SRV X2)"
proof -
  from eq have Q_eq: "rv_pos \<eta>1 = rv_pos \<eta>2" and law_eq: "obs_law \<eta>1 \<Sigma>1 = obs_law \<eta>2 \<Sigma>2"
    by (auto simp: obs_equiv_def obs_def dest!: sh_eq_rv_pos)
  from h1 have q1: "(\<zeta>, 0) \<in> rv_pos \<eta>1" by (simp add: rv_pos_def)
  have m1: "(\<lambda>y. y (\<zeta>, 0)) \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
    by (rule measurable_component_singleton[OF q1])
  have e1: "(\<lambda>y. y (\<zeta>, 0)) \<circ> env_rv_tuple \<eta>1 = X1"
    using h1 q1 by (intro HOL.ext) (simp add: env_rv_tuple_def)
  have e2: "(\<lambda>y. y (\<zeta>, 0)) \<circ> env_rv_tuple \<eta>2 = X2"
    using h2 Q_eq q1 by (intro HOL.ext) (simp add: env_rv_tuple_def)
  have "out_law \<Sigma>1 (SRV X1) = distr (P_table \<Sigma>1) real_err_M ((\<lambda>y. y (\<zeta>, 0)) \<circ> env_rv_tuple \<eta>1)"
    by (simp add: e1)
  also have "\<dots> = distr (obs_law \<eta>1 \<Sigma>1) real_err_M (\<lambda>y. y (\<zeta>, 0))"
    using distr_distr[OF m1 measurable_env_rv_tuple[OF wf1]] by (simp add: obs_law_def)
  also have "\<dots> = distr (obs_law \<eta>2 \<Sigma>2) real_err_M (\<lambda>y. y (\<zeta>, 0))"
    by (simp add: law_eq)
  also have "\<dots> = distr (P_table \<Sigma>2) real_err_M ((\<lambda>y. y (\<zeta>, 0)) \<circ> env_rv_tuple \<eta>2)"
    using distr_distr[OF m1[unfolded Q_eq] measurable_env_rv_tuple[OF wf2]] Q_eq by (simp add: obs_law_def)
  also have "\<dots> = out_law \<Sigma>2 (SRV X2)" by (simp add: e2)
  finally show ?thesis .
qed

lemma A4_reprep_scalar:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 \<zeta> = Some (VScalar a1)" and h2: "\<eta>2 \<zeta> = Some (VScalar a2)"
    and nmem: "\<zeta>' \<notin> dom \<eta>1"
    and r1: "reprep_scalar \<Sigma>1 a1 = (a1', \<Sigma>1')"
    and r2: "reprep_scalar \<Sigma>2 a2 = (a2', \<Sigma>2')"
  shows "(\<eta>1(\<zeta>' \<mapsto> VScalar a1'), \<Sigma>1') \<approx> (\<eta>2(\<zeta>' \<mapsto> VScalar a2'), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta>' \<mapsto> VScalar a1')) \<Sigma>1' \<and>
         wf_state (\<eta>2(\<zeta>' \<mapsto> VScalar a2')) \<Sigma>2' \<and>
         \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
proof -
  from eq have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of \<zeta>] h1 h2 have sha: "shape_scalar a1 = shape_scalar a2" by (simp add: sh_def)
  show ?thesis
  proof (cases a1)
    case (SReal r)
    from sha SReal have a2_eq: "a2 = SReal r" by (cases a2) simp_all
    with SReal r1 r2 a2_eq have a1'_eq: "a1' = SReal r" and a2'_eq: "a2' = SReal r"
      and s1: "\<Sigma>1' = \<Sigma>1" and s2: "\<Sigma>2' = \<Sigma>2" by auto
    from A2_computing[OF wf1 wf2 eq nmem, of "VScalar (SReal r)" "VScalar (SReal r)" "\<lambda>_ _. None"]
    show ?thesis using a1'_eq a2'_eq s1 s2 by simp
  next
    case (SRV X1)
    with sha obtain X2 where a2_eq: "a2 = SRV X2" by (cases a2) simp_all
    let ?s1 = "fresh_inst \<Sigma>1" and ?s2 = "fresh_inst \<Sigma>2"
    let ?\<mu> = "out_law \<Sigma>1 (SRV X1)"
    from out_law_eq_of_obs_equiv[OF wf1 wf2 eq] SRV h1 h2 a2_eq
    have law_eq: "out_law \<Sigma>2 (SRV X2) = ?\<mu>" by simp
    from r1 SRV have a1'_eq: "a1' = SRV (proj_inst ?s1)" and s1: "\<Sigma>1' = \<Sigma>1(?s1 \<mapsto> ?\<mu>)" by (simp_all add: Let_def)
    from r2 a2_eq law_eq have a2'_eq: "a2' = SRV (proj_inst ?s2)" and s2: "\<Sigma>2' = \<Sigma>2(?s2 \<mapsto> ?\<mu>)" by (simp_all add: Let_def)
    have wft1: "wf_table \<Sigma>1" using wf1 unfolding wf_state_def by simp
    have wf_X1: "wf_scalar (SRV X1)" using wf1 h1 SRV unfolding wf_state_def by fastforce
    from wf2 have wft2: "wf_table \<Sigma>2" unfolding wf_state_def by simp
    from is_err_law_out_law[OF wft1 wf_X1] have err: "is_err_law ?\<mu>" .
    from E1_new_inst[OF wft1 err refl] s1
    have wf1': "wf_table \<Sigma>1'" and ext1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'"
      and rv1: "is_rv (proj_inst ?s1)" by simp_all
    from E1_new_inst[OF wft2 err refl] s2
    have wf2': "wf_table \<Sigma>2'" and ext2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'"
      and rv2: "is_rv (proj_inst ?s2)" by simp_all
    from wft1 wft2 fresh_inst_notin_dom have f1: "?s1 \<notin> dom \<Sigma>1" and f2: "?s2 \<notin> dom \<Sigma>2"
      unfolding wf_table_def by simp_all
    have ro1: "reads_only_rv {?s1} (proj_inst ?s1)"
      by (auto simp: reads_only_rv_def proj_inst_def dest: fun_cong[where x="?s1"])
    have ro2: "reads_only_rv {?s2} (proj_inst ?s2)"
      by (auto simp: reads_only_rv_def proj_inst_def dest: fun_cong[where x="?s2"])
    from s1 f1 have sub1: "reads_only_val (dom \<Sigma>1' - dom \<Sigma>1) (VScalar a1')"
      using F1_enlarge_scalar[OF _ _] ro1 a1'_eq by (auto intro: F1_enlarge_rv)
    from s2 f2 have sub2: "reads_only_val (dom \<Sigma>2' - dom \<Sigma>2) (VScalar a2')"
      using ro2 a2'_eq by (auto intro: F1_enlarge_rv)
    from val_rv_law_proj_inst[OF wft1 f1 err] val_rv_law_proj_inst[OF wft2 f2 err] s1 s2 a1'_eq a2'_eq
    have vrl: "val_rv_law \<Sigma>1' (VScalar a1') = val_rv_law \<Sigma>2' (VScalar a2')" by simp
    have shv: "shape_val (VScalar a1') = shape_val (VScalar a2')" using a1'_eq a2'_eq by simp
    from A2_new_instances[OF wf1 wf2 eq nmem wf1' wf2' ext1 ext2 shv _ _ sub1 sub2 vrl]
      rv1 rv2 a1'_eq a2'_eq ext1 ext2 show ?thesis by simp
  qed
qed

lemma A2_copy_scalar:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 z = Some (VScalar a1)" and h2: "\<eta>2 z = Some (VScalar a2)"
    and nmem: "\<zeta>' \<notin> dom \<eta>1"
  shows "(\<eta>1(\<zeta>' \<mapsto> VScalar a1), \<Sigma>1) \<approx> (\<eta>2(\<zeta>' \<mapsto> VScalar a2), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta>' \<mapsto> VScalar a1)) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta>' \<mapsto> VScalar a2)) \<Sigma>2"
proof -
  from eq have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of z] h1 h2 have shv: "shape_val (VScalar a1) = shape_val (VScalar a2)" by (simp add: sh_def)
  let ?h = "\<lambda>_ y. y (z, 0)"
  have h_ok: "\<forall>j \<in> val_rv_pos (VScalar a1). ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VScalar a1) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VScalar a2) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
  proof (intro ballI conjI allI)
    fix j assume hj: "j \<in> val_rv_pos (VScalar a1)"
    with shv have "j = 0 \<and> \<not> is_sreal a1 \<and> \<not> is_sreal a2" by (cases a1; cases a2) simp_all
    then have j0: "j = 0" and ns1: "\<not> is_sreal a1" and ns2: "\<not> is_sreal a2" by blast+
    from h1 ns1 have q1: "(z, 0) \<in> rv_pos \<eta>1" by (cases a1) (auto simp: rv_pos_def)
    from h2 ns2 have q2: "(z, 0) \<in> rv_pos \<eta>2" by (cases a2) (auto simp: rv_pos_def)
    show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_component_singleton[OF q1])
    fix \<omega>
    show "at_val (val_at_pos (VScalar a1) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)"
      using j0 q1 h1 by (simp add: env_rv_tuple_def)
    show "at_val (val_at_pos (VScalar a2) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>)"
      using j0 q2 h2 by (simp add: env_rv_tuple_def)
  qed
  from A2_computing[OF wf1 wf2 eq nmem shv _ h_ok] show ?thesis by simp
qed

lemma A4_commit_assign_scalar:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 \<zeta> = Some (VScalar a1)" and h2: "\<eta>2 \<zeta> = Some (VScalar a2)"
    and nmem: "\<zeta>' \<notin> dom \<eta>1"
    and c1: "commit_assign_scalar e \<Sigma>1 a1 = (a1', \<Sigma>1')"
    and c2: "commit_assign_scalar e \<Sigma>2 a2 = (a2', \<Sigma>2')"
  shows "(\<eta>1(\<zeta>' \<mapsto> VScalar a1'), \<Sigma>1') \<approx> (\<eta>2(\<zeta>' \<mapsto> VScalar a2'), \<Sigma>2') \<and>
         wf_state (\<eta>1(\<zeta>' \<mapsto> VScalar a1')) \<Sigma>1' \<and>
         wf_state (\<eta>2(\<zeta>' \<mapsto> VScalar a2')) \<Sigma>2' \<and>
         \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
proof (cases "is_var_or_dist e")
  case True
  with c1 c2 have "a1' = a1" "\<Sigma>1' = \<Sigma>1" "a2' = a2" "\<Sigma>2' = \<Sigma>2"
    by (simp_all add: commit_assign_scalar_def)
  with A2_copy_scalar[OF wf1 wf2 eq h1 h2 nmem] show ?thesis by simp
next
  case False
  with c1 c2 have "reprep_scalar \<Sigma>1 a1 = (a1', \<Sigma>1')" "reprep_scalar \<Sigma>2 a2 = (a2', \<Sigma>2')"
    by (simp_all add: commit_assign_scalar_def)
  from A4_reprep_scalar[OF wf1 wf2 eq h1 h2 nmem this] show ?thesis .
qed

lemma A2_singleton_vec:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1: "\<eta>1 z = Some (VScalar a1)" and h2: "\<eta>2 z = Some (VScalar a2)"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "(\<eta>1(\<zeta> \<mapsto> VVec [a1]), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> VVec [a2]), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VVec [a1])) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta> \<mapsto> VVec [a2])) \<Sigma>2"
proof -
  from eq have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of z] h1 h2 have sha: "shape_scalar a1 = shape_scalar a2" by (simp add: sh_def)
  let ?h = "\<lambda>_ y. y (z, 0)"
  have h_ok: "\<forall>j \<in> val_rv_pos (VVec [a1]). ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VVec [a1]) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VVec [a2]) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
  proof (intro ballI conjI allI)
    fix j assume hj: "j \<in> val_rv_pos (VVec [a1])"
    with sha have "j = 0 \<and> \<not> is_sreal a1 \<and> \<not> is_sreal a2" by (cases a1; cases a2) auto
    then have j0: "j = 0" and ns1: "\<not> is_sreal a1" and ns2: "\<not> is_sreal a2" by blast+
    from h1 ns1 have q1: "(z, 0) \<in> rv_pos \<eta>1" by (cases a1) (auto simp: rv_pos_def)
    from h2 ns2 have q2: "(z, 0) \<in> rv_pos \<eta>2" by (cases a2) (auto simp: rv_pos_def)
    show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_component_singleton[OF q1])
    fix \<omega>
    show "at_val (val_at_pos (VVec [a1]) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)"
      using j0 q1 h1 by (simp add: env_rv_tuple_def)
    show "at_val (val_at_pos (VVec [a2]) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>)"
      using j0 q2 h2 by (simp add: env_rv_tuple_def)
  qed
  have shv: "shape_val (VVec [a1]) = shape_val (VVec [a2])" using sha by simp
  from A2_computing[OF wf1 wf2 eq nmem shv _ h_ok] show ?thesis by simp
qed

lemma A2_cons_vec:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2"
    and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
    and h1a: "\<eta>1 z1 = Some (VScalar a1)" and h2a: "\<eta>2 z1 = Some (VScalar a2)"
    and h1b: "\<eta>1 z2 = Some (VVec as1)" and h2b: "\<eta>2 z2 = Some (VVec as2)"
    and nmem: "\<zeta> \<notin> dom \<eta>1"
  shows "(\<eta>1(\<zeta> \<mapsto> VVec (a1 # as1)), \<Sigma>1) \<approx> (\<eta>2(\<zeta> \<mapsto> VVec (a2 # as2)), \<Sigma>2) \<and>
         wf_state (\<eta>1(\<zeta> \<mapsto> VVec (a1 # as1))) \<Sigma>1 \<and> wf_state (\<eta>2(\<zeta> \<mapsto> VVec (a2 # as2))) \<Sigma>2"
proof -
  from eq have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of z1] h1a h2a have sha: "shape_scalar a1 = shape_scalar a2" by (simp add: sh_def)
  from fun_cong[OF sh_eq, of z2] h1b h2b have shas: "shape_val (VVec as1) = shape_val (VVec as2)" by (simp add: sh_def)
  have shv: "shape_val (VVec (a1 # as1)) = shape_val (VVec (a2 # as2))" using sha shas by simp
  have l_as: "length as1 = length as2" by (rule shape_val_VVec_eq_len[OF shas])
  let ?h = "\<lambda>j y. if j = 0 then y (z1, 0) else y (z2, j - 1)"
  have h_ok: "\<forall>j \<in> val_rv_pos (VVec (a1 # as1)). ?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VVec (a1 # as1)) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)) \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VVec (a2 # as2)) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>))"
  proof (intro ballI conjI allI)
    fix j assume hj: "j \<in> val_rv_pos (VVec (a1 # as1))"
    from shape_val_eq_val_rv_pos[OF shv] hj have hj2: "j \<in> val_rv_pos (VVec (a2 # as2))" by simp
    show "?h j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
    proof (cases "j = 0")
      case True
      with hj h1a have "(z1, 0) \<in> rv_pos \<eta>1" by (cases a1) (auto simp: rv_pos_def)
      with True show ?thesis by (simp add: measurable_component_singleton)
    next
      case False
      with hj h1b have "(z2, j - 1) \<in> rv_pos \<eta>1" by (auto simp: rv_pos_def)
      with False show ?thesis by (simp add: measurable_component_singleton)
    qed
    fix \<omega>
    show "at_val (val_at_pos (VVec (a1 # as1)) j) \<omega> = ?h j (env_rv_tuple \<eta>1 \<omega>)"
    proof (cases "j = 0")
      case True
      with hj h1a have "(z1, 0) \<in> rv_pos \<eta>1" by (cases a1) (auto simp: rv_pos_def)
      with True h1a show ?thesis by (simp add: env_rv_tuple_def)
    next
      case False
      with hj h1b have "(z2, j - 1) \<in> rv_pos \<eta>1" by (auto simp: rv_pos_def)
      with False h1b show ?thesis by (simp add: env_rv_tuple_def)
    qed
    show "at_val (val_at_pos (VVec (a2 # as2)) j) \<omega> = ?h j (env_rv_tuple \<eta>2 \<omega>)"
    proof (cases "j = 0")
      case True
      with hj2 h2a have "(z1, 0) \<in> rv_pos \<eta>2" by (cases a2) (auto simp: rv_pos_def)
      with True h2a show ?thesis by (simp add: env_rv_tuple_def)
    next
      case False
      with hj2 h2b have "(z2, j - 1) \<in> rv_pos \<eta>2" by (auto simp: rv_pos_def)
      with False h2b show ?thesis by (simp add: env_rv_tuple_def)
    qed
  qed
  from A2_computing[OF wf1 wf2 eq nmem shv _ h_ok] show ?thesis by simp
qed

lemma A4_reprep_vec:
  "cs1 \<noteq> [] \<Longrightarrow>
   wf_state \<eta>1 \<Sigma>1 \<Longrightarrow> wf_state \<eta>2 \<Sigma>2 \<Longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<Longrightarrow>
   \<eta>1 \<zeta> = Some (VVec cs1) \<Longrightarrow> \<eta>2 \<zeta> = Some (VVec cs2) \<Longrightarrow> \<zeta>' \<notin> dom \<eta>1 \<Longrightarrow>
   reprep_vec \<Sigma>1 cs1 = (cs1', \<Sigma>1') \<Longrightarrow> reprep_vec \<Sigma>2 cs2 = (cs2', \<Sigma>2') \<Longrightarrow>
   (\<eta>1(\<zeta>' \<mapsto> VVec cs1'), \<Sigma>1') \<approx> (\<eta>2(\<zeta>' \<mapsto> VVec cs2'), \<Sigma>2') \<and>
   wf_state (\<eta>1(\<zeta>' \<mapsto> VVec cs1')) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta>' \<mapsto> VVec cs2')) \<Sigma>2' \<and>
   \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
proof (induction cs1 arbitrary: \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2 \<zeta> \<zeta>' cs2 cs1' \<Sigma>1' cs2' \<Sigma>2')
  case Nil
  then show ?case by simp
next
  case (Cons c1 cs1t)
  from Cons.prems(4) have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
  from fun_cong[OF sh_eq, of \<zeta>] Cons.prems(5,6)
  obtain c2 cs2t where cs2_eq: "cs2 = c2 # cs2t"
    and shc: "shape_scalar c1 = shape_scalar c2"
    and len_t: "length cs1t = length cs2t"
    and sht: "shape_val (VVec cs1t) = shape_val (VVec cs2t)"
    by (cases cs2) (auto simp: sh_def dest: map_eq_imp_length_eq)
  from Cons.prems(2) have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
  from Cons.prems(8,9) cs2_eq obtain c1' \<Sigma>1a c2' \<Sigma>2a cs1t' cs2t' where
    rs1: "reprep_scalar \<Sigma>1 c1 = (c1', \<Sigma>1a)" and rv1: "reprep_vec \<Sigma>1a cs1t = (cs1t', \<Sigma>1')" and cs1'_eq: "cs1' = c1' # cs1t'" and
    rs2: "reprep_scalar \<Sigma>2 c2 = (c2', \<Sigma>2a)" and rv2: "reprep_vec \<Sigma>2a cs2t = (cs2t', \<Sigma>2')" and cs2'_eq: "cs2' = c2' # cs2t'"
    by (auto split: prod.split_asm)
  from ex_fresh_vname[of "{\<zeta>, \<zeta>'} \<union> dom \<eta>1"] fin1 obtain \<zeta>0 where
    z0n: "\<zeta>0 \<notin> dom \<eta>1" and z0z: "\<zeta>0 \<noteq> \<zeta>" and z0z': "\<zeta>0 \<noteq> \<zeta>'" by auto
  from ex_fresh_vname[of "{\<zeta>, \<zeta>', \<zeta>0} \<union> dom \<eta>1"] fin1 obtain \<zeta>1 where
    z1n: "\<zeta>1 \<notin> dom \<eta>1" and z1z: "\<zeta>1 \<noteq> \<zeta>" and z1z': "\<zeta>1 \<noteq> \<zeta>'" and z10: "\<zeta>1 \<noteq> \<zeta>0" by auto
  let ?hc = "\<lambda>_ y. y (\<zeta>, 0)"
  have hc_ok: "\<forall>j \<in> val_rv_pos (VScalar c1). ?hc j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VScalar c1) j) \<omega> = ?hc j (env_rv_tuple \<eta>1 \<omega>)) \<and>
      (\<forall>\<omega>. at_val (val_at_pos (VScalar c2) j) \<omega> = ?hc j (env_rv_tuple \<eta>2 \<omega>))"
  proof (intro ballI conjI allI)
    fix j assume hj: "j \<in> val_rv_pos (VScalar c1)"
    with shc have "j = 0 \<and> \<not> is_sreal c1 \<and> \<not> is_sreal c2" by (cases c1; cases c2) simp_all
    then have j0: "j = 0" and ns1: "\<not> is_sreal c1" and ns2: "\<not> is_sreal c2" by blast+
    from Cons.prems(5) ns1 have q1: "(\<zeta>, 0) \<in> rv_pos \<eta>1" by (cases c1) (auto simp: rv_pos_def)
    from Cons.prems(6) cs2_eq ns2 have q2: "(\<zeta>, 0) \<in> rv_pos \<eta>2" by (cases c2) (auto simp: rv_pos_def)
    show "?hc j \<in> measurable (PiM (rv_pos \<eta>1) (\<lambda>_. real_err_M)) real_err_M"
      by (rule measurable_component_singleton[OF q1])
    fix \<omega>
    show "at_val (val_at_pos (VScalar c1) j) \<omega> = ?hc j (env_rv_tuple \<eta>1 \<omega>)"
      using j0 q1 Cons.prems(5) by (simp add: env_rv_tuple_def)
    show "at_val (val_at_pos (VScalar c2) j) \<omega> = ?hc j (env_rv_tuple \<eta>2 \<omega>)"
      using j0 q2 Cons.prems(6) cs2_eq by (simp add: env_rv_tuple_def)
  qed
  from A2_computing[OF Cons.prems(2,3,4) z0n _ _ hc_ok] shc
  have eq0: "(\<eta>1(\<zeta>0 \<mapsto> VScalar c1), \<Sigma>1) \<approx> (\<eta>2(\<zeta>0 \<mapsto> VScalar c2), \<Sigma>2)"
    and wf01: "wf_state (\<eta>1(\<zeta>0 \<mapsto> VScalar c1)) \<Sigma>1"
    and wf02: "wf_state (\<eta>2(\<zeta>0 \<mapsto> VScalar c2)) \<Sigma>2" by auto
  from z1n z10 have z1n0: "\<zeta>1 \<notin> dom (\<eta>1(\<zeta>0 \<mapsto> VScalar c1))" by simp
  from A4_reprep_scalar[OF wf01 wf02 eq0 _ _ z1n0 rs1 rs2, of \<zeta>0]
  have eq10: "(\<eta>1(\<zeta>0 \<mapsto> VScalar c1, \<zeta>1 \<mapsto> VScalar c1'), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>0 \<mapsto> VScalar c2, \<zeta>1 \<mapsto> VScalar c2'), \<Sigma>2a)"
    and wf10a: "wf_state (\<eta>1(\<zeta>0 \<mapsto> VScalar c1, \<zeta>1 \<mapsto> VScalar c1')) \<Sigma>1a"
    and wf20a: "wf_state (\<eta>2(\<zeta>0 \<mapsto> VScalar c2, \<zeta>1 \<mapsto> VScalar c2')) \<Sigma>2a"
    and ext1a: "\<Sigma>1 \<sqsubseteq> \<Sigma>1a" and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" by auto
  from sh_eq_dom[OF sh_eq] z0n z1n have z0n2: "\<eta>2 \<zeta>0 = None" and z1n2: "\<eta>2 \<zeta>1 = None"
    by (auto simp: domIff)
  have z0n1: "\<eta>1 \<zeta>0 = None" and z1n1: "\<eta>1 \<zeta>1 = None" using z0n z1n by (auto simp: domIff)
  have u10: "((\<eta>1(\<zeta>0 \<mapsto> VScalar c1, \<zeta>1 \<mapsto> VScalar c1'))(\<zeta>0 := None)) = \<eta>1(\<zeta>1 \<mapsto> VScalar c1')"
    using z0n1 z10 by (intro HOL.ext) (auto simp: fun_upd_def)
  have u20: "((\<eta>2(\<zeta>0 \<mapsto> VScalar c2, \<zeta>1 \<mapsto> VScalar c2'))(\<zeta>0 := None)) = \<eta>2(\<zeta>1 \<mapsto> VScalar c2')"
    using z0n2 z10 by (intro HOL.ext) (auto simp: fun_upd_def)
  from A2_forgetting[OF wf10a wf20a eq10, of \<zeta>0, unfolded u10 u20]
  have eq1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c1'), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar c2'), \<Sigma>2a)"
    and wf1a: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c1')) \<Sigma>1a"
    and wf2a: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c2')) \<Sigma>2a" by blast+
  have res: "(\<eta>1(\<zeta>' \<mapsto> VVec cs1'), \<Sigma>1') \<approx> (\<eta>2(\<zeta>' \<mapsto> VVec cs2'), \<Sigma>2') \<and>
             wf_state (\<eta>1(\<zeta>' \<mapsto> VVec cs1')) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta>' \<mapsto> VVec cs2')) \<Sigma>2' \<and>
             \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
  proof (cases "cs1t = []")
    case True
    with len_t rv1 rv2 cs1'_eq cs2'_eq
    have cs1e: "cs1' = [c1']" and cs2e: "cs2' = [c2']" and s1e: "\<Sigma>1' = \<Sigma>1a" and s2e: "\<Sigma>2' = \<Sigma>2a" by simp_all
    from Cons.prems(7) z1z' have z'_n1: "\<zeta>' \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar c1'))" by simp
    from A2_singleton_vec[OF wf1a wf2a eq1 _ _ z'_n1, of \<zeta>1 c1' c2']
    have eq_s: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>' \<mapsto> VVec [c1']), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>' \<mapsto> VVec [c2']), \<Sigma>2a)"
      and wf1s: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>' \<mapsto> VVec [c1'])) \<Sigma>1a"
      and wf2s: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>' \<mapsto> VVec [c2'])) \<Sigma>2a" by auto
    have u1s: "((\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>' \<mapsto> VVec [c1']))(\<zeta>1 := None)) = \<eta>1(\<zeta>' \<mapsto> VVec [c1'])"
      using z1n1 z1z' by (intro HOL.ext) (auto simp: fun_upd_def)
    have u2s: "((\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>' \<mapsto> VVec [c2']))(\<zeta>1 := None)) = \<eta>2(\<zeta>' \<mapsto> VVec [c2'])"
      using z1n2 z1z' by (intro HOL.ext) (auto simp: fun_upd_def)
    from A2_forgetting[OF wf1s wf2s eq_s, of \<zeta>1, unfolded u1s u2s] ext1a ext2a
    show ?thesis by (simp add: cs1e cs2e s1e s2e)
  next
    case False
    from False len_t have net2: "cs2t \<noteq> []" by auto
    from ex_fresh_vname[of "{\<zeta>, \<zeta>', \<zeta>1} \<union> dom \<eta>1"] fin1 obtain \<zeta>t where
      ztn: "\<zeta>t \<notin> dom \<eta>1" and ztz: "\<zeta>t \<noteq> \<zeta>" and ztz': "\<zeta>t \<noteq> \<zeta>'" and zt1: "\<zeta>t \<noteq> \<zeta>1" by auto
    from ex_fresh_vname[of "{\<zeta>, \<zeta>', \<zeta>1, \<zeta>t} \<union> dom \<eta>1"] fin1 obtain \<zeta>2 where
      z2n: "\<zeta>2 \<notin> dom \<eta>1" and z2z: "\<zeta>2 \<noteq> \<zeta>" and z2z': "\<zeta>2 \<noteq> \<zeta>'" and z21: "\<zeta>2 \<noteq> \<zeta>1" and z2t: "\<zeta>2 \<noteq> \<zeta>t" by auto
    let ?ht = "\<lambda>j y. y (\<zeta>, Suc j)"
    have ht_ok: "\<forall>j \<in> val_rv_pos (VVec cs1t). ?ht j \<in> measurable (PiM (rv_pos (\<eta>1(\<zeta>1 \<mapsto> VScalar c1'))) (\<lambda>_. real_err_M)) real_err_M \<and>
        (\<forall>\<omega>. at_val (val_at_pos (VVec cs1t) j) \<omega> = ?ht j (env_rv_tuple (\<eta>1(\<zeta>1 \<mapsto> VScalar c1')) \<omega>)) \<and>
        (\<forall>\<omega>. at_val (val_at_pos (VVec cs2t) j) \<omega> = ?ht j (env_rv_tuple (\<eta>2(\<zeta>1 \<mapsto> VScalar c2')) \<omega>))"
    proof (intro ballI conjI allI)
      fix j assume hj: "j \<in> val_rv_pos (VVec cs1t)"
      from shape_val_eq_val_rv_pos[OF sht] hj have hj2: "j \<in> val_rv_pos (VVec cs2t)" by simp
      from hj Cons.prems(5) z1z have q1: "(\<zeta>, Suc j) \<in> rv_pos (\<eta>1(\<zeta>1 \<mapsto> VScalar c1'))"
        by (auto simp: rv_pos_def)
      from hj2 Cons.prems(6) cs2_eq z1z have q2: "(\<zeta>, Suc j) \<in> rv_pos (\<eta>2(\<zeta>1 \<mapsto> VScalar c2'))"
        by (auto simp: rv_pos_def)
      show "?ht j \<in> measurable (PiM (rv_pos (\<eta>1(\<zeta>1 \<mapsto> VScalar c1'))) (\<lambda>_. real_err_M)) real_err_M"
        by (rule measurable_component_singleton[OF q1])
      fix \<omega>
      show "at_val (val_at_pos (VVec cs1t) j) \<omega> = ?ht j (env_rv_tuple (\<eta>1(\<zeta>1 \<mapsto> VScalar c1')) \<omega>)"
        using q1 z1z Cons.prems(5) by (simp add: env_rv_tuple_def)
      show "at_val (val_at_pos (VVec cs2t) j) \<omega> = ?ht j (env_rv_tuple (\<eta>2(\<zeta>1 \<mapsto> VScalar c2')) \<omega>)"
        using q2 z1z Cons.prems(6) cs2_eq by (simp add: env_rv_tuple_def)
    qed
    from ztn zt1 have ztn1: "\<zeta>t \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar c1'))" by simp
    from A2_computing[OF wf1a wf2a eq1 ztn1 sht _ ht_ok] False
    have eqt: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t), \<Sigma>2a)"
      and wf1t: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t)) \<Sigma>1a"
      and wf2t: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t)) \<Sigma>2a" by blast+
    from z2n z21 z2t have z2nt: "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t))" by simp
    have ht1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t)) \<zeta>t = Some (VVec cs1t)" by simp
    have ht2: "(\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t)) \<zeta>t = Some (VVec cs2t)" by simp
    from Cons.IH[OF False wf1t wf2t eqt ht1 ht2 z2nt rv1 rv2]
    have eq2: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t'), \<Sigma>1') \<approx>
               (\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t, \<zeta>2 \<mapsto> VVec cs2t'), \<Sigma>2')"
      and wf1b: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t')) \<Sigma>1'"
      and wf2b: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t, \<zeta>2 \<mapsto> VVec cs2t')) \<Sigma>2'"
      and ext1b: "\<Sigma>1a \<sqsubseteq> \<Sigma>1'" and ext2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2'" by blast+
    from Cons.prems(7) z1z' ztz' z2z' have z'n2: "\<zeta>' \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t'))" by simp
    have h1a': "(\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t')) \<zeta>1 = Some (VScalar c1')" using zt1 z21 by auto
    have h2a': "(\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t, \<zeta>2 \<mapsto> VVec cs2t')) \<zeta>1 = Some (VScalar c2')" using zt1 z21 by auto
    have ht1': "(\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t')) \<zeta>2 = Some (VVec cs1t')" by simp
    have ht2': "(\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t, \<zeta>2 \<mapsto> VVec cs2t')) \<zeta>2 = Some (VVec cs2t')" by simp
    from A2_cons_vec[OF wf1b wf2b eq2 h1a' h2a' ht1' ht2' z'n2]
    have eq3: "(\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t', \<zeta>' \<mapsto> VVec (c1' # cs1t')), \<Sigma>1') \<approx>
               (\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t, \<zeta>2 \<mapsto> VVec cs2t', \<zeta>' \<mapsto> VVec (c2' # cs2t')), \<Sigma>2')"
      and wf1c: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t', \<zeta>' \<mapsto> VVec (c1' # cs1t'))) \<Sigma>1'"
      and wf2c: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t, \<zeta>2 \<mapsto> VVec cs2t', \<zeta>' \<mapsto> VVec (c2' # cs2t'))) \<Sigma>2'" by blast+
    from A2_forgetting[OF wf1c wf2c eq3, of \<zeta>2]
    have eq4: "((\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t', \<zeta>' \<mapsto> VVec (c1' # cs1t')))(\<zeta>2 := None), \<Sigma>1') \<approx>
               ((\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t, \<zeta>2 \<mapsto> VVec cs2t', \<zeta>' \<mapsto> VVec (c2' # cs2t')))(\<zeta>2 := None), \<Sigma>2')"
      and wf1d: "wf_state ((\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t', \<zeta>' \<mapsto> VVec (c1' # cs1t')))(\<zeta>2 := None)) \<Sigma>1'"
      and wf2d: "wf_state ((\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t, \<zeta>2 \<mapsto> VVec cs2t', \<zeta>' \<mapsto> VVec (c2' # cs2t')))(\<zeta>2 := None)) \<Sigma>2'" by blast+
    from A2_forgetting[OF wf1d wf2d eq4, of \<zeta>t]
    have eq5: "(((\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t', \<zeta>' \<mapsto> VVec (c1' # cs1t')))(\<zeta>2 := None))(\<zeta>t := None), \<Sigma>1') \<approx>
               (((\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t, \<zeta>2 \<mapsto> VVec cs2t', \<zeta>' \<mapsto> VVec (c2' # cs2t')))(\<zeta>2 := None))(\<zeta>t := None), \<Sigma>2')"
      and wf1e: "wf_state (((\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t', \<zeta>' \<mapsto> VVec (c1' # cs1t')))(\<zeta>2 := None))(\<zeta>t := None)) \<Sigma>1'"
      and wf2e: "wf_state (((\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t, \<zeta>2 \<mapsto> VVec cs2t', \<zeta>' \<mapsto> VVec (c2' # cs2t')))(\<zeta>2 := None))(\<zeta>t := None)) \<Sigma>2'" by blast+
    from sh_eq_dom[OF sh_eq] ztn z2n have ztn2: "\<eta>2 \<zeta>t = None" and z2n2: "\<eta>2 \<zeta>2 = None" by (auto simp: domIff)
    have ztn1: "\<eta>1 \<zeta>t = None" and z2n1: "\<eta>1 \<zeta>2 = None" using ztn z2n by (auto simp: domIff)
    have u1f: "((((\<eta>1(\<zeta>1 \<mapsto> VScalar c1', \<zeta>t \<mapsto> VVec cs1t, \<zeta>2 \<mapsto> VVec cs1t', \<zeta>' \<mapsto> VVec (c1' # cs1t')))(\<zeta>2 := None))(\<zeta>t := None))(\<zeta>1 := None)) =
               \<eta>1(\<zeta>' \<mapsto> VVec (c1' # cs1t'))"
      using z1n1 ztn1 z2n1 z1z' ztz' z2z' zt1 z21 z2t by (intro HOL.ext) (auto simp: fun_upd_def)
    have u2f: "((((\<eta>2(\<zeta>1 \<mapsto> VScalar c2', \<zeta>t \<mapsto> VVec cs2t, \<zeta>2 \<mapsto> VVec cs2t', \<zeta>' \<mapsto> VVec (c2' # cs2t')))(\<zeta>2 := None))(\<zeta>t := None))(\<zeta>1 := None)) =
               \<eta>2(\<zeta>' \<mapsto> VVec (c2' # cs2t'))"
      using z1n2 ztn2 z2n2 z1z' ztz' z2z' zt1 z21 z2t by (intro HOL.ext) (auto simp: fun_upd_def)
    have res: "(\<eta>1(\<zeta>' \<mapsto> VVec (c1' # cs1t')), \<Sigma>1') \<approx> (\<eta>2(\<zeta>' \<mapsto> VVec (c2' # cs2t')), \<Sigma>2') \<and>
               wf_state (\<eta>1(\<zeta>' \<mapsto> VVec (c1' # cs1t'))) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta>' \<mapsto> VVec (c2' # cs2t'))) \<Sigma>2' \<and>
               \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
      using A2_forgetting[OF wf1e wf2e eq5, of \<zeta>1, unfolded u1f u2f]
            table_ext_trans[OF ext1a ext1b] table_ext_trans[OF ext2a ext2b] by blast
    from res[folded cs1'_eq cs2'_eq] show ?thesis by blast
  qed
  from res show ?case .
qed

lemma denote_vec_assign_names_agree:
  assumes "\<forall>e \<in> set es. \<forall>y \<in> expr_names e. \<eta> y = \<eta>' y"
  shows "denote_vec_assign \<eta> \<Sigma> es = denote_vec_assign \<eta>' \<Sigma> es"
  using assms
proof (induction es arbitrary: \<Sigma>)
  case Nil thus ?case by simp
next
  case (Cons e es')
  have ag: "denote_e \<eta> \<Sigma> e = denote_e \<eta>' \<Sigma> e"
    using Cons.prems by (intro denote_e_names_agree) auto
  show ?case
  proof (cases "denote_e \<eta> \<Sigma> e")
    case None with ag show ?thesis by simp
  next
    case (Some p)
    then obtain v \<Sigma>1 where d: "denote_e \<eta> \<Sigma> e = Some (v, \<Sigma>1)" by (cases p) auto
    show ?thesis
    proof (cases v)
      case (VVec _) with ag[unfolded d, symmetric] d show ?thesis by simp
    next
      case (VScalar a)
      obtain a' \<Sigma>2 where ca: "commit_assign_scalar e \<Sigma>1 a = (a', \<Sigma>2)" by (cases "commit_assign_scalar e \<Sigma>1 a") auto
      from Cons.IH Cons.prems ag[unfolded d, symmetric] d VScalar ca show ?thesis by simp
    qed
  qed
qed

lemma A4_eval_vec_assign_abs:
  "es \<noteq> [] \<Longrightarrow> wf_state \<eta>1 \<Sigma>1 \<Longrightarrow> wf_state \<eta>2 \<Sigma>2 \<Longrightarrow> (\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2) \<Longrightarrow>
   abs_ok (\<lambda>\<eta> \<Sigma>. denote_vec_assign \<eta> \<Sigma> es) VVec \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2"
proof (induction es arbitrary: \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2)
  case Nil thus ?case by simp
next
  case (Cons e es')
  show ?case
  proof (cases "es' = []")
    case True
    show ?thesis
    proof (rule abs_ok_I)
      show "(\<exists>as1 \<Sigma>1'. denote_vec_assign \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')) \<longleftrightarrow>
            (\<exists>as2 \<Sigma>2'. denote_vec_assign \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2'))"
      proof (cases "denote_e \<eta>1 \<Sigma>1 e")
        case None
        with A3_expr_abstraction(1)[OF Cons.prems(2,3,4), of e]
        have "denote_e \<eta>2 \<Sigma>2 e = None" by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
        with None show ?thesis by simp
      next
        case (Some p1)
        then obtain v1 \<Sigma>1a where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1a)" by (cases p1) auto
        from A3_expr_abstraction(1)[OF Cons.prems(2,3,4), of e] d1
        obtain v2 \<Sigma>2a where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2a)" by auto
        from Cons.prems(2) have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
        from ex_fresh_vname[of "dom \<eta>1"] fin1 obtain \<zeta>0 where z0: "\<zeta>0 \<notin> dom \<eta>1" by blast
        from A3_expr_abstraction(2)[OF Cons.prems(2,3,4) d1 d2 z0]
        have "sh (\<eta>1(\<zeta>0 \<mapsto> v1)) \<zeta>0 = sh (\<eta>2(\<zeta>0 \<mapsto> v2)) \<zeta>0" by (simp add: obs_equiv_def obs_def)
        then have "(\<exists>a1. v1 = VScalar a1) \<longleftrightarrow> (\<exists>a2. v2 = VScalar a2)"
          by (cases v1; cases v2) (simp_all add: sh_def)
        with d1 d2 True show ?thesis by (cases v1; cases v2) (simp_all split: prod.splits)
      qed
    next
      fix as1 \<Sigma>1' as2 \<Sigma>2' \<zeta>
      assume dl1: "denote_vec_assign \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')"
        and dl2: "denote_vec_assign \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2')"
        and nmem: "\<zeta> \<notin> dom \<eta>1"
      from Cons.prems(2) have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
      from dl1 dl2 True obtain a1 \<Sigma>1a a1' a2 \<Sigma>2a a2' where
        d1: "denote_e \<eta>1 \<Sigma>1 e = Some (VScalar a1, \<Sigma>1a)" and
        c1: "commit_assign_scalar e \<Sigma>1a a1 = (a1', \<Sigma>1')" and as1: "as1 = [a1']" and
        d2: "denote_e \<eta>2 \<Sigma>2 e = Some (VScalar a2, \<Sigma>2a)" and
        c2: "commit_assign_scalar e \<Sigma>2a a2 = (a2', \<Sigma>2')" and as2: "as2 = [a2']"
        by (cases "denote_e \<eta>1 \<Sigma>1 e"; cases "denote_e \<eta>2 \<Sigma>2 e")
           (auto split: option.split_asm prod.split_asm val.split_asm)
      from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom \<eta>1" and z1ne: "\<zeta>1 \<noteq> \<zeta>" by auto
      from ex_fresh_vname[of "{\<zeta>, \<zeta>1} \<union> dom \<eta>1"] fin1 obtain \<zeta>2 where
        z2n: "\<zeta>2 \<notin> dom \<eta>1" and z2ne: "\<zeta>2 \<noteq> \<zeta>" and z21: "\<zeta>2 \<noteq> \<zeta>1" by auto
      from A3_expr_abstraction(2)[OF Cons.prems(2,3,4) d1 d2 z1n]
      have eq1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar a2), \<Sigma>2a)"
        and wfa1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1a"
        and wfa2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2)) \<Sigma>2a"
        and ext1a: "\<Sigma>1 \<sqsubseteq> \<Sigma>1a" and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" by blast+
      from z2n z21 have z2n1: "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar a1))" by simp
      have ha1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1)) \<zeta>1 = Some (VScalar a1)" by simp
      have ha2: "(\<eta>2(\<zeta>1 \<mapsto> VScalar a2)) \<zeta>1 = Some (VScalar a2)" by simp
      from A4_commit_assign_scalar[OF wfa1 wfa2 eq1 ha1 ha2 z2n1 c1 c2]
      have eq2: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1'), \<Sigma>1') \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2'), \<Sigma>2')"
        and wfb1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1')) \<Sigma>1'"
        and wfb2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2')) \<Sigma>2'"
        and ext1b: "\<Sigma>1a \<sqsubseteq> \<Sigma>1'" and ext2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2'" by blast+
      from nmem z1ne z2ne have zn2: "\<zeta> \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1'))" by simp
      have ha1': "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1')) \<zeta>2 = Some (VScalar a1')" by simp
      have ha2': "(\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2')) \<zeta>2 = Some (VScalar a2')" by simp
      from A2_singleton_vec[OF wfb1 wfb2 eq2 ha1' ha2' zn2]
      have eq3: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta> \<mapsto> VVec [a1']), \<Sigma>1') \<approx>
                 (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta> \<mapsto> VVec [a2']), \<Sigma>2')"
        and wfc1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta> \<mapsto> VVec [a1'])) \<Sigma>1'"
        and wfc2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta> \<mapsto> VVec [a2'])) \<Sigma>2'" by blast+
      from A2_forgetting[OF wfc1 wfc2 eq3, of \<zeta>2]
      have eq4: "((\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta> \<mapsto> VVec [a1']))(\<zeta>2 := None), \<Sigma>1') \<approx>
                 ((\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta> \<mapsto> VVec [a2']))(\<zeta>2 := None), \<Sigma>2')"
        and wfd1: "wf_state ((\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta> \<mapsto> VVec [a1']))(\<zeta>2 := None)) \<Sigma>1'"
        and wfd2: "wf_state ((\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta> \<mapsto> VVec [a2']))(\<zeta>2 := None)) \<Sigma>2'" by blast+
      from Cons.prems(4) have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
      from sh_eq_dom[OF sh_eq] z1n z2n have z1n2: "\<eta>2 \<zeta>1 = None" and z2n2: "\<eta>2 \<zeta>2 = None" by (auto simp: domIff)
      have z1n1: "\<eta>1 \<zeta>1 = None" and z2n1: "\<eta>1 \<zeta>2 = None" using z1n z2n by (auto simp: domIff)
      have u1: "(((\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta> \<mapsto> VVec [a1']))(\<zeta>2 := None))(\<zeta>1 := None)) = \<eta>1(\<zeta> \<mapsto> VVec [a1'])"
        using z1n1 z2n1 z1ne z2ne z21 by (intro HOL.ext) (auto simp: fun_upd_def)
      have u2: "(((\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta> \<mapsto> VVec [a2']))(\<zeta>2 := None))(\<zeta>1 := None)) = \<eta>2(\<zeta> \<mapsto> VVec [a2'])"
        using z1n2 z2n2 z1ne z2ne z21 by (intro HOL.ext) (auto simp: fun_upd_def)
      from A2_forgetting[OF wfd1 wfd2 eq4, of \<zeta>1, unfolded u1 u2] as1 as2
           table_ext_trans[OF ext1a ext1b] table_ext_trans[OF ext2a ext2b]
      show "(\<eta>1(\<zeta> \<mapsto> VVec as1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec as2), \<Sigma>2') \<and>
            wf_state (\<eta>1(\<zeta> \<mapsto> VVec as1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> VVec as2)) \<Sigma>2' \<and>
            \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
    qed
  next
    case False
    from Cons.prems(2) have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
    have fin_nes: "finite (\<Union>x\<in>set es'. expr_names x)" by simp
    show ?thesis
    proof (rule abs_ok_I)
      show "(\<exists>as1 \<Sigma>1'. denote_vec_assign \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')) \<longleftrightarrow>
            (\<exists>as2 \<Sigma>2'. denote_vec_assign \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2'))"
      proof (cases "denote_e \<eta>1 \<Sigma>1 e")
        case None
        with A3_expr_abstraction(1)[OF Cons.prems(2,3,4), of e]
        have "denote_e \<eta>2 \<Sigma>2 e = None" by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
        with None show ?thesis by simp
      next
        case (Some p1)
        then obtain v1 \<Sigma>1a where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1a)" by (cases p1) auto
        from A3_expr_abstraction(1)[OF Cons.prems(2,3,4), of e] d1
        obtain v2 \<Sigma>2a where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2a)" by auto
        from ex_fresh_vname[of "dom \<eta>1 \<union> (\<Union>x\<in>set es'. expr_names x)"] fin1 fin_nes
        obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom \<eta>1" and z1es: "\<forall>x\<in>set es'. \<zeta>1 \<notin> expr_names x" by auto
        from A3_expr_abstraction(2)[OF Cons.prems(2,3,4) d1 d2 z1n]
        have eq1: "(\<eta>1(\<zeta>1 \<mapsto> v1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> v2), \<Sigma>2a)"
          and wfa1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> v1)) \<Sigma>1a" and wfa2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> v2)) \<Sigma>2a" by blast+
        from eq1 have "sh (\<eta>1(\<zeta>1 \<mapsto> v1)) \<zeta>1 = sh (\<eta>2(\<zeta>1 \<mapsto> v2)) \<zeta>1" by (simp add: obs_equiv_def obs_def)
        then have shv: "shape_val v1 = shape_val v2" by (simp add: sh_def)
        show ?thesis
        proof (cases v1)
          case (VVec _)
          with shv d1 d2 show ?thesis by (cases v2) simp_all
        next
          case (VScalar a1)
          with shv obtain a2 where v2_eq: "v2 = VScalar a2" by (cases v2) simp_all
          obtain a1' \<Sigma>1b where c1: "commit_assign_scalar e \<Sigma>1a a1 = (a1', \<Sigma>1b)"
            by (cases "commit_assign_scalar e \<Sigma>1a a1") auto
          obtain a2' \<Sigma>2b where c2: "commit_assign_scalar e \<Sigma>2a a2 = (a2', \<Sigma>2b)"
            by (cases "commit_assign_scalar e \<Sigma>2a a2") auto
          from ex_fresh_vname[of "{\<zeta>1} \<union> dom \<eta>1 \<union> (\<Union>x\<in>set es'. expr_names x)"] fin1 fin_nes
          obtain \<zeta>2 where z2n: "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar a1))" and z2es: "\<forall>x\<in>set es'. \<zeta>2 \<notin> expr_names x" by auto
          have h11: "(\<eta>1(\<zeta>1 \<mapsto> v1)) \<zeta>1 = Some (VScalar a1)" using VScalar by simp
          have h12: "(\<eta>2(\<zeta>1 \<mapsto> v2)) \<zeta>1 = Some (VScalar a2)" using v2_eq by simp
          from A4_commit_assign_scalar[OF wfa1 wfa2 eq1 h11 h12 z2n[folded VScalar] c1 c2, unfolded VScalar v2_eq]
          have eq2: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1'), \<Sigma>1b) \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2'), \<Sigma>2b)"
            and wfb1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1')) \<Sigma>1b"
            and wfb2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2')) \<Sigma>2b" by blast+
          have ag1: "denote_vec_assign (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1')) \<Sigma>1b es' = denote_vec_assign \<eta>1 \<Sigma>1b es'"
            using z1es z2es by (intro denote_vec_assign_names_agree) auto
          have ag2: "denote_vec_assign (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2')) \<Sigma>2b es' = denote_vec_assign \<eta>2 \<Sigma>2b es'"
            using z1es z2es by (intro denote_vec_assign_names_agree) auto
          from Cons.IH[OF False wfb1 wfb2 eq2] ag1 ag2
          have "(\<exists>as1 \<Sigma>1'. denote_vec_assign \<eta>1 \<Sigma>1b es' = Some (as1, \<Sigma>1')) \<longleftrightarrow>
                (\<exists>as2 \<Sigma>2'. denote_vec_assign \<eta>2 \<Sigma>2b es' = Some (as2, \<Sigma>2'))"
            unfolding abs_ok_def by simp
          with d1 d2 VScalar v2_eq c1 c2 show ?thesis by (auto split: option.split prod.split)
        qed
      qed
    next
      fix as1 \<Sigma>1' as2 \<Sigma>2' \<zeta>
      assume dl1: "denote_vec_assign \<eta>1 \<Sigma>1 (e # es') = Some (as1, \<Sigma>1')"
        and dl2: "denote_vec_assign \<eta>2 \<Sigma>2 (e # es') = Some (as2, \<Sigma>2')"
        and nmem: "\<zeta> \<notin> dom \<eta>1"
      from dl1 obtain a1 \<Sigma>1a a1' \<Sigma>1b as1' where
        d1: "denote_e \<eta>1 \<Sigma>1 e = Some (VScalar a1, \<Sigma>1a)" and
        c1: "commit_assign_scalar e \<Sigma>1a a1 = (a1', \<Sigma>1b)" and
        ds1: "denote_vec_assign \<eta>1 \<Sigma>1b es' = Some (as1', \<Sigma>1')" and as1: "as1 = a1' # as1'"
        by (cases "denote_e \<eta>1 \<Sigma>1 e") (auto simp: Let_def split: option.split_asm prod.split_asm val.split_asm)
      from dl2 obtain a2 \<Sigma>2a a2' \<Sigma>2b as2' where
        d2: "denote_e \<eta>2 \<Sigma>2 e = Some (VScalar a2, \<Sigma>2a)" and
        c2: "commit_assign_scalar e \<Sigma>2a a2 = (a2', \<Sigma>2b)" and
        ds2: "denote_vec_assign \<eta>2 \<Sigma>2b es' = Some (as2', \<Sigma>2')" and as2: "as2 = a2' # as2'"
        by (cases "denote_e \<eta>2 \<Sigma>2 e") (auto simp: Let_def split: option.split_asm prod.split_asm val.split_asm)
      from ex_fresh_vname[of "{\<zeta>} \<union> dom \<eta>1 \<union> (\<Union>x\<in>set es'. expr_names x)"] fin1 fin_nes
      obtain \<zeta>1 where z1n: "\<zeta>1 \<notin> dom \<eta>1" and z1ne: "\<zeta>1 \<noteq> \<zeta>" and z1es: "\<forall>x\<in>set es'. \<zeta>1 \<notin> expr_names x" by auto
      from ex_fresh_vname[of "{\<zeta>, \<zeta>1} \<union> dom \<eta>1 \<union> (\<Union>x\<in>set es'. expr_names x)"] fin1 fin_nes
      obtain \<zeta>2 where z2n: "\<zeta>2 \<notin> dom \<eta>1" and z2ne: "\<zeta>2 \<noteq> \<zeta>" and z21: "\<zeta>2 \<noteq> \<zeta>1"
        and z2es: "\<forall>x\<in>set es'. \<zeta>2 \<notin> expr_names x" by auto
      from ex_fresh_vname[of "{\<zeta>, \<zeta>1, \<zeta>2} \<union> dom \<eta>1"] fin1 obtain \<zeta>3 where
        z3n: "\<zeta>3 \<notin> dom \<eta>1" and z3ne: "\<zeta>3 \<noteq> \<zeta>" and z31: "\<zeta>3 \<noteq> \<zeta>1" and z32: "\<zeta>3 \<noteq> \<zeta>2" by auto
      from A3_expr_abstraction(2)[OF Cons.prems(2,3,4) d1 d2 z1n]
      have eq1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar a2), \<Sigma>2a)"
        and wfa1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1)) \<Sigma>1a" and wfa2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2)) \<Sigma>2a"
        and ext1a: "\<Sigma>1 \<sqsubseteq> \<Sigma>1a" and ext2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" by blast+
      from z2n z21 have z2n1: "\<zeta>2 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar a1))" by simp
      from A4_commit_assign_scalar[OF wfa1 wfa2 eq1 _ _ z2n1 c1 c2, of \<zeta>1]
      have eq2: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1'), \<Sigma>1b) \<approx> (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2'), \<Sigma>2b)"
        and wfb1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1')) \<Sigma>1b"
        and wfb2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2')) \<Sigma>2b"
        and ext1b: "\<Sigma>1a \<sqsubseteq> \<Sigma>1b" and ext2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2b" by auto
      have ag1: "denote_vec_assign (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1')) \<Sigma>1b es' = denote_vec_assign \<eta>1 \<Sigma>1b es'"
        using z1es z2es by (intro denote_vec_assign_names_agree) auto
      have ag2: "denote_vec_assign (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2')) \<Sigma>2b es' = denote_vec_assign \<eta>2 \<Sigma>2b es'"
        using z1es z2es by (intro denote_vec_assign_names_agree) auto
      from z3n z31 z32 have z3n2: "\<zeta>3 \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1'))" by simp
      from Cons.IH[OF False wfb1 wfb2 eq2] ag1 ag2 ds1 ds2 z3n2
      have eq3: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1'), \<Sigma>1') \<approx>
                 (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta>3 \<mapsto> VVec as2'), \<Sigma>2')"
        and wfc1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1')) \<Sigma>1'"
        and wfc2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta>3 \<mapsto> VVec as2')) \<Sigma>2'"
        and ext1c: "\<Sigma>1b \<sqsubseteq> \<Sigma>1'" and ext2c: "\<Sigma>2b \<sqsubseteq> \<Sigma>2'" unfolding abs_ok_def by auto
      from nmem z1ne z2ne z3ne have zn3: "\<zeta> \<notin> dom (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1'))" by simp
      have ha1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1')) \<zeta>2 = Some (VScalar a1')" using z32 by auto
      have ha2: "(\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta>3 \<mapsto> VVec as2')) \<zeta>2 = Some (VScalar a2')" using z32 by auto
      have hv1: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1')) \<zeta>3 = Some (VVec as1')" by simp
      have hv2: "(\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta>3 \<mapsto> VVec as2')) \<zeta>3 = Some (VVec as2')" by simp
      from A2_cons_vec[OF wfc1 wfc2 eq3 ha1 ha2 hv1 hv2 zn3]
      have eq4: "(\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1', \<zeta> \<mapsto> VVec (a1' # as1')), \<Sigma>1') \<approx>
                 (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta>3 \<mapsto> VVec as2', \<zeta> \<mapsto> VVec (a2' # as2')), \<Sigma>2')"
        and wfd1: "wf_state (\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1', \<zeta> \<mapsto> VVec (a1' # as1'))) \<Sigma>1'"
        and wfd2: "wf_state (\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta>3 \<mapsto> VVec as2', \<zeta> \<mapsto> VVec (a2' # as2'))) \<Sigma>2'" by blast+
      from A2_forgetting[OF wfd1 wfd2 eq4, of \<zeta>3]
      have eq5: "((\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1', \<zeta> \<mapsto> VVec (a1' # as1')))(\<zeta>3 := None), \<Sigma>1') \<approx>
                 ((\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta>3 \<mapsto> VVec as2', \<zeta> \<mapsto> VVec (a2' # as2')))(\<zeta>3 := None), \<Sigma>2')"
        and wfe1: "wf_state ((\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1', \<zeta> \<mapsto> VVec (a1' # as1')))(\<zeta>3 := None)) \<Sigma>1'"
        and wfe2: "wf_state ((\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta>3 \<mapsto> VVec as2', \<zeta> \<mapsto> VVec (a2' # as2')))(\<zeta>3 := None)) \<Sigma>2'" by blast+
      from A2_forgetting[OF wfe1 wfe2 eq5, of \<zeta>2]
      have eq6: "(((\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1', \<zeta> \<mapsto> VVec (a1' # as1')))(\<zeta>3 := None))(\<zeta>2 := None), \<Sigma>1') \<approx>
                 (((\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta>3 \<mapsto> VVec as2', \<zeta> \<mapsto> VVec (a2' # as2')))(\<zeta>3 := None))(\<zeta>2 := None), \<Sigma>2')"
        and wff1: "wf_state (((\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1', \<zeta> \<mapsto> VVec (a1' # as1')))(\<zeta>3 := None))(\<zeta>2 := None)) \<Sigma>1'"
        and wff2: "wf_state (((\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta>3 \<mapsto> VVec as2', \<zeta> \<mapsto> VVec (a2' # as2')))(\<zeta>3 := None))(\<zeta>2 := None)) \<Sigma>2'" by blast+
      from Cons.prems(4) have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
      from sh_eq_dom[OF sh_eq] z1n z2n z3n have z1n2: "\<eta>2 \<zeta>1 = None" and z2n2: "\<eta>2 \<zeta>2 = None" and z3n2: "\<eta>2 \<zeta>3 = None"
        by (auto simp: domIff)
      have z1n1: "\<eta>1 \<zeta>1 = None" and z2n1: "\<eta>1 \<zeta>2 = None" and z3n1: "\<eta>1 \<zeta>3 = None"
        using z1n z2n z3n by (auto simp: domIff)
      have u1: "((((\<eta>1(\<zeta>1 \<mapsto> VScalar a1, \<zeta>2 \<mapsto> VScalar a1', \<zeta>3 \<mapsto> VVec as1', \<zeta> \<mapsto> VVec (a1' # as1')))(\<zeta>3 := None))(\<zeta>2 := None))(\<zeta>1 := None)) =
                \<eta>1(\<zeta> \<mapsto> VVec (a1' # as1'))"
        using z1n1 z2n1 z3n1 z1ne z2ne z3ne z21 z31 z32 by (intro HOL.ext) (auto simp: fun_upd_def)
      have u2: "((((\<eta>2(\<zeta>1 \<mapsto> VScalar a2, \<zeta>2 \<mapsto> VScalar a2', \<zeta>3 \<mapsto> VVec as2', \<zeta> \<mapsto> VVec (a2' # as2')))(\<zeta>3 := None))(\<zeta>2 := None))(\<zeta>1 := None)) =
                \<eta>2(\<zeta> \<mapsto> VVec (a2' # as2'))"
        using z1n2 z2n2 z3n2 z1ne z2ne z3ne z21 z31 z32 by (intro HOL.ext) (auto simp: fun_upd_def)
      from A2_forgetting[OF wff1 wff2 eq6, of \<zeta>1, unfolded u1 u2] as1 as2
           table_ext_trans[OF table_ext_trans[OF ext1a ext1b] ext1c]
           table_ext_trans[OF table_ext_trans[OF ext2a ext2b] ext2c]
      show "(\<eta>1(\<zeta> \<mapsto> VVec as1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec as2), \<Sigma>2') \<and>
            wf_state (\<eta>1(\<zeta> \<mapsto> VVec as1)) \<Sigma>1' \<and> wf_state (\<eta>2(\<zeta> \<mapsto> VVec as2)) \<Sigma>2' \<and>
            \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
    qed
  qed
qed

lemma A4_stmt_abstraction:
  assumes wf1: "wf_state \<eta>1 \<Sigma>1" and wf2: "wf_state \<eta>2 \<Sigma>2" and eq: "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
  shows "(\<exists>\<eta>1' \<Sigma>1'. denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')) \<longleftrightarrow>
         (\<exists>\<eta>2' \<Sigma>2'. denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2'))"
    and "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1') \<Longrightarrow> denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2') \<Longrightarrow>
         (\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and>
         \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
proof -
  from wf1 have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
  from eq have sh_eq: "sh \<eta>1 = sh \<eta>2" by (simp add: obs_equiv_def obs_def)
  have g1: "(\<exists>\<eta>1' \<Sigma>1'. denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')) \<longleftrightarrow> (\<exists>\<eta>2' \<Sigma>2'. denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2'))"
  proof (cases s)
    case (SAssign x e)
    show ?thesis
    proof (cases e)
      case (EVec es)
      with SAssign show ?thesis
      proof (cases "es = []")
        case True with EVec SAssign show ?thesis by simp
      next
        case False
        from A4_eval_vec_assign_abs[OF False wf1 wf2 eq] False EVec SAssign
        show ?thesis unfolding abs_ok_def
          by (cases "denote_vec_assign \<eta>1 \<Sigma>1 es"; cases "denote_vec_assign \<eta>2 \<Sigma>2 es") auto
      qed
    next
      case (EReal n) with SAssign show ?thesis by simp
    next
      case (EVar y)
      from fun_cong[OF sh_eq, of y] have "(\<exists>v1. \<eta>1 y = Some v1) \<longleftrightarrow> (\<exists>v2. \<eta>2 y = Some v2)"
        by (cases "\<eta>1 y"; cases "\<eta>2 y") (simp_all add: sh_def)
      with EVar SAssign show ?thesis by (cases "\<eta>1 y"; cases "\<eta>2 y") simp_all
    next
      case (EDist \<nu>) with SAssign show ?thesis by (simp add: Let_def split: if_splits)
    next
      case (EOp bop e1 e2)
      from ex_fresh_vname[of "{x} \<union> dom \<eta>1"] fin1 obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>1" and zx: "\<zeta> \<noteq> x" by auto
      show ?thesis
      proof (cases "denote_e \<eta>1 \<Sigma>1 (EOp bop e1 e2)")
        case None
        with A3_expr_abstraction(1)[OF wf1 wf2 eq, of "EOp bop e1 e2"]
        have "denote_e \<eta>2 \<Sigma>2 (EOp bop e1 e2) = None" by (cases "denote_e \<eta>2 \<Sigma>2 (EOp bop e1 e2)") auto
        with None EOp SAssign show ?thesis by simp
      next
        case (Some p1)
        then obtain v1 \<Sigma>1a where d1: "denote_e \<eta>1 \<Sigma>1 (EOp bop e1 e2) = Some (v1, \<Sigma>1a)" by (cases p1) auto
        from A3_expr_abstraction(1)[OF wf1 wf2 eq, of "EOp bop e1 e2"] d1
        obtain v2 \<Sigma>2a where d2: "denote_e \<eta>2 \<Sigma>2 (EOp bop e1 e2) = Some (v2, \<Sigma>2a)" by auto
        from A3_expr_abstraction(2)[OF wf1 wf2 eq d1 d2 zn]
        have eq1: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2a)" by blast
        then have "sh (\<eta>1(\<zeta> \<mapsto> v1)) \<zeta> = sh (\<eta>2(\<zeta> \<mapsto> v2)) \<zeta>" by (simp add: obs_equiv_def obs_def)
        then have shv: "shape_val v1 = shape_val v2" by (simp add: sh_def)
        from d1 obtain w1 \<Sigma>1w u1 \<Sigma>1u where
          d11: "denote_e \<eta>1 \<Sigma>1 e1 = Some (w1, \<Sigma>1w)" and d12: "denote_e \<eta>1 \<Sigma>1w e2 = Some (u1, \<Sigma>1u)"
          and op1: "op_val w1 bop u1 = Some v1" and s1u: "\<Sigma>1u = \<Sigma>1a"
          by (auto split: option.split_asm prod.split_asm)
        from d2 obtain w2 \<Sigma>2w u2 \<Sigma>2u where
          d21: "denote_e \<eta>2 \<Sigma>2 e1 = Some (w2, \<Sigma>2w)" and d22: "denote_e \<eta>2 \<Sigma>2w e2 = Some (u2, \<Sigma>2u)"
          and op2: "op_val w2 bop u2 = Some v2" and s2u: "\<Sigma>2u = \<Sigma>2a"
          by (auto split: option.split_asm prod.split_asm)
        show ?thesis
        proof (cases v1)
          case (VScalar a1)
          with shv obtain a2 where v2e: "v2 = VScalar a2" by (cases v2) simp_all
          with VScalar shv have sha: "shape_scalar a1 = shape_scalar a2" by simp
          show ?thesis
          proof (cases a1)
            case (SReal r) with sha v2e VScalar SAssign EOp d1 d2 show ?thesis by (cases a2) simp_all
          next
            case (SRV X1) with sha v2e VScalar SAssign EOp d1 d2 show ?thesis
              by (cases a2) (auto simp: Let_def split: prod.splits)
          qed
        next
          case (VVec cs1)
          with shv obtain cs2 where v2e: "v2 = VVec cs2" by (cases v2) simp_all
          from op1 VVec op_val_VVec_iff have vo1: "vec_op_scalars w1 bop u1 = Some cs1" by simp
          from op2 v2e op_val_VVec_iff have vo2: "vec_op_scalars w2 bop u2 = Some cs2" by simp
          with VVec v2e EOp SAssign d1 d2 d11 d12 d21 d22 vo1 show ?thesis
            by (auto simp: Let_def split: prod.splits)
        qed
      qed
    qed
  next
    case (SUpdate x bop e)
    show ?thesis
    proof (cases "\<eta>1 x")
      case None
      with fun_cong[OF sh_eq, of x] have "\<eta>2 x = None" by (cases "\<eta>2 x") (simp_all add: sh_def)
      with None SUpdate show ?thesis by simp
    next
      case (Some a1)
      from fun_cong[OF sh_eq, of x] Some obtain a2 where h2: "\<eta>2 x = Some a2"
        by (cases "\<eta>2 x") (simp_all add: sh_def)
      show ?thesis
      proof (cases "denote_e \<eta>1 \<Sigma>1 e")
        case None
        with A3_expr_abstraction(1)[OF wf1 wf2 eq, of e]
        have "denote_e \<eta>2 \<Sigma>2 e = None" by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
        with None Some h2 SUpdate show ?thesis by simp
      next
        case (Some p1)
        then obtain b1 \<Sigma>1a where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (b1, \<Sigma>1a)" by (cases p1) auto
        from A3_expr_abstraction(1)[OF wf1 wf2 eq, of e] d1
        obtain b2 \<Sigma>2a where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (b2, \<Sigma>2a)" by auto
        from ex_fresh_vname[of "{x} \<union> dom \<eta>1"] fin1 obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>1" and zx: "\<zeta> \<noteq> x" by auto
        from A3_expr_abstraction(2)[OF wf1 wf2 eq d1 d2 zn]
        have eq1: "(\<eta>1(\<zeta> \<mapsto> b1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta> \<mapsto> b2), \<Sigma>2a)"
          and wfa1: "wf_state (\<eta>1(\<zeta> \<mapsto> b1)) \<Sigma>1a" and wfa2: "wf_state (\<eta>2(\<zeta> \<mapsto> b2)) \<Sigma>2a" by blast+
        from ex_fresh_vname[of "{x, \<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>' where z'n: "\<zeta>' \<notin> dom (\<eta>1(\<zeta> \<mapsto> b1))" by auto
        have h11: "(\<eta>1(\<zeta> \<mapsto> b1)) x = Some a1" and h12: "(\<eta>2(\<zeta> \<mapsto> b2)) x = Some a2"
          using \<open>\<eta>1 x = Some a1\<close> h2 zx by auto
        have h21: "(\<eta>1(\<zeta> \<mapsto> b1)) \<zeta> = Some b1" and h22: "(\<eta>2(\<zeta> \<mapsto> b2)) \<zeta> = Some b2" by simp_all
        from A3_op_val_computing(1)[OF wfa1 wfa2 eq1 h11 h12 h21 h22 z'n, of bop]
             \<open>\<eta>1 x = Some a1\<close> h2 d1 d2 SUpdate show ?thesis by auto
      qed
    qed
  next
    case (SExpr e)
    from A3_expr_abstraction(1)[OF wf1 wf2 eq, of e] SExpr show ?thesis by auto
  qed
  have g2: "\<forall>\<eta>1' \<Sigma>1' \<eta>2' \<Sigma>2'. denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1') \<longrightarrow> denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2') \<longrightarrow>
         (\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
  proof (cases s)
    case (SAssign x e)
    show ?thesis
    proof (intro allI impI)
      fix \<eta>1' \<Sigma>1' \<eta>2' \<Sigma>2'
      assume ds1: "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')"
         and ds2: "denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2')"
      from ds1 ds2 SAssign have ds1': "denote_s \<eta>1 \<Sigma>1 (SAssign x e) = Some (\<eta>1', \<Sigma>1')"
        and ds2': "denote_s \<eta>2 \<Sigma>2 (SAssign x e) = Some (\<eta>2', \<Sigma>2')" by simp_all
      from sh_eq_dom[OF sh_eq] obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>1" and zn2: "\<zeta> \<notin> dom \<eta>2" and zx: "\<zeta> \<noteq> x"
        using ex_fresh_vname[of "{x} \<union> dom \<eta>1"] fin1 by auto
      show "(\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'"
    proof (cases e)
      case (EVec es)
      with ds1' ds2' obtain as1 as2 where ne: "es \<noteq> []"
        and dv1: "denote_vec_assign \<eta>1 \<Sigma>1 es = Some (as1, \<Sigma>1')" and e1': "\<eta>1' = \<eta>1(x \<mapsto> VVec as1)"
        and dv2: "denote_vec_assign \<eta>2 \<Sigma>2 es = Some (as2, \<Sigma>2')" and e2': "\<eta>2' = \<eta>2(x \<mapsto> VVec as2)"
        by (auto split: if_splits option.split_asm prod.split_asm)
      from A4_eval_vec_assign_abs[OF ne wf1 wf2 eq] dv1 dv2 zn
      have eqv: "(\<eta>1(\<zeta> \<mapsto> VVec as1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> VVec as2), \<Sigma>2')"
        and wfv1: "wf_state (\<eta>1(\<zeta> \<mapsto> VVec as1)) \<Sigma>1'" and wfv2: "wf_state (\<eta>2(\<zeta> \<mapsto> VVec as2)) \<Sigma>2'"
        and ex1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ex2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" unfolding abs_ok_def by auto
      from wf1 have wft1': "wf_table \<Sigma>1'" and wft2': "wf_table \<Sigma>2'"
        using wfv1 wfv2 unfolding wf_state_def by simp_all
      from ne dv1 A1_adequacy_vec_assign[of \<eta>1 \<Sigma>1 es as1 \<Sigma>1']
           E1_eval_vec_assign[OF _ wf1, of es as1 \<Sigma>1'] have ne1: "as1 \<noteq> []" by auto
      from A2_replace_var[OF wf_state_ext[OF wf1 wft1' ex1] wf_state_ext[OF wf2 wft2' ex2] eqv wfv1 wfv2 zn zn2 zx]
           ne1 e1' e2' ex1 ex2 show ?thesis by simp
    next
      case EReal
      with ds1' ds2' have e1': "\<eta>1' = \<eta>1(x \<mapsto> VScalar (SReal (Some (case e of EReal n \<Rightarrow> n))))"
        and e2': "\<eta>2' = \<eta>2(x \<mapsto> VScalar (SReal (Some (case e of EReal n \<Rightarrow> n))))"
        and s1': "\<Sigma>1' = \<Sigma>1" and s2': "\<Sigma>2' = \<Sigma>2" by auto
      from A3_expr_abstraction(2)[OF wf1 wf2 eq, of e _ \<Sigma>1 _ \<Sigma>2 \<zeta>] EReal zn
      have eqv: "(\<eta>1(\<zeta> \<mapsto> VScalar (SReal (Some (case e of EReal n \<Rightarrow> n)))), \<Sigma>1) \<approx>
                 (\<eta>2(\<zeta> \<mapsto> VScalar (SReal (Some (case e of EReal n \<Rightarrow> n)))), \<Sigma>2)"
        and wfv1: "wf_state (\<eta>1(\<zeta> \<mapsto> VScalar (SReal (Some (case e of EReal n \<Rightarrow> n))))) \<Sigma>1"
        and wfv2: "wf_state (\<eta>2(\<zeta> \<mapsto> VScalar (SReal (Some (case e of EReal n \<Rightarrow> n))))) \<Sigma>2" by auto
      from A2_replace_var[OF wf1 wf2 eqv wfv1 wfv2 zn zn2 zx] e1' e2' s1' s2' show ?thesis by simp
    next
      case (EVar y)
      with ds1' ds2' obtain v1 v2 where
        d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1')" and e1': "\<eta>1' = \<eta>1(x \<mapsto> v1)" and
        d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2')" and e2': "\<eta>2' = \<eta>2(x \<mapsto> v2)"
        by (auto split: option.split_asm)
      from A3_expr_abstraction(2)[OF wf1 wf2 eq d1 d2 zn]
      have eqv: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2')"
        and wfv1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1'" and wfv2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'"
        and ex1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ex2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" by blast+
      from wfv1 have nev: "v1 \<noteq> VVec []" by (auto simp: wf_state_def dest!: spec[where x=\<zeta>])
      from wfv1 wfv2 have wft1': "wf_table \<Sigma>1'" and wft2': "wf_table \<Sigma>2'" unfolding wf_state_def by simp_all
      from A2_replace_var[OF wf_state_ext[OF wf1 wft1' ex1] wf_state_ext[OF wf2 wft2' ex2] eqv wfv1 wfv2 zn zn2 zx nev]
           e1' e2' ex1 ex2 show ?thesis by simp
    next
      case (EDist \<nu>)
      with ds1' ds2' obtain v1 v2 where
        d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1')" and e1': "\<eta>1' = \<eta>1(x \<mapsto> v1)" and
        d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2')" and e2': "\<eta>2' = \<eta>2(x \<mapsto> v2)"
        by (auto simp: Let_def split: if_splits option.split_asm)
      from A3_expr_abstraction(2)[OF wf1 wf2 eq d1 d2 zn]
      have eqv: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2')"
        and wfv1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1'" and wfv2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'"
        and ex1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ex2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" by blast+
      from wfv1 have nev: "v1 \<noteq> VVec []" by (auto simp: wf_state_def dest!: spec[where x=\<zeta>])
      from wfv1 wfv2 have wft1': "wf_table \<Sigma>1'" and wft2': "wf_table \<Sigma>2'" unfolding wf_state_def by simp_all
      from A2_replace_var[OF wf_state_ext[OF wf1 wft1' ex1] wf_state_ext[OF wf2 wft2' ex2] eqv wfv1 wfv2 zn zn2 zx nev]
           e1' e2' ex1 ex2 show ?thesis by simp
    next
      case (EOp bop e1 e2)
      with ds1' obtain v1 \<Sigma>1a where d1: "denote_e \<eta>1 \<Sigma>1 (EOp bop e1 e2) = Some (v1, \<Sigma>1a)"
        by (auto split: option.split_asm prod.split_asm)
      from ds2' EOp obtain v2 \<Sigma>2a where d2: "denote_e \<eta>2 \<Sigma>2 (EOp bop e1 e2) = Some (v2, \<Sigma>2a)"
        by (auto split: option.split_asm prod.split_asm)
      from A3_expr_abstraction(2)[OF wf1 wf2 eq d1 d2 zn]
      have eq1: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1a) \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2a)"
        and wfa1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1a" and wfa2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2a"
        and ex1a: "\<Sigma>1 \<sqsubseteq> \<Sigma>1a" and ex2a: "\<Sigma>2 \<sqsubseteq> \<Sigma>2a" by blast+
      from eq1 have "sh (\<eta>1(\<zeta> \<mapsto> v1)) \<zeta> = sh (\<eta>2(\<zeta> \<mapsto> v2)) \<zeta>" by (simp add: obs_equiv_def obs_def)
      then have shv: "shape_val v1 = shape_val v2" by (simp add: sh_def)
      show ?thesis
      proof (cases "is_real_val v1")
        case True
        with shv have rv2: "is_real_val v2"
          by (cases v1 rule: is_real_val.cases; cases v2 rule: is_real_val.cases) auto
        with True ds1' ds2' EOp d1 d2 have e1': "\<eta>1' = \<eta>1(x \<mapsto> v1)" "\<Sigma>1' = \<Sigma>1a"
          and e2': "\<eta>2' = \<eta>2(x \<mapsto> v2)" "\<Sigma>2' = \<Sigma>2a" by auto
        from wfa1 wfa2 have wft1a: "wf_table \<Sigma>1a" and wft2a: "wf_table \<Sigma>2a" unfolding wf_state_def by simp_all
        from wfa1 have nev: "v1 \<noteq> VVec []" by (auto simp: wf_state_def dest!: spec[where x=\<zeta>])
        from A2_replace_var[OF wf_state_ext[OF wf1 wft1a ex1a] wf_state_ext[OF wf2 wft2a ex2a]
                               eq1 wfa1 wfa2 zn zn2 zx nev] e1' e2' ex1a ex2a show ?thesis by simp
      next
        case False
        with shv have nrv2: "\<not> is_real_val v2"
          by (cases v1 rule: is_real_val.cases; cases v2 rule: is_real_val.cases) auto
        show ?thesis
        proof (cases v1)
          case (VScalar a1)
          with False obtain X1 where a1e: "a1 = SRV X1" by (cases a1) auto
          from VScalar shv obtain a2 where v2e: "v2 = VScalar a2" by (cases v2) simp_all
          with nrv2 obtain X2 where a2e: "a2 = SRV X2" by (cases a2) auto
          from ex_fresh_vname[of "{x, \<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>' where
            z'n: "\<zeta>' \<notin> dom (\<eta>1(\<zeta> \<mapsto> v1))" and z'x: "\<zeta>' \<noteq> x" and z'z: "\<zeta>' \<noteq> \<zeta>" by auto
          from ds1' EOp d1 VScalar a1e obtain a1' where
            r1: "reprep_scalar \<Sigma>1a a1 = (a1', \<Sigma>1')" and e1': "\<eta>1' = \<eta>1(x \<mapsto> VScalar a1')"
            by (auto simp: Let_def)
          from ds2' EOp d2 v2e a2e obtain a2' where
            r2: "reprep_scalar \<Sigma>2a a2 = (a2', \<Sigma>2')" and e2': "\<eta>2' = \<eta>2(x \<mapsto> VScalar a2')"
            by (auto simp: Let_def)
          have h1s: "(\<eta>1(\<zeta> \<mapsto> v1)) \<zeta> = Some (VScalar a1)" using VScalar by simp
          have h2s: "(\<eta>2(\<zeta> \<mapsto> v2)) \<zeta> = Some (VScalar a2)" using v2e by simp
          from A4_reprep_scalar[OF wfa1 wfa2 eq1 h1s h2s z'n r1 r2]
          have eq2: "(\<eta>1(\<zeta> \<mapsto> v1, \<zeta>' \<mapsto> VScalar a1'), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2, \<zeta>' \<mapsto> VScalar a2'), \<Sigma>2')"
            and wfb1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1, \<zeta>' \<mapsto> VScalar a1')) \<Sigma>1'"
            and wfb2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2, \<zeta>' \<mapsto> VScalar a2')) \<Sigma>2'"
            and ex1b: "\<Sigma>1a \<sqsubseteq> \<Sigma>1'" and ex2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2'" by blast+
          from A2_forgetting[OF wfb1 wfb2 eq2, of \<zeta>]
          have eq3: "((\<eta>1(\<zeta> \<mapsto> v1, \<zeta>' \<mapsto> VScalar a1'))(\<zeta> := None), \<Sigma>1') \<approx>
                     ((\<eta>2(\<zeta> \<mapsto> v2, \<zeta>' \<mapsto> VScalar a2'))(\<zeta> := None), \<Sigma>2')"
            and wfc1: "wf_state ((\<eta>1(\<zeta> \<mapsto> v1, \<zeta>' \<mapsto> VScalar a1'))(\<zeta> := None)) \<Sigma>1'"
            and wfc2: "wf_state ((\<eta>2(\<zeta> \<mapsto> v2, \<zeta>' \<mapsto> VScalar a2'))(\<zeta> := None)) \<Sigma>2'" by blast+
          have u1: "((\<eta>1(\<zeta> \<mapsto> v1, \<zeta>' \<mapsto> VScalar a1'))(\<zeta> := None)) = \<eta>1(\<zeta>' \<mapsto> VScalar a1')"
            using zn z'z by (intro HOL.ext) (auto simp: fun_upd_def domIff)
          have u2: "((\<eta>2(\<zeta> \<mapsto> v2, \<zeta>' \<mapsto> VScalar a2'))(\<zeta> := None)) = \<eta>2(\<zeta>' \<mapsto> VScalar a2')"
            using zn2 z'z by (intro HOL.ext) (auto simp: fun_upd_def domIff)
          from z'n z'z have z'n1: "\<zeta>' \<notin> dom \<eta>1" by simp
          from sh_eq_dom[OF sh_eq] z'n1 have z'n2: "\<zeta>' \<notin> dom \<eta>2" by simp
          from table_ext_trans[OF ex1a ex1b] table_ext_trans[OF ex2a ex2b] wfc1 wfc2
          have wft1': "wf_table \<Sigma>1'" and wft2': "wf_table \<Sigma>2'" and ex1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ex2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'"
            unfolding wf_state_def by simp_all
          from A2_replace_var[OF wf_state_ext[OF wf1 wft1' ex1] wf_state_ext[OF wf2 wft2' ex2]
                                 eq3[unfolded u1 u2] wfc1[unfolded u1] wfc2[unfolded u2] z'n1 z'n2 z'x]
               e1' e2' ex1 ex2 show ?thesis by simp
        next
          case (VVec cs1)
          with shv obtain cs2 where v2e: "v2 = VVec cs2" by (cases v2) simp_all
          from wfa1 VVec have ne1: "cs1 \<noteq> []" by (auto simp: wf_state_def dest!: spec[where x=\<zeta>])
          from d1 obtain w1 \<Sigma>1w u1 \<Sigma>1u where
            d11: "denote_e \<eta>1 \<Sigma>1 e1 = Some (w1, \<Sigma>1w)" and d12: "denote_e \<eta>1 \<Sigma>1w e2 = Some (u1, \<Sigma>1u)"
            and op1: "op_val w1 bop u1 = Some v1" and s1u: "\<Sigma>1u = \<Sigma>1a"
            by (auto split: option.split_asm prod.split_asm)
          from d2 obtain w2 \<Sigma>2w u2 \<Sigma>2u where
            d21: "denote_e \<eta>2 \<Sigma>2 e1 = Some (w2, \<Sigma>2w)" and d22: "denote_e \<eta>2 \<Sigma>2w e2 = Some (u2, \<Sigma>2u)"
            and op2: "op_val w2 bop u2 = Some v2" and s2u: "\<Sigma>2u = \<Sigma>2a"
            by (auto split: option.split_asm prod.split_asm)
          from ds1' EOp d1 d11 d12 op1 s1u VVec op_val_VVec_iff obtain cs1' where
            rv1: "reprep_vec \<Sigma>1a cs1 = (cs1', \<Sigma>1')" and e1': "\<eta>1' = \<eta>1(x \<mapsto> VVec cs1')"
            by (auto split: prod.split_asm)
          from ds2' EOp d2 d21 d22 op2 s2u v2e op_val_VVec_iff obtain cs2' where
            rv2: "reprep_vec \<Sigma>2a cs2 = (cs2', \<Sigma>2')" and e2': "\<eta>2' = \<eta>2(x \<mapsto> VVec cs2')"
            by (auto split: prod.split_asm)
          from ex_fresh_vname[of "{x, \<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>' where
            z'n: "\<zeta>' \<notin> dom (\<eta>1(\<zeta> \<mapsto> v1))" and z'x: "\<zeta>' \<noteq> x" and z'z: "\<zeta>' \<noteq> \<zeta>" by auto
          have h1v: "(\<eta>1(\<zeta> \<mapsto> v1)) \<zeta> = Some (VVec cs1)" using VVec by simp
          have h2v: "(\<eta>2(\<zeta> \<mapsto> v2)) \<zeta> = Some (VVec cs2)" using v2e by simp
          from A4_reprep_vec[OF ne1 wfa1 wfa2 eq1 h1v h2v z'n rv1 rv2]
          have eq2: "(\<eta>1(\<zeta> \<mapsto> v1, \<zeta>' \<mapsto> VVec cs1'), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2, \<zeta>' \<mapsto> VVec cs2'), \<Sigma>2')"
            and wfb1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1, \<zeta>' \<mapsto> VVec cs1')) \<Sigma>1'"
            and wfb2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2, \<zeta>' \<mapsto> VVec cs2')) \<Sigma>2'"
            and ex1b: "\<Sigma>1a \<sqsubseteq> \<Sigma>1'" and ex2b: "\<Sigma>2a \<sqsubseteq> \<Sigma>2'" by blast+
          from A2_forgetting[OF wfb1 wfb2 eq2, of \<zeta>]
          have eq3: "((\<eta>1(\<zeta> \<mapsto> v1, \<zeta>' \<mapsto> VVec cs1'))(\<zeta> := None), \<Sigma>1') \<approx>
                     ((\<eta>2(\<zeta> \<mapsto> v2, \<zeta>' \<mapsto> VVec cs2'))(\<zeta> := None), \<Sigma>2')"
            and wfc1: "wf_state ((\<eta>1(\<zeta> \<mapsto> v1, \<zeta>' \<mapsto> VVec cs1'))(\<zeta> := None)) \<Sigma>1'"
            and wfc2: "wf_state ((\<eta>2(\<zeta> \<mapsto> v2, \<zeta>' \<mapsto> VVec cs2'))(\<zeta> := None)) \<Sigma>2'" by blast+
          have u1: "((\<eta>1(\<zeta> \<mapsto> v1, \<zeta>' \<mapsto> VVec cs1'))(\<zeta> := None)) = \<eta>1(\<zeta>' \<mapsto> VVec cs1')"
            using zn z'z by (intro HOL.ext) (auto simp: fun_upd_def domIff)
          have u2: "((\<eta>2(\<zeta> \<mapsto> v2, \<zeta>' \<mapsto> VVec cs2'))(\<zeta> := None)) = \<eta>2(\<zeta>' \<mapsto> VVec cs2')"
            using zn2 z'z by (intro HOL.ext) (auto simp: fun_upd_def domIff)
          from z'n z'z have z'n1: "\<zeta>' \<notin> dom \<eta>1" by simp
          from sh_eq_dom[OF sh_eq] z'n1 have z'n2: "\<zeta>' \<notin> dom \<eta>2" by simp
          from table_ext_trans[OF ex1a ex1b] table_ext_trans[OF ex2a ex2b] wfc1 wfc2
          have wft1': "wf_table \<Sigma>1'" and wft2': "wf_table \<Sigma>2'" and ex1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ex2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'"
            unfolding wf_state_def by simp_all
          from wfc1[unfolded u1] have ne1': "VVec cs1' \<noteq> VVec []"
            by (auto simp: wf_state_def dest!: spec[where x=\<zeta>'])
          from A2_replace_var[OF wf_state_ext[OF wf1 wft1' ex1] wf_state_ext[OF wf2 wft2' ex2]
                                 eq3[unfolded u1 u2] wfc1[unfolded u1] wfc2[unfolded u2] z'n1 z'n2 z'x ne1']
               e1' e2' ex1 ex2 show ?thesis by simp
        qed
      qed
    qed
    qed
  next
    case (SUpdate x bop e)
    show ?thesis
    proof (intro allI impI)
      fix \<eta>1' \<Sigma>1' \<eta>2' \<Sigma>2'
      assume ds1: "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')"
         and ds2: "denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2')"
    from ds1 SUpdate obtain a1 b1 u1 where
      hx1: "\<eta>1 x = Some a1" and d1: "denote_e \<eta>1 \<Sigma>1 e = Some (b1, \<Sigma>1')"
      and op1: "op_val a1 bop b1 = Some u1" and e1': "\<eta>1' = \<eta>1(x \<mapsto> u1)"
      by (cases "\<eta>1 x"; cases "denote_e \<eta>1 \<Sigma>1 e") (auto split: option.split_asm)
    from ds2 SUpdate obtain a2 b2 u2 where
      hx2: "\<eta>2 x = Some a2" and d2: "denote_e \<eta>2 \<Sigma>2 e = Some (b2, \<Sigma>2')"
      and op2: "op_val a2 bop b2 = Some u2" and e2': "\<eta>2' = \<eta>2(x \<mapsto> u2)"
      by (cases "\<eta>2 x"; cases "denote_e \<eta>2 \<Sigma>2 e") (auto split: option.split_asm)
    from ex_fresh_vname[of "{x} \<union> dom \<eta>1"] fin1 obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>1" and zx: "\<zeta> \<noteq> x" by auto
    from ex_fresh_vname[of "{x, \<zeta>} \<union> dom \<eta>1"] fin1 obtain \<zeta>' where
      z'n: "\<zeta>' \<notin> dom \<eta>1" and z'x: "\<zeta>' \<noteq> x" and z'z: "\<zeta>' \<noteq> \<zeta>" by auto
    from A3_expr_abstraction(2)[OF wf1 wf2 eq d1 d2 zn]
    have eq1: "(\<eta>1(\<zeta> \<mapsto> b1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> b2), \<Sigma>2')"
      and wfa1: "wf_state (\<eta>1(\<zeta> \<mapsto> b1)) \<Sigma>1'" and wfa2: "wf_state (\<eta>2(\<zeta> \<mapsto> b2)) \<Sigma>2'"
      and ex1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ex2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" by blast+
    from z'n z'z have z'n1: "\<zeta>' \<notin> dom (\<eta>1(\<zeta> \<mapsto> b1))" by simp
    have h11: "(\<eta>1(\<zeta> \<mapsto> b1)) x = Some a1" and h12: "(\<eta>2(\<zeta> \<mapsto> b2)) x = Some a2" using hx1 hx2 zx by auto
    have h21: "(\<eta>1(\<zeta> \<mapsto> b1)) \<zeta> = Some b1" and h22: "(\<eta>2(\<zeta> \<mapsto> b2)) \<zeta> = Some b2" by simp_all
    from A3_op_val_computing(2)[OF wfa1 wfa2 eq1 h11 h12 h21 h22 z'n1 op1 op2]
    have eq2: "(\<eta>1(\<zeta> \<mapsto> b1, \<zeta>' \<mapsto> u1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> b2, \<zeta>' \<mapsto> u2), \<Sigma>2')"
      and wfb1: "wf_state (\<eta>1(\<zeta> \<mapsto> b1, \<zeta>' \<mapsto> u1)) \<Sigma>1'"
      and wfb2: "wf_state (\<eta>2(\<zeta> \<mapsto> b2, \<zeta>' \<mapsto> u2)) \<Sigma>2'" by blast+
    from A2_forgetting[OF wfb1 wfb2 eq2, of \<zeta>]
    have eq3: "((\<eta>1(\<zeta> \<mapsto> b1, \<zeta>' \<mapsto> u1))(\<zeta> := None), \<Sigma>1') \<approx> ((\<eta>2(\<zeta> \<mapsto> b2, \<zeta>' \<mapsto> u2))(\<zeta> := None), \<Sigma>2')"
      and wfc1: "wf_state ((\<eta>1(\<zeta> \<mapsto> b1, \<zeta>' \<mapsto> u1))(\<zeta> := None)) \<Sigma>1'"
      and wfc2: "wf_state ((\<eta>2(\<zeta> \<mapsto> b2, \<zeta>' \<mapsto> u2))(\<zeta> := None)) \<Sigma>2'" by blast+
    from sh_eq_dom[OF sh_eq] zn z'n have zn2: "\<zeta> \<notin> dom \<eta>2" and z'n2: "\<zeta>' \<notin> dom \<eta>2" by auto
    have u1: "((\<eta>1(\<zeta> \<mapsto> b1, \<zeta>' \<mapsto> u1))(\<zeta> := None)) = \<eta>1(\<zeta>' \<mapsto> u1)"
      using zn z'z by (intro HOL.ext) (auto simp: fun_upd_def domIff)
    have u2: "((\<eta>2(\<zeta> \<mapsto> b2, \<zeta>' \<mapsto> u2))(\<zeta> := None)) = \<eta>2(\<zeta>' \<mapsto> u2)"
      using zn2 z'z by (intro HOL.ext) (auto simp: fun_upd_def domIff)
    from wfc1[unfolded u1] have nev: "u1 \<noteq> VVec []" and wft1': "wf_table \<Sigma>1'"
      by (auto simp: wf_state_def dest!: spec[where x=\<zeta>'])
    from wfc2 have wft2': "wf_table \<Sigma>2'" unfolding wf_state_def by simp
    from A2_replace_var[OF wf_state_ext[OF wf1 wft1' ex1] wf_state_ext[OF wf2 wft2' ex2]
                           eq3[unfolded u1 u2] wfc1[unfolded u1] wfc2[unfolded u2] z'n z'n2 z'x nev]
         e1' e2' ex1 ex2 show "(\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
    qed
  next
    case (SExpr e)
    show ?thesis
    proof (intro allI impI)
      fix \<eta>1' \<Sigma>1' \<eta>2' \<Sigma>2'
      assume ds1: "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')"
         and ds2: "denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2')"
    from ds1 SExpr obtain v1 where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1')" and e1': "\<eta>1' = \<eta>1"
      by (cases "denote_e \<eta>1 \<Sigma>1 e") auto
    from ds2 SExpr obtain v2 where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2')" and e2': "\<eta>2' = \<eta>2"
      by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
    from ex_fresh_vname[of "dom \<eta>1"] fin1 obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>1" by blast
    from sh_eq_dom[OF sh_eq] zn have zn2: "\<zeta> \<notin> dom \<eta>2" by simp
    from A3_expr_abstraction(2)[OF wf1 wf2 eq d1 d2 zn]
    have eq1: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2')"
      and wfa1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1'" and wfa2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'"
      and ex1: "\<Sigma>1 \<sqsubseteq> \<Sigma>1'" and ex2: "\<Sigma>2 \<sqsubseteq> \<Sigma>2'" by blast+
    have u1: "((\<eta>1(\<zeta> \<mapsto> v1))(\<zeta> := None)) = \<eta>1" using zn by (intro HOL.ext) (auto simp: fun_upd_def domIff)
    have u2: "((\<eta>2(\<zeta> \<mapsto> v2))(\<zeta> := None)) = \<eta>2" using zn2 by (intro HOL.ext) (auto simp: fun_upd_def domIff)
    from A2_forgetting[OF wfa1 wfa2 eq1, of \<zeta>, unfolded u1 u2] e1' e2' ex1 ex2
    show "(\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by simp
    qed
  qed
  from g1 g2 show "(\<exists>\<eta>1' \<Sigma>1'. denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')) \<longleftrightarrow> (\<exists>\<eta>2' \<Sigma>2'. denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2'))"
        and "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1') \<Longrightarrow> denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2') \<Longrightarrow>
             (\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2') \<and> wf_state \<eta>1' \<Sigma>1' \<and> wf_state \<eta>2' \<Sigma>2' \<and> \<Sigma>1 \<sqsubseteq> \<Sigma>1' \<and> \<Sigma>2 \<sqsubseteq> \<Sigma>2'" by blast+
qed

lemma A4_prog_abstraction:
  assumes "wf_state \<eta>1 \<Sigma>1" "wf_state \<eta>2 \<Sigma>2" "(\<eta>1, \<Sigma>1) \<approx> (\<eta>2, \<Sigma>2)"
  shows "denote_p \<eta>1 \<Sigma>1 p = denote_p \<eta>2 \<Sigma>2 p"
  using assms
proof (induction p arbitrary: \<eta>1 \<Sigma>1 \<eta>2 \<Sigma>2)
  case (PReturn e)
  from PReturn.prems(1) have fin1: "finite (dom \<eta>1)" unfolding wf_state_def by simp
  from ex_fresh_vname[of "dom \<eta>1"] fin1 obtain \<zeta> where zn: "\<zeta> \<notin> dom \<eta>1" by blast
  show ?case
  proof (cases "denote_e \<eta>1 \<Sigma>1 e")
    case None
    with A3_expr_abstraction(1)[OF PReturn.prems, of e]
    have "denote_e \<eta>2 \<Sigma>2 e = None" by (cases "denote_e \<eta>2 \<Sigma>2 e") auto
    with None show ?thesis by simp
  next
    case (Some p1)
    then obtain v1 \<Sigma>1' where d1: "denote_e \<eta>1 \<Sigma>1 e = Some (v1, \<Sigma>1')" by (cases p1) auto
    from A3_expr_abstraction(1)[OF PReturn.prems, of e] d1
    obtain v2 \<Sigma>2' where d2: "denote_e \<eta>2 \<Sigma>2 e = Some (v2, \<Sigma>2')" by auto
    from A3_expr_abstraction(2)[OF PReturn.prems d1 d2 zn]
    have eq1: "(\<eta>1(\<zeta> \<mapsto> v1), \<Sigma>1') \<approx> (\<eta>2(\<zeta> \<mapsto> v2), \<Sigma>2')"
      and wfa1: "wf_state (\<eta>1(\<zeta> \<mapsto> v1)) \<Sigma>1'" and wfa2: "wf_state (\<eta>2(\<zeta> \<mapsto> v2)) \<Sigma>2'" by blast+
    from eq1 have "sh (\<eta>1(\<zeta> \<mapsto> v1)) \<zeta> = sh (\<eta>2(\<zeta> \<mapsto> v2)) \<zeta>" by (simp add: obs_equiv_def obs_def)
    then have shv: "shape_val v1 = shape_val v2" by (simp add: sh_def)
    show ?thesis
    proof (cases v1)
      case (VVec _) with shv d1 d2 show ?thesis by (cases v2) simp_all
    next
      case (VScalar a1)
      with shv obtain a2 where v2e: "v2 = VScalar a2" and sha: "shape_scalar a1 = shape_scalar a2"
        by (cases v2) simp_all
      show ?thesis
      proof (cases a1)
        case (SReal r) with sha d1 d2 VScalar v2e show ?thesis by (cases a2) simp_all
      next
        case (SRV X1)
        with sha obtain X2 where a2e: "a2 = SRV X2" by (cases a2) simp_all
        have h1: "(\<eta>1(\<zeta> \<mapsto> v1)) \<zeta> = Some (VScalar (SRV X1))" using VScalar SRV by simp
        have h2: "(\<eta>2(\<zeta> \<mapsto> v2)) \<zeta> = Some (VScalar (SRV X2))" using v2e a2e by simp
        from out_law_eq_of_obs_equiv[OF wfa1 wfa2 eq1 h1 h2] SRV a2e
        have "out_law \<Sigma>1' a1 = out_law \<Sigma>2' a2" by simp
        with d1 d2 VScalar v2e show ?thesis by simp
      qed
    qed
  qed
next
  case (PSeq s p)
  show ?case
  proof (cases "denote_s \<eta>1 \<Sigma>1 s")
    case None
    with A4_stmt_abstraction(1)[OF PSeq.prems, of s]
    have "denote_s \<eta>2 \<Sigma>2 s = None" by (cases "denote_s \<eta>2 \<Sigma>2 s") auto
    with None show ?thesis by simp
  next
    case (Some st1)
    then obtain \<eta>1' \<Sigma>1' where ds1: "denote_s \<eta>1 \<Sigma>1 s = Some (\<eta>1', \<Sigma>1')" by (cases st1) auto
    from A4_stmt_abstraction(1)[OF PSeq.prems, of s] ds1
    obtain \<eta>2' \<Sigma>2' where ds2: "denote_s \<eta>2 \<Sigma>2 s = Some (\<eta>2', \<Sigma>2')" by auto
    from A4_stmt_abstraction(2)[OF PSeq.prems ds1 ds2]
    have eq': "(\<eta>1', \<Sigma>1') \<approx> (\<eta>2', \<Sigma>2')" and wf1': "wf_state \<eta>1' \<Sigma>1'" and wf2': "wf_state \<eta>2' \<Sigma>2'" by blast+
    from PSeq.IH[OF wf1' wf2' eq'] ds1 ds2 show ?thesis by simp
  qed
qed

section \<open>A5: Lifted Denotation on Observations and Compositionality\<close>

definition wf_obs :: "state_shape \<times> (pos \<Rightarrow> real_err) measure \<Rightarrow> bool" where
  "wf_obs ob \<longleftrightarrow> (\<exists>\<eta> \<Sigma>. wf_state \<eta> \<Sigma> \<and> obs (\<eta>, \<Sigma>) = ob)"

definition pick_state :: "state_shape \<times> (pos \<Rightarrow> real_err) measure \<Rightarrow> val_env \<times> law_table" where
  "pick_state ob = (SOME st. wf_state (fst st) (snd st) \<and> obs st = ob)"

lemma pick_state_spec:
  assumes "wf_obs ob"
  shows "wf_state (fst (pick_state ob)) (snd (pick_state ob)) \<and> obs (pick_state ob) = ob"
  unfolding pick_state_def using assms unfolding wf_obs_def
  by (metis (mono_tags, lifting) fst_conv snd_conv someI_ex)

definition denote_s_sharp ::
  "stmt \<Rightarrow> state_shape \<times> (pos \<Rightarrow> real_err) measure \<Rightarrow> (state_shape \<times> (pos \<Rightarrow> real_err) measure) option" where
  "denote_s_sharp s ob =
     (if wf_obs ob then map_option obs (denote_s (fst (pick_state ob)) (snd (pick_state ob)) s) else None)"

definition denote_p_sharp ::
  "prog \<Rightarrow> state_shape \<times> (pos \<Rightarrow> real_err) measure \<Rightarrow> real_err measure option" where
  "denote_p_sharp p ob =
     (if wf_obs ob then denote_p (fst (pick_state ob)) (snd (pick_state ob)) p else None)"

lemma A5_lifted_denote_s:
  assumes wf: "wf_state \<eta> \<Sigma>"
  shows "denote_s_sharp s (obs (\<eta>, \<Sigma>)) = map_option obs (denote_s \<eta> \<Sigma> s)"
proof -
  let ?ob = "obs (\<eta>, \<Sigma>)"
  from wf have wfo: "wf_obs ?ob" unfolding wf_obs_def by blast
  from pick_state_spec[OF wfo] obtain \<eta>0 \<Sigma>0 where
    p_eq: "pick_state ?ob = (\<eta>0, \<Sigma>0)" and wf0: "wf_state \<eta>0 \<Sigma>0" and eq0: "(\<eta>0, \<Sigma>0) \<approx> (\<eta>, \<Sigma>)"
    by (cases "pick_state ?ob") (auto simp: obs_equiv_def)
  show ?thesis
  proof (cases "denote_s \<eta>0 \<Sigma>0 s")
    case None
    with A4_stmt_abstraction(1)[OF wf0 wf eq0, of s]
    have "denote_s \<eta> \<Sigma> s = None" by (cases "denote_s \<eta> \<Sigma> s") auto
    with wfo p_eq None show ?thesis by (simp add: denote_s_sharp_def)
  next
    case (Some st0)
    then obtain \<eta>0' \<Sigma>0' where ds0: "denote_s \<eta>0 \<Sigma>0 s = Some (\<eta>0', \<Sigma>0')" by (cases st0) auto
    from A4_stmt_abstraction(1)[OF wf0 wf eq0, of s] ds0
    obtain \<eta>' \<Sigma>' where ds: "denote_s \<eta> \<Sigma> s = Some (\<eta>', \<Sigma>')" by auto
    from A4_stmt_abstraction(2)[OF wf0 wf eq0 ds0 ds]
    have "obs (\<eta>0', \<Sigma>0') = obs (\<eta>', \<Sigma>')" by (simp add: obs_equiv_def)
    with wfo p_eq ds0 ds show ?thesis by (simp add: denote_s_sharp_def)
  qed
qed

lemma A5_lifted_denote_p:
  assumes wf: "wf_state \<eta> \<Sigma>"
  shows "denote_p_sharp p (obs (\<eta>, \<Sigma>)) = denote_p \<eta> \<Sigma> p"
proof -
  let ?ob = "obs (\<eta>, \<Sigma>)"
  from wf have wfo: "wf_obs ?ob" unfolding wf_obs_def by blast
  from pick_state_spec[OF wfo] obtain \<eta>0 \<Sigma>0 where
    p_eq: "pick_state ?ob = (\<eta>0, \<Sigma>0)" and wf0: "wf_state \<eta>0 \<Sigma>0" and eq0: "(\<eta>0, \<Sigma>0) \<approx> (\<eta>, \<Sigma>)"
    by (cases "pick_state ?ob") (auto simp: obs_equiv_def)
  from A4_prog_abstraction[OF wf0 wf eq0, of p] wfo p_eq show ?thesis
    by (simp add: denote_p_sharp_def)
qed

lemma A5_lifted_seq:
  assumes wfo: "wf_obs ob"
  shows "denote_p_sharp (PSeq s p) ob = Option.bind (denote_s_sharp s ob) (denote_p_sharp p)"
proof -
  from pick_state_spec[OF wfo] obtain \<eta> \<Sigma> where
    wf: "wf_state \<eta> \<Sigma>" and ob_eq: "ob = obs (\<eta>, \<Sigma>)"
    by (cases "pick_state ob") auto
  show ?thesis
  proof (cases "denote_s \<eta> \<Sigma> s")
    case None
    then show ?thesis unfolding ob_eq using A5_lifted_denote_s[OF wf, of s] A5_lifted_denote_p[OF wf, of "PSeq s p"]
      by simp
  next
    case (Some st')
    then obtain \<eta>' \<Sigma>' where ds: "denote_s \<eta> \<Sigma> s = Some (\<eta>', \<Sigma>')" by (cases st') auto
    have eq_refl: "(\<eta>, \<Sigma>) \<approx> (\<eta>, \<Sigma>)" by (simp add: obs_equiv_def)
    from A4_stmt_abstraction(2)[OF wf wf eq_refl ds ds] have wf': "wf_state \<eta>' \<Sigma>'" by blast
    show ?thesis unfolding ob_eq
      using ds A5_lifted_denote_s[OF wf, of s] A5_lifted_denote_p[OF wf, of "PSeq s p"]
            A5_lifted_denote_p[OF wf', of p] by simp
  qed
qed

end
