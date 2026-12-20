theory ElaborateProofs
  imports Elaborate SourceParserProofs MLIRParserProofs
begin

section \<open>SSA Name and Type Helpers\<close>

lemma print_nat_inj:
  "print_nat i = print_nat j \<Longrightarrow> i = j"
  by (metis nat_of_digits_print_nat)

lemma is_digit_imp_is_ssa_char:
  "is_digit_char c \<Longrightarrow> is_ssa_char c"
  by (simp add: is_ssa_char_def)

lemma wf_ssa_name_print_nat[simp]:
  "wf_ssa_name (print_nat i)"
  using print_nat_nonempty[of i] print_nat_digits[of i]
  by (auto simp: wf_ssa_name_def list_all_iff is_digit_imp_is_ssa_char)

lemma T_op_wf_ty:
  assumes "wf_ty \<tau>1" "wf_ty \<tau>2" "T_op bop \<tau>1 \<tau>2 = Some res_\<tau>"
  shows "wf_ty res_\<tau>"
  using assms
  by (cases bop; cases \<tau>1; cases \<tau>2) (auto split: if_splits)

lemma T_op_sym_op_val:
  assumes "T_op bop \<tau>1 \<tau>2 = Some res_\<tau>"
    and "sym_val_has_type n sv1 \<tau>1"
    and "sym_val_has_type n sv2 \<tau>2"
  shows "\<exists>sv'. sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 = Some (res_\<tau>, sv') \<and> sym_val_has_type n sv' res_\<tau>"
proof -
  from assms(2,3) obtain sv' where
    sop: "sym_op_val \<tau>1 sv1 bop \<tau>2 sv2 = Some (res_\<tau>, sv')"
    using assms(1)
    by (cases bop; cases \<tau>1; cases \<tau>2; cases sv1; cases sv2)
       (auto simp: sym_op_val_def list_all2_lengthD split: if_splits)
  from sym_op_val_sound[OF sop assms(2,3)] sop
  show ?thesis by blast
qed

section \<open>Completeness of Elaboration for Model B Well-Typed Programs\<close>

lemma elab_emit_expr_preserves_slots:
  "elab_emit_expr e st = Inr (ssa, \<tau>, st') \<Longrightarrow> elab_slots st' = elab_slots st"
  and elab_emit_vec_elems_preserves_slots:
  "elab_emit_vec_elems es st = Inr (vals, \<alpha>s, st') \<Longrightarrow> elab_slots st' = elab_slots st"
proof (induction e st and es st arbitrary: ssa \<tau> st' and vals \<alpha>s st'
       rule: elab_emit_expr_elab_emit_vec_elems.induct)
  case (1 r st)
  then show ?case by (auto simp: elab_fresh_def elab_emit_def Let_def)
next
  case (2 name st)
  then show ?case
    by (auto simp: elab_fresh_def elab_emit_def Let_def split: option.splits)
next
  case (3 law st)
  then show ?case by (auto simp: elab_fresh_def elab_emit_def Let_def)
next
  case (4 e st)
  then show ?case
    by (auto simp: bind_res_def elab_fresh_def elab_emit_def Let_def
             split: sum.splits if_splits)
next
  case (5 bop e1 e2 st)
  then show ?case
    by (auto simp: bind_res_def elab_emit_op_def elab_fresh_def elab_emit_def Let_def
             split: sum.splits option.splits)
next
  case (6 es st)
  then show ?case
    by (auto simp: bind_res_def elab_fresh_def elab_emit_def Let_def
             split: if_splits sum.splits)
next
  case (7 st)
  then show ?case by simp
next
  case (8 e es st)
  then show ?case
    by (auto simp: bind_res_def split: sum.splits ty.splits)
qed

lemma elab_emit_expr_complete:
  assumes "has_type_e \<Gamma> (interp_expr L e) \<tau>"
    and "\<forall>x. \<Gamma> x = map_option snd (elab_slots st x)"
  shows "\<exists>ssa st'. elab_emit_expr e st = Inr (ssa, \<tau>, st') \<and> elab_slots st' = elab_slots st"
  using assms
proof (induction e arbitrary: \<tau> st)
  case (AEReal r)
  from AEReal.prems(1) have "has_type_e \<Gamma> (EReal (of_rat r)) \<tau>" by simp
  then have "\<tau> = TScalar TReal"
    by (cases rule: has_type_e.cases) auto
  then show ?case
    by (simp add: elab_fresh_def elab_emit_def Let_def)
next
  case (AEVar x)
  from AEVar.prems(1) have "has_type_e \<Gamma> (EVar x) \<tau>" by simp
  then have gx: "\<Gamma> x = Some \<tau>"
    by (cases rule: has_type_e.cases) auto
  with AEVar.prems(2) obtain slot where "elab_slots st x = Some (slot, \<tau>)"
    by (auto dest!: spec[where x=x])
  then show ?case
    by (simp add: elab_fresh_def elab_emit_def Let_def)
next
  case (AEDist k)
  from AEDist.prems(1) have "has_type_e \<Gamma> (EDist (L k)) \<tau>" by simp
  then have "\<tau> = TScalar TDist"
    by (cases rule: has_type_e.cases) auto
  then show ?case
    by (simp add: elab_fresh_def elab_emit_def Let_def)
next
  case (AEDistIndep e)
  from AEDistIndep.prems(1) have "has_type_e \<Gamma> (EDistIndep (interp_expr L e)) \<tau>" by simp
  then have
    te: "has_type_e \<Gamma> (interp_expr L e) (TScalar TDist)" and
    tau_eq: "\<tau> = TScalar TDist"
    by (auto elim: has_type_e.cases)
  from AEDistIndep.IH[OF te AEDistIndep.prems(2)] obtain val st1 where
    r1: "elab_emit_expr e st = Inr (val, TScalar TDist, st1)" and
    sl1: "elab_slots st1 = elab_slots st" by blast
  from r1 sl1 tau_eq show ?case
    by (simp add: bind_res_def elab_fresh_def elab_emit_def Let_def)
next
  case (AEOp bop e1 e2)
  from AEOp.prems(1) have "has_type_e \<Gamma> (EOp bop (interp_expr L e1) (interp_expr L e2)) \<tau>" by simp
  then obtain \<tau>1 \<tau>2 where
    t1: "has_type_e \<Gamma> (interp_expr L e1) \<tau>1" and
    t2: "has_type_e \<Gamma> (interp_expr L e2) \<tau>2" and
    top: "T_op bop \<tau>1 \<tau>2 = Some \<tau>"
    by (cases rule: has_type_e.cases) auto
  from AEOp.IH(1)[OF t1 AEOp.prems(2)] obtain lhs st1 where
    r1: "elab_emit_expr e1 st = Inr (lhs, \<tau>1, st1)" and
    sl1: "elab_slots st1 = elab_slots st" by blast
  from AEOp.prems(2) sl1 have ag1: "\<forall>x. \<Gamma> x = map_option snd (elab_slots st1 x)" by simp
  from AEOp.IH(2)[OF t2 ag1] obtain rhs st2 where
    r2: "elab_emit_expr e2 st1 = Inr (rhs, \<tau>2, st2)" and
    sl2: "elab_slots st2 = elab_slots st1" by blast
  from r1 r2 top sl1 sl2 show ?case
    by (simp add: bind_res_def elab_emit_op_def elab_fresh_def elab_emit_def Let_def)
next
  case (AEVec es)
  from AEVec.prems(1) have "has_type_e \<Gamma> (EVec (map (interp_expr L) es)) \<tau>" by simp
  then obtain \<alpha>s where
    ne: "es \<noteq> []" and
    l2: "list_all2 (\<lambda>e' \<alpha>. has_type_e \<Gamma> e' (TScalar \<alpha>)) (map (interp_expr L) es) \<alpha>s" and
    tau_eq: "\<tau> = TVec \<alpha>s"
    by (cases rule: has_type_e.cases) auto
  have vec_ok:
    "\<And>(st :: elab_state) \<alpha>s.
       (\<And>x \<tau> (st' :: elab_state). x \<in> set es \<Longrightarrow>
                     has_type_e (\<lambda>a. map_option snd (elab_slots st' a)) (interp_expr L x) \<tau> \<Longrightarrow>
                     (\<forall>y. \<Gamma> y = map_option snd (elab_slots st' y)) \<Longrightarrow>
                     \<exists>ssa st''. elab_emit_expr x st' = Inr (ssa, \<tau>, st'') \<and> elab_slots st'' = elab_slots st') \<Longrightarrow>
       list_all2 (\<lambda>e' \<alpha>. has_type_e \<Gamma> e' (TScalar \<alpha>)) (map (interp_expr L) es) \<alpha>s \<Longrightarrow>
       (\<forall>x. \<Gamma> x = map_option snd (elab_slots st x)) \<Longrightarrow>
       \<exists>vals st'. elab_emit_vec_elems es st = Inr (vals, \<alpha>s, st') \<and> elab_slots st' = elab_slots st"
  proof (induction es)
    case Nil
    then show ?case by simp
  next
    case (Cons e es')
    from Cons.prems(2) obtain \<alpha> \<alpha>s' where
      he: "has_type_e \<Gamma> (interp_expr L e) (TScalar \<alpha>)" and
      hes: "list_all2 (\<lambda>e' \<alpha>. has_type_e \<Gamma> e' (TScalar \<alpha>)) (map (interp_expr L) es') \<alpha>s'" and
      aeq: "\<alpha>s = \<alpha> # \<alpha>s'"
      by (cases \<alpha>s) auto
    have ih_e: "\<And>(st' :: elab_state). (\<forall>x. \<Gamma> x = map_option snd (elab_slots st' x)) \<Longrightarrow>
                      \<exists>ssa st''. elab_emit_expr e st' = Inr (ssa, TScalar \<alpha>, st'') \<and> elab_slots st'' = elab_slots st'"
    proof -
      fix st' :: elab_state assume g: "\<forall>x. \<Gamma> x = map_option snd (elab_slots st' x)"
      then have geq: "\<Gamma> = (\<lambda>a. map_option snd (elab_slots st' a))" by (simp add: fun_eq_iff)
      from he geq have he': "has_type_e (\<lambda>a. map_option snd (elab_slots st' a)) (interp_expr L e) (TScalar \<alpha>)"
        by simp
      have e_mem: "e \<in> set (e # es')" by simp
      from Cons.prems(1)[OF e_mem he' g]
      show "\<exists>ssa st''. elab_emit_expr e st' = Inr (ssa, TScalar \<alpha>, st'') \<and> elab_slots st'' = elab_slots st'" .
    qed
    from ih_e[OF Cons.prems(3)] obtain v st1 where
      re: "elab_emit_expr e st = Inr (v, TScalar \<alpha>, st1)" and
      sl1: "elab_slots st1 = elab_slots st" by blast
    have ih_es': "\<And>e' \<tau>' (st' :: elab_state). e' \<in> set es' \<Longrightarrow>
                    has_type_e (\<lambda>a. map_option snd (elab_slots st' a)) (interp_expr L e') \<tau>' \<Longrightarrow>
                    (\<forall>y. \<Gamma> y = map_option snd (elab_slots st' y)) \<Longrightarrow>
                    \<exists>ssa st''. elab_emit_expr e' st' = Inr (ssa, \<tau>', st'') \<and> elab_slots st'' = elab_slots st'"
      using Cons.prems(1) by simp
    from Cons.prems(3) sl1 have ag1: "\<forall>x. \<Gamma> x = map_option snd (elab_slots st1 x)" by simp
    from Cons.IH[OF ih_es' hes ag1] obtain vs st2 where
      res: "elab_emit_vec_elems es' st1 = Inr (vs, \<alpha>s', st2)" and
      sl2: "elab_slots st2 = elab_slots st1" by blast
    from re res aeq sl1 sl2 show ?case
      by (simp add: bind_res_def)
  qed
  have ih_es_outer:
    "\<And>x \<tau> (st' :: elab_state). x \<in> set es \<Longrightarrow>
                  has_type_e (\<lambda>a. map_option snd (elab_slots st' a)) (interp_expr L x) \<tau> \<Longrightarrow>
                  (\<forall>y. \<Gamma> y = map_option snd (elab_slots st' y)) \<Longrightarrow>
                  \<exists>ssa st''. elab_emit_expr x st' = Inr (ssa, \<tau>, st'') \<and> elab_slots st'' = elab_slots st'"
  proof -
    fix x \<tau> and st' :: elab_state
    assume h1: "x \<in> set es"
      and h2: "has_type_e (\<lambda>a. map_option snd (elab_slots st' a)) (interp_expr L x) \<tau>"
      and h3: "\<forall>y. \<Gamma> y = map_option snd (elab_slots st' y)"
    from h3 have geq: "(\<lambda>a. map_option snd (elab_slots st' a)) = \<Gamma>" by (simp add: fun_eq_iff)
    from h2 geq have h2': "has_type_e \<Gamma> (interp_expr L x) \<tau>" by simp
    from AEVec.IH[OF h1 h2' h3]
    show "\<exists>ssa st''. elab_emit_expr x st' = Inr (ssa, \<tau>, st'') \<and> elab_slots st'' = elab_slots st'" .
  qed
  from vec_ok[OF ih_es_outer l2 AEVec.prems(2)] obtain vals st1 where
    rv: "elab_emit_vec_elems es st = Inr (vals, \<alpha>s, st1)" and
    sl1: "elab_slots st1 = elab_slots st" by blast
  from ne rv sl1 tau_eq show ?case
    by (simp add: bind_res_def elab_fresh_def elab_emit_def Let_def)
qed

lemma elab_slot_for_slots:
  "elab_slot_for name slot_ty st = (slot, st') \<Longrightarrow>
   elab_slots st' = (elab_slots st)(name \<mapsto> (slot, slot_ty))"
  unfolding elab_slot_for_def
  by (cases "elab_slots st name")
     (auto simp: Let_def elab_fresh_def elab_emit_def fun_upd_idem split: if_splits)

lemma elab_emit_stmt_complete:
  assumes "has_type_s \<Gamma> (interp_stmt L s) \<Gamma>'"
    and "\<forall>x. \<Gamma> x = map_option snd (elab_slots st x)"
  shows "\<exists>st'. elab_emit_stmt s st = Inr st' \<and> (\<forall>x. \<Gamma>' x = map_option snd (elab_slots st' x))"
proof (cases s)
  case (ASAssign x e)
  with assms(1) have "has_type_s \<Gamma> (SAssign x (interp_expr L e)) \<Gamma>'" by simp
  then obtain \<tau> where te: "has_type_e \<Gamma> (interp_expr L e) \<tau>" and g': "\<Gamma>' = \<Gamma>(x \<mapsto> \<tau>)"
    by (cases rule: has_type_s.cases) auto
  from elab_emit_expr_complete[OF te assms(2)] obtain val st1 where
    re: "elab_emit_expr e st = Inr (val, \<tau>, st1)" and
    sl1: "elab_slots st1 = elab_slots st" by blast
  obtain slot st2 where sf: "elab_slot_for x \<tau> st1 = (slot, st2)"
    by (cases "elab_slot_for x \<tau> st1") auto
  from elab_slot_for_slots[OF sf] sl1 assms(2)
  have ag': "\<forall>y. (\<Gamma>(x \<mapsto> \<tau>)) y = map_option snd (elab_slots (elab_emit (IRStore val slot) st2) y)"
    by (auto simp: elab_emit_def)
  from ASAssign re sf g' ag' show ?thesis
    by (simp add: elab_emit_stmt_def bind_res_def)
next
  case (ASUpdate x bop e)
  with assms(1) have "has_type_s \<Gamma> (SUpdate x bop (interp_expr L e)) \<Gamma>'" by simp
  then obtain \<tau>x \<sigma> \<tau> where
    gx: "\<Gamma> x = Some \<tau>x" and
    te: "has_type_e \<Gamma> (interp_expr L e) \<sigma>" and
    top: "T_op bop \<tau>x \<sigma> = Some \<tau>" and
    sc: "bop = Mul \<or> bop = Div \<Longrightarrow> is_scalar_ty \<sigma>" and
    g': "\<Gamma>' = \<Gamma>(x \<mapsto> \<tau>)"
    by (cases rule: has_type_s.cases) auto
  from assms(2) gx obtain slot where slx: "elab_slots st x = Some (slot, \<tau>x)"
    by (auto dest!: spec[where x=x])
  from elab_emit_expr_complete[OF te assms(2)] obtain rhs_val st1 where
    re: "elab_emit_expr e st = Inr (rhs_val, \<sigma>, st1)" and
    sl1: "elab_slots st1 = elab_slots st" by blast
  obtain lhs_val st2 where fr: "elab_fresh st1 = (lhs_val, st2)"
    by (cases "elab_fresh st1") auto
  let ?st3 = "elab_emit (IRLoad lhs_val slot \<tau>x) st2"
  obtain res res_ty st4 where
    eop: "elab_emit_op bop lhs_val \<tau>x rhs_val \<sigma> ?st3 = Inr (res, res_ty, st4)" and
    rty: "res_ty = \<tau>" and
    sl4: "elab_slots st4 = elab_slots st1"
    using fr top by (auto simp: elab_emit_op_def elab_fresh_def elab_emit_def Let_def)
  obtain target_slot st5 where sf: "elab_slot_for x \<tau> st4 = (target_slot, st5)"
    by (cases "elab_slot_for x \<tau> st4") auto
  from elab_slot_for_slots[OF sf] sl4 sl1 assms(2)
  have ag': "\<forall>y. (\<Gamma>(x \<mapsto> \<tau>)) y = map_option snd (elab_slots (elab_emit (IRStore res target_slot) st5) y)"
    by (auto simp: elab_emit_def)
  from ASUpdate slx re sc fr eop rty sf g' ag' show ?thesis
    by (auto simp: elab_emit_stmt_def bind_res_def)
next
  case (ASExpr e)
  with assms(1) have "has_type_s \<Gamma> (SExpr (interp_expr L e)) \<Gamma>'" by simp
  then obtain \<tau> where te: "has_type_e \<Gamma> (interp_expr L e) \<tau>" and g': "\<Gamma>' = \<Gamma>"
    by (cases rule: has_type_s.cases) auto
  from elab_emit_expr_complete[OF te assms(2)] obtain v st1 where
    re: "elab_emit_expr e st = Inr (v, \<tau>, st1)" and
    sl1: "elab_slots st1 = elab_slots st" by blast
  from ASExpr re sl1 assms(2) g' show ?thesis
    by (simp add: elab_emit_stmt_def bind_res_def)
qed

lemma elab_emit_stmts_complete:
  assumes "has_type_p \<Gamma> (interp_ast_stmts L ss ret_e)"
    and "\<forall>x. \<Gamma> x = map_option snd (elab_slots st x)"
  shows "\<exists>st' \<alpha>. elab_emit_stmts ss st = Inr st' \<and>
                  (\<exists>ret_val st''. elab_emit_expr ret_e st' = Inr (ret_val, TScalar \<alpha>, st''))"
  using assms
proof (induction ss arbitrary: \<Gamma> st)
  case Nil
  from Nil.prems(1) obtain \<alpha> where tr: "has_type_e \<Gamma> (interp_expr L ret_e) (TScalar \<alpha>)"
    by (auto elim: has_type_p.cases)
  from elab_emit_expr_complete[OF tr Nil.prems(2)] obtain ret_val st'' where
    "elab_emit_expr ret_e st = Inr (ret_val, TScalar \<alpha>, st'')" by blast
  then show ?case by auto
next
  case (Cons s ss')
  from Cons.prems(1) obtain \<Gamma>1 where
    ts: "has_type_s \<Gamma> (interp_stmt L s) \<Gamma>1" and
    tp: "has_type_p \<Gamma>1 (interp_ast_stmts L ss' ret_e)"
    by (auto elim: has_type_p.cases)
  from elab_emit_stmt_complete[OF ts Cons.prems(2)] obtain st1 where
    rs: "elab_emit_stmt s st = Inr st1" and
    ag1: "\<forall>x. \<Gamma>1 x = map_option snd (elab_slots st1 x)" by blast
  from Cons.IH[OF tp ag1] rs show ?case
    by (auto simp: bind_res_def)
qed

theorem elaborate_ast_complete:
  assumes "has_type_p Map.empty (interp_prog L p)"
  shows "\<exists>ir. elaborate_ast p = Inr ir"
proof -
  obtain ss ret_e where p_eq: "p = AProg ss ret_e" by (cases p) auto
  have ag0: "\<forall>x. Map.empty x = map_option snd (elab_slots elab_init x)"
    by (simp add: elab_init_def)
  from assms p_eq have hp: "has_type_p Map.empty (interp_ast_stmts L ss ret_e)"
    by (simp add: interp_prog_def)
  from elab_emit_stmts_complete[OF hp ag0] obtain st1 \<alpha> ret_val st2 where
    r1: "elab_emit_stmts ss elab_init = Inr st1" and
    r2: "elab_emit_expr ret_e st1 = Inr (ret_val, TScalar \<alpha>, st2)" by blast
  from p_eq r1 r2 show ?thesis
    by (simp add: elaborate_ast_def bind_res_def)
qed

section \<open>Symbolic Simulation and Type Preservation of Elaboration\<close>

definition elab_rel ::
  "elab_state \<Rightarrow> sym_env \<Rightarrow> string list \<Rightarrow> sym_env \<Rightarrow> sym_slot_env \<Rightarrow>
   (ssa \<Rightarrow> ty option) \<Rightarrow> (ssa \<Rightarrow> ty option) \<Rightarrow> bool" where
  "elab_rel st vm laws ssa_s slots_s ssa_tys slot_tys \<longleftrightarrow>
     wf_sym_env (length laws) vm \<and>
     wf_ir_sym_state (length laws) ssa_s slots_s \<and>
     (\<forall>x. ssa_tys x = map_option fst (ssa_s x)) \<and>
     (\<forall>x. slot_tys x = map_option fst (slots_s x)) \<and>
     (\<forall>x \<in> dom ssa_s \<union> dom slots_s. \<exists>i < elab_next_id st. x = print_nat i) \<and>
     (\<forall>n1 n2 s1 \<tau>1 s2 \<tau>2. elab_slots st n1 = Some (s1, \<tau>1) \<longrightarrow>
        elab_slots st n2 = Some (s2, \<tau>2) \<longrightarrow> s1 = s2 \<longrightarrow> n1 = n2) \<and>
     (\<forall>name. case elab_slots st name of
               None \<Rightarrow> vm name = None
             | Some (slot, \<tau>) \<Rightarrow>
                 (\<exists>sv. vm name = Some (\<tau>, sv) \<and>
                       slots_s slot = Some (\<tau>, Some sv) \<and>
                       wf_ty \<tau>))"

lemma elab_rel_init:
  "elab_rel elab_init Map.empty [] Map.empty Map.empty Map.empty Map.empty"
  by (simp add: elab_rel_def elab_init_def wf_sym_env_def wf_ir_sym_state_def)

lemma elab_rel_mono:
  assumes "elab_rel st vm laws ssa_s slots_s ssa_tys slot_tys"
    and "length laws \<le> length laws'"
    and "elab_next_id st \<le> elab_next_id st'"
    and "elab_slots st' = elab_slots st"
  shows "elab_rel st' vm laws' ssa_s slots_s ssa_tys slot_tys"
proof -
  from assms(1) have
    h1: "wf_sym_env (length laws) vm" and
    h2: "wf_ir_sym_state (length laws) ssa_s slots_s" and
    h3: "\<forall>x. ssa_tys x = map_option fst (ssa_s x)" and
    h4: "\<forall>x. slot_tys x = map_option fst (slots_s x)" and
    h5: "\<forall>x \<in> dom ssa_s \<union> dom slots_s. \<exists>i < elab_next_id st. x = print_nat i" and
    h6: "\<forall>n1 n2 s1 \<tau>1 s2 \<tau>2. elab_slots st n1 = Some (s1, \<tau>1) \<longrightarrow>
           elab_slots st n2 = Some (s2, \<tau>2) \<longrightarrow> s1 = s2 \<longrightarrow> n1 = n2" and
    h7: "\<forall>name. case elab_slots st name of
                  None \<Rightarrow> vm name = None
                | Some (slot, \<tau>) \<Rightarrow>
                    (\<exists>sv. vm name = Some (\<tau>, sv) \<and>
                          slots_s slot = Some (\<tau>, Some sv) \<and> wf_ty \<tau>)"
    unfolding elab_rel_def by simp_all
  from wf_sym_env_mono[OF h1 assms(2)] wf_ir_sym_state_mono[OF h2 assms(2)]
  have h1': "wf_sym_env (length laws') vm" and h2': "wf_ir_sym_state (length laws') ssa_s slots_s" .
  have h5': "\<forall>x \<in> dom ssa_s \<union> dom slots_s. \<exists>i < elab_next_id st'. x = print_nat i"
  proof
    fix x assume "x \<in> dom ssa_s \<union> dom slots_s"
    with h5 obtain i where "i < elab_next_id st" and "x = print_nat i" by blast
    with assms(3) show "\<exists>i < elab_next_id st'. x = print_nat i" by (auto intro: less_le_trans)
  qed
  from h1' h2' h3 h4 h5' h6 h7 assms(4)
  show ?thesis unfolding elab_rel_def by simp
qed

lemma elab_rel_step_ssa:
  assumes rel: "elab_rel st vm laws ssa_s slots_s ssa_tys slot_tys"
    and ll: "length laws \<le> length laws'"
    and nid: "elab_next_id st' = Suc (elab_next_id st)"
    and sl_eq: "elab_slots st' = elab_slots st"
    and ssa_eq: "ssa = print_nat (elab_next_id st)"
    and tsv: "sym_val_has_type (length laws') sv \<tau>"
  shows "elab_rel st' vm laws' (ssa_s(ssa \<mapsto> (\<tau>, sv))) slots_s (ssa_tys(ssa \<mapsto> \<tau>)) slot_tys"
proof -
  from elab_rel_mono[OF rel ll _ sl_eq] nid
  have rel_m: "elab_rel st' vm laws' ssa_s slots_s ssa_tys slot_tys" by simp
  from rel_m have
    h1: "wf_sym_env (length laws') vm" and
    h2: "wf_ir_sym_state (length laws') ssa_s slots_s" and
    h3: "\<forall>x. ssa_tys x = map_option fst (ssa_s x)" and
    h4: "\<forall>x. slot_tys x = map_option fst (slots_s x)" and
    h5: "\<forall>x \<in> dom ssa_s \<union> dom slots_s. \<exists>i < elab_next_id st'. x = print_nat i" and
    h6: "\<forall>n1 n2 s1 \<tau>1 s2 \<tau>2. elab_slots st' n1 = Some (s1, \<tau>1) \<longrightarrow>
           elab_slots st' n2 = Some (s2, \<tau>2) \<longrightarrow> s1 = s2 \<longrightarrow> n1 = n2" and
    h7: "\<forall>name. case elab_slots st' name of
                  None \<Rightarrow> vm name = None
                | Some (slot, \<tau>) \<Rightarrow>
                    (\<exists>sv. vm name = Some (\<tau>, sv) \<and>
                          slots_s slot = Some (\<tau>, Some sv) \<and> wf_ty \<tau>)"
    unfolding elab_rel_def by simp_all
  from h2 tsv have h2': "wf_ir_sym_state (length laws') (ssa_s(ssa \<mapsto> (\<tau>, sv))) slots_s"
    unfolding wf_ir_sym_state_def by auto
  from h3 have h3': "\<forall>x. (ssa_tys(ssa \<mapsto> \<tau>)) x = map_option fst ((ssa_s(ssa \<mapsto> (\<tau>, sv))) x)"
    by auto
  have h5': "\<forall>x \<in> dom (ssa_s(ssa \<mapsto> (\<tau>, sv))) \<union> dom slots_s. \<exists>i < elab_next_id st'. x = print_nat i"
    using h5 ssa_eq nid by auto
  from h1 h2' h3' h4 h5' h6 h7 show ?thesis unfolding elab_rel_def by simp
qed

lemma elab_rel_fresh:
  assumes "elab_rel st vm laws ssa_s slots_s ssa_tys slot_tys"
  shows "DistIR.fresh_ssa ssa_s slots_s (print_nat (elab_next_id st))"
    and "MLIRSyntax.fresh_ssa ssa_tys slot_tys (print_nat (elab_next_id st))"
proof -
  from assms have bnd: "\<forall>x \<in> dom ssa_s \<union> dom slots_s. \<exists>i < elab_next_id st. x = print_nat i"
    and dt1: "\<forall>x. ssa_tys x = map_option fst (ssa_s x)"
    and dt2: "\<forall>x. slot_tys x = map_option fst (slots_s x)"
    by (simp_all add: elab_rel_def)
  have n_dom: "print_nat (elab_next_id st) \<notin> dom ssa_s" "print_nat (elab_next_id st) \<notin> dom slots_s"
    using bnd print_nat_inj by blast+
  then have n_dom_tys: "print_nat (elab_next_id st) \<notin> dom ssa_tys"
    "print_nat (elab_next_id st) \<notin> dom slot_tys"
    using dt1 dt2 by (auto simp: domIff)
  from n_dom show "DistIR.fresh_ssa ssa_s slots_s (print_nat (elab_next_id st))"
    by (simp add: DistIR.fresh_ssa_def)
  from n_dom_tys show "MLIRSyntax.fresh_ssa ssa_tys slot_tys (print_nat (elab_next_id st))"
    by (simp add: MLIRSyntax.fresh_ssa_def)
qed

lemma sym_eval_ir_ops_append[simp]:
  "sym_eval_ir_ops st (ops1 @ ops2) =
     Option.bind (sym_eval_ir_ops st ops1) (\<lambda>st'. sym_eval_ir_ops st' ops2)"
  by (induction ops1 arbitrary: st) (auto split: option.splits)

lemma wf_ir_ops_append[simp]:
  "wf_ir_ops env (ops1 @ ops2) =
     Option.bind (wf_ir_ops env ops1) (\<lambda>env'. wf_ir_ops env' ops2)"
  by (induction ops1 arbitrary: env) (auto split: option.splits)

lemma elab_emit_op_sim:
  assumes rel: "elab_rel st vm laws ssa_s slots_s ssa_tys slot_tys"
    and hl: "ssa_s lhs = Some (lhs_ty, sv1)"
    and hr: "ssa_s rhs = Some (rhs_ty, sv2)"
    and wl: "wf_ty lhs_ty" and wr: "wf_ty rhs_ty"
    and eop: "elab_emit_op bop lhs lhs_ty rhs rhs_ty st = Inr (res, res_ty, st')"
  shows "\<exists>new_ops sv' ssa_s' ssa_tys'.
           elab_ops_rev st' = rev new_ops @ elab_ops_rev st \<and>
           elab_slots st' = elab_slots st \<and>
           wf_ty res_ty \<and>
           sym_op_val lhs_ty sv1 bop rhs_ty sv2 = Some (res_ty, sv') \<and>
           sym_eval_ir_ops (ssa_s, slots_s, laws) new_ops = Some (ssa_s', slots_s, laws) \<and>
           wf_ir_ops (ssa_tys, slot_tys) new_ops = Some (ssa_tys', slot_tys) \<and>
           ssa_s' res = Some (res_ty, sv') \<and>
           elab_rel st' vm laws ssa_s' slots_s ssa_tys' slot_tys"
proof -
  from eop have top: "T_op bop lhs_ty rhs_ty = Some res_ty"
    and res_eq: "res = print_nat (elab_next_id st)"
    by (auto simp: elab_emit_op_def elab_fresh_def elab_emit_def Let_def split: option.splits)
  from rel have wfs: "wf_ir_sym_state (length laws) ssa_s slots_s"
    unfolding elab_rel_def by simp
  from wfs hl hr have t1: "sym_val_has_type (length laws) sv1 lhs_ty"
    and t2: "sym_val_has_type (length laws) sv2 rhs_ty"
    unfolding wf_ir_sym_state_def by blast+
  from T_op_wf_ty[OF wl wr top] have wres: "wf_ty res_ty" .
  from T_op_sym_op_val[OF top t1 t2] obtain sv' where
    sop: "sym_op_val lhs_ty sv1 bop rhs_ty sv2 = Some (res_ty, sv')" and
    ts': "sym_val_has_type (length laws) sv' res_ty" by blast
  note fr = elab_rel_fresh[OF rel]
  from rel hl hr have tl: "ssa_tys lhs = Some lhs_ty" and tr: "ssa_tys rhs = Some rhs_ty"
    by (simp_all add: elab_rel_def)
  let ?op = "case (bop, lhs_ty, rhs_ty) of (Mul, TVec _, TVec _) \<Rightarrow> IRDot res lhs rhs res_ty
             | _ \<Rightarrow> IROp res bop lhs rhs res_ty"
  have op_rev: "elab_ops_rev st' = rev [?op] @ elab_ops_rev st"
    and sl_eq: "elab_slots st' = elab_slots st"
    and nid: "elab_next_id st' = Suc (elab_next_id st)"
    using eop top res_eq
    by (auto simp: elab_emit_op_def elab_fresh_def elab_emit_def Let_def)
  have sop_ok: "sym_eval_ir_op (ssa_s, slots_s, laws) ?op =
                Some (ssa_s(res \<mapsto> (res_ty, sv')), slots_s, laws)"
  proof (cases "(bop, lhs_ty, rhs_ty)" rule: prod.exhaust)
    show ?thesis
    proof (cases "bop = Mul \<and> (\<exists>\<alpha>s. lhs_ty = TVec \<alpha>s) \<and> (\<exists>\<beta>s. rhs_ty = TVec \<beta>s)")
      case True
      then obtain \<alpha>s \<beta>s where b_eq: "bop = Mul" "lhs_ty = TVec \<alpha>s" "rhs_ty = TVec \<beta>s" by blast
      with t1 t2 obtain vs ws where "sv1 = SymVec vs" "sv2 = SymVec ws"
        by (cases sv1; cases sv2) auto
      with b_eq hl hr sop fr(1) res_eq show ?thesis
        by (simp add: sym_eval_ir_op_def)
    next
      case False
      then have "\<not> (bop = Mul \<and> \<not> is_scalar_ty lhs_ty \<and> \<not> is_scalar_ty rhs_ty)"
        by (cases lhs_ty; cases rhs_ty) auto
      with False hl hr sop fr(1) res_eq show ?thesis
        by (cases bop; cases lhs_ty; cases rhs_ty; simp add: sym_eval_ir_op_def)
    qed
  qed
  have wop_ok: "wf_ir_op_step (ssa_tys, slot_tys) ?op =
                Some (ssa_tys(res \<mapsto> res_ty), slot_tys)"
  proof (cases "bop = Mul \<and> (\<exists>\<alpha>s. lhs_ty = TVec \<alpha>s) \<and> (\<exists>\<beta>s. rhs_ty = TVec \<beta>s)")
    case True
    then obtain \<alpha>s \<beta>s where "bop = Mul" "lhs_ty = TVec \<alpha>s" "rhs_ty = TVec \<beta>s" by blast
    with tl tr top wres fr(2) res_eq show ?thesis
      by (simp add: wf_ir_op_step_def)
  next
    case False
    then have "\<not> (bop = Mul \<and> \<not> is_scalar_ty lhs_ty \<and> \<not> is_scalar_ty rhs_ty)"
      by (cases lhs_ty; cases rhs_ty) auto
    with False tl tr top wres fr(2) res_eq show ?thesis
      by (cases bop; cases lhs_ty; cases rhs_ty; simp add: wf_ir_op_step_def)
  qed
  from elab_rel_step_ssa[OF rel le_refl nid sl_eq res_eq ts']
  have rel': "elab_rel st' vm laws (ssa_s(res \<mapsto> (res_ty, sv'))) slots_s
                       (ssa_tys(res \<mapsto> res_ty)) slot_tys" .
  from op_rev sl_eq wres sop sop_ok wop_ok rel'
  show ?thesis
    by (intro exI[of _ "[?op]"] exI[of _ sv']
              exI[of _ "ssa_s(res \<mapsto> (res_ty, sv'))"]
              exI[of _ "ssa_tys(res \<mapsto> res_ty)"]) simp
qed

lemma sym_eval_ir_op_ssa_mono:
  assumes "sym_eval_ir_op (ssa_s, slots_s, laws) op = Some (ssa_s', slots_s', laws')"
    and "ssa_s x = Some v"
  shows "ssa_s' x = Some v"
  using assms
  by (cases op)
     (auto simp: sym_eval_ir_op_def DistIR.fresh_ssa_def Let_def
           split: if_splits option.splits prod.splits ty.splits scalar_ty.splits sym_val.splits)

lemma sym_eval_ir_ops_ssa_mono:
  "sym_eval_ir_ops (ssa_s, slots_s, laws) ops = Some (ssa_s', slots_s', laws') \<Longrightarrow>
   ssa_s x = Some v \<Longrightarrow> ssa_s' x = Some v"
proof (induction ops arbitrary: ssa_s slots_s laws)
  case Nil
  then show ?case by simp
next
  case (Cons op ops')
  then obtain ssa1 slots1 laws1 where
    "sym_eval_ir_op (ssa_s, slots_s, laws) op = Some (ssa1, slots1, laws1)"
    "sym_eval_ir_ops (ssa1, slots1, laws1) ops' = Some (ssa_s', slots_s', laws')"
    by (auto split: option.splits prod.splits)
  with Cons.prems(2) sym_eval_ir_op_ssa_mono Cons.IH show ?case by blast
qed

lemma elab_emit_expr_sim:
  "elab_rel st vm laws ssa_s slots_s ssa_tys slot_tys \<Longrightarrow>
   elab_emit_expr e st = Inr (ssa, \<tau>, st') \<Longrightarrow>
   \<exists>new_ops sv laws' ssa_s' ssa_tys'.
     elab_ops_rev st' = rev new_ops @ elab_ops_rev st \<and>
     elab_slots st' = elab_slots st \<and>
     wf_ty \<tau> \<and>
     sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws') \<and>
     sym_eval_ir_ops (ssa_s, slots_s, laws) new_ops = Some (ssa_s', slots_s, laws') \<and>
     wf_ir_ops (ssa_tys, slot_tys) new_ops = Some (ssa_tys', slot_tys) \<and>
     ssa_s' ssa = Some (\<tau>, sv) \<and>
     elab_rel st' vm laws' ssa_s' slots_s ssa_tys' slot_tys"
  and elab_emit_vec_elems_sim:
  "elab_rel st vm laws ssa_s slots_s ssa_tys slot_tys \<Longrightarrow>
   elab_emit_vec_elems es st = Inr (vals, \<alpha>s, st') \<Longrightarrow>
   \<exists>new_ops ss laws' ssa_s' ssa_tys'.
     elab_ops_rev st' = rev new_ops @ elab_ops_rev st \<and>
     elab_slots st' = elab_slots st \<and>
     sym_eval_ast_list vm laws es = Some (\<alpha>s, ss, laws') \<and>
     sym_eval_ir_ops (ssa_s, slots_s, laws) new_ops = Some (ssa_s', slots_s, laws') \<and>
     wf_ir_ops (ssa_tys, slot_tys) new_ops = Some (ssa_tys', slot_tys) \<and>
     sym_lookup_scalars ssa_s' vals = Some (\<alpha>s, ss) \<and>
     elab_rel st' vm laws' ssa_s' slots_s ssa_tys' slot_tys"
proof (induction e st and es st arbitrary: laws ssa_s ssa_tys ssa \<tau> st'
                                      and laws ssa_s ssa_tys vals \<alpha>s st'
       rule: elab_emit_expr_elab_emit_vec_elems.induct)
  case (1 r st)
  note rel = "1.prems"(1)
  note fr = elab_rel_fresh[OF rel]
  from "1.prems"(2) have
    ssa_eq: "ssa = print_nat (elab_next_id st)" and
    tau_eq: "\<tau> = TScalar TReal" and
    ops_eq: "elab_ops_rev st' = rev [IRConst ssa r] @ elab_ops_rev st" and
    sl_eq: "elab_slots st' = elab_slots st" and
    nid: "elab_next_id st' = Suc (elab_next_id st)"
    by (auto simp: elab_fresh_def elab_emit_def Let_def)
  let ?sv = "SymScalar (SymRat r)"
  let ?ssa_s' = "ssa_s(ssa \<mapsto> (TScalar TReal, ?sv))"
  let ?ssa_tys' = "ssa_tys(ssa \<mapsto> TScalar TReal)"
  from elab_rel_step_ssa[OF rel le_refl nid sl_eq ssa_eq, of ?sv "TScalar TReal"]
  have rel': "elab_rel st' vm laws ?ssa_s' slots_s ?ssa_tys' slot_tys" by simp
  show ?case
    using rel'
    by (intro exI[of _ "[IRConst ssa r]"] exI[of _ ?sv] exI[of _ laws]
              exI[of _ ?ssa_s'] exI[of _ ?ssa_tys'] conjI;
        simp add: fr ssa_eq tau_eq ops_eq sl_eq sym_eval_ir_op_def wf_ir_op_step_def fun_upd_def)
next
  case (2 name st)
  note rel = "2.prems"(1)
  note fr = elab_rel_fresh[OF rel]
  from "2.prems"(2) obtain slot var_ty where
    esl: "elab_slots st name = Some (slot, var_ty)" and
    ssa_eq: "ssa = print_nat (elab_next_id st)" and
    tau_eq: "\<tau> = var_ty" and
    ops_eq: "elab_ops_rev st' = rev [IRLoad ssa slot var_ty] @ elab_ops_rev st" and
    sl_eq: "elab_slots st' = elab_slots st" and
    nid: "elab_next_id st' = Suc (elab_next_id st)"
    by (auto simp: elab_fresh_def elab_emit_def Let_def split: option.splits)
  from rel esl obtain sv where
    vmx: "vm name = Some (var_ty, sv)" and
    sls: "slots_s slot = Some (var_ty, Some sv)" and
    wft: "wf_ty var_ty"
    unfolding elab_rel_def by (auto dest!: spec[where x=name])
  from rel sls have slt: "slot_tys slot = Some var_ty"
    unfolding elab_rel_def by simp
  from rel have wfs: "wf_ir_sym_state (length laws) ssa_s slots_s"
    unfolding elab_rel_def by simp
  from wfs sls have tsv: "sym_val_has_type (length laws) sv var_ty"
    unfolding wf_ir_sym_state_def by blast
  let ?ssa_s' = "ssa_s(ssa \<mapsto> (var_ty, sv))"
  let ?ssa_tys' = "ssa_tys(ssa \<mapsto> var_ty)"
  from elab_rel_step_ssa[OF rel le_refl nid sl_eq ssa_eq tsv]
  have rel': "elab_rel st' vm laws ?ssa_s' slots_s ?ssa_tys' slot_tys" .
  show ?case
    using rel'
    by (intro exI[of _ "[IRLoad ssa slot var_ty]"] exI[of _ sv] exI[of _ laws]
              exI[of _ ?ssa_s'] exI[of _ ?ssa_tys'] conjI;
        simp add: fr ssa_eq tau_eq ops_eq sl_eq vmx sls slt wft
                  sym_eval_ir_op_def wf_ir_op_step_def fun_upd_def)
next
  case (3 law st)
  note rel = "3.prems"(1)
  note fr = elab_rel_fresh[OF rel]
  from "3.prems"(2) have
    ssa_eq: "ssa = print_nat (elab_next_id st)" and
    tau_eq: "\<tau> = TScalar TDist" and
    ops_eq: "elab_ops_rev st' = rev [IRDist ssa law] @ elab_ops_rev st" and
    sl_eq: "elab_slots st' = elab_slots st" and
    nid: "elab_next_id st' = Suc (elab_next_id st)"
    by (auto simp: elab_fresh_def elab_emit_def Let_def)
  let ?sv = "SymScalar (SymLeaf (length laws))"
  let ?laws' = "laws @ [law]"
  let ?ssa_s' = "ssa_s(ssa \<mapsto> (TScalar TDist, ?sv))"
  let ?ssa_tys' = "ssa_tys(ssa \<mapsto> TScalar TDist)"
  from elab_rel_step_ssa[OF rel _ nid sl_eq ssa_eq, of ?laws' ?sv "TScalar TDist"]
  have rel': "elab_rel st' vm ?laws' ?ssa_s' slots_s ?ssa_tys' slot_tys" by simp
  show ?case
    using rel'
    by (intro exI[of _ "[IRDist ssa law]"] exI[of _ ?sv] exI[of _ ?laws']
              exI[of _ ?ssa_s'] exI[of _ ?ssa_tys'] conjI;
        simp add: fr ssa_eq tau_eq ops_eq sl_eq sym_eval_ir_op_def wf_ir_op_step_def fun_upd_def)
next
  case (4 e st)
  from "4.prems"(2) obtain val st1 where
    r1: "elab_emit_expr e st = Inr (val, TScalar TDist, st1)" and
    ssa_eq: "ssa = print_nat (elab_next_id st1)" and
    tau_eq: "\<tau> = TScalar TDist" and
    ops_eq: "elab_ops_rev st' = rev [IRInstance ssa val] @ elab_ops_rev st1" and
    sl_eq: "elab_slots st' = elab_slots st1" and
    nid: "elab_next_id st' = Suc (elab_next_id st1)"
    by (auto simp: bind_res_def elab_fresh_def elab_emit_def Let_def
             split: sum.splits if_splits)
  from "4.IH"[OF "4.prems"(1) r1] obtain ops1 sv1 laws1 ssa_s1 ssa_tys1 where
    op1: "elab_ops_rev st1 = rev ops1 @ elab_ops_rev st" and
    sl1: "elab_slots st1 = elab_slots st" and
    ast1: "sym_eval_ast_expr vm laws e = Some (TScalar TDist, sv1, laws1)" and
    ir1: "sym_eval_ir_ops (ssa_s, slots_s, laws) ops1 = Some (ssa_s1, slots_s, laws1)" and
    wf1: "wf_ir_ops (ssa_tys, slot_tys) ops1 = Some (ssa_tys1, slot_tys)" and
    h1: "ssa_s1 val = Some (TScalar TDist, sv1)" and
    rel1: "elab_rel st1 vm laws1 ssa_s1 slots_s ssa_tys1 slot_tys" by blast
  from rel1 have wfs1: "wf_ir_sym_state (length laws1) ssa_s1 slots_s"
    unfolding elab_rel_def by simp
  from wfs1 h1 have "sym_val_has_type (length laws1) sv1 (TScalar TDist)"
    unfolding wf_ir_sym_state_def by blast
  then obtain s where sv1_eq: "sv1 = SymScalar s" and ts: "sym_scalar_has_type (length laws1) s TDist"
    by (cases sv1) auto
  obtain s' laws' where srep: "sym_fresh_scalar_inst s laws1 = (s', laws')"
    by (cases "sym_fresh_scalar_inst s laws1") auto
  from sym_fresh_scalar_inst_type[OF ts srep]
  have ll: "length laws1 \<le> length laws'" and ts': "sym_scalar_has_type (length laws') s' TDist"
    by blast+
  note fr1 = elab_rel_fresh[OF rel1]
  from rel1 h1 have ht1: "ssa_tys1 val = Some (TScalar TDist)"
    unfolding elab_rel_def by simp
  let ?new_ops = "ops1 @ [IRInstance ssa val]"
  let ?ssa_s' = "ssa_s1(ssa \<mapsto> (TScalar TDist, SymScalar s'))"
  let ?ssa_tys' = "ssa_tys1(ssa \<mapsto> TScalar TDist)"
  from elab_rel_step_ssa[OF rel1 ll nid sl_eq ssa_eq, of "SymScalar s'" "TScalar TDist"] ts'
  have rel': "elab_rel st' vm laws' ?ssa_s' slots_s ?ssa_tys' slot_tys" by simp
  have step_ast: "sym_eval_ast_expr vm laws (AEDistIndep e) = Some (TScalar TDist, SymScalar s', laws')"
    using ast1 sv1_eq srep by (cases "sym_has_leaf s") (simp_all add: Let_def split: prod.splits)
  have step_ir: "sym_eval_ir_ops (ssa_s, slots_s, laws) ?new_ops = Some (?ssa_s', slots_s, laws')"
    using ir1 h1 sv1_eq srep fr1 ssa_eq by (cases "sym_has_leaf s") (simp_all add: sym_eval_ir_op_def Let_def split: prod.splits)
  show ?case
    using rel' step_ast step_ir
    by (intro exI[of _ ?new_ops] exI[of _ "SymScalar s'"] exI[of _ laws']
              exI[of _ ?ssa_s'] exI[of _ ?ssa_tys'] conjI;
        simp add: ops_eq op1 sl_eq sl1 tau_eq wf1 ht1 fr1 ssa_eq
                  wf_ir_op_step_def fun_upd_def)
next
  case (5 bop e1 e2 st)
  from "5.prems"(2) obtain lhs lhs_ty st1 rhs rhs_ty st2 where
    r1: "elab_emit_expr e1 st = Inr (lhs, lhs_ty, st1)" and
    r2: "elab_emit_expr e2 st1 = Inr (rhs, rhs_ty, st2)" and
    r3: "elab_emit_op bop lhs lhs_ty rhs rhs_ty st2 = Inr (ssa, \<tau>, st')"
    by (auto simp: bind_res_def split: sum.splits)
  from "5.IH"(1)[OF "5.prems"(1) r1] obtain ops1 sv1 laws1 ssa_s1 ssa_tys1 where
    op1: "elab_ops_rev st1 = rev ops1 @ elab_ops_rev st" and
    sl1: "elab_slots st1 = elab_slots st" and
    wl1: "wf_ty lhs_ty" and
    ast1: "sym_eval_ast_expr vm laws e1 = Some (lhs_ty, sv1, laws1)" and
    ir1: "sym_eval_ir_ops (ssa_s, slots_s, laws) ops1 = Some (ssa_s1, slots_s, laws1)" and
    wf1: "wf_ir_ops (ssa_tys, slot_tys) ops1 = Some (ssa_tys1, slot_tys)" and
    h1: "ssa_s1 lhs = Some (lhs_ty, sv1)" and
    rel1: "elab_rel st1 vm laws1 ssa_s1 slots_s ssa_tys1 slot_tys" by blast
  from "5.IH"(2)[OF rel1 r2] obtain ops2 sv2 laws2 ssa_s2 ssa_tys2 where
    op2: "elab_ops_rev st2 = rev ops2 @ elab_ops_rev st1" and
    sl2: "elab_slots st2 = elab_slots st1" and
    wr2: "wf_ty rhs_ty" and
    ast2: "sym_eval_ast_expr vm laws1 e2 = Some (rhs_ty, sv2, laws2)" and
    ir2: "sym_eval_ir_ops (ssa_s1, slots_s, laws1) ops2 = Some (ssa_s2, slots_s, laws2)" and
    wf2: "wf_ir_ops (ssa_tys1, slot_tys) ops2 = Some (ssa_tys2, slot_tys)" and
    h2: "ssa_s2 rhs = Some (rhs_ty, sv2)" and
    rel2: "elab_rel st2 vm laws2 ssa_s2 slots_s ssa_tys2 slot_tys" by blast
  from sym_eval_ir_ops_ssa_mono[OF ir2 h1]
  have ssa_s2_lhs: "ssa_s2 lhs = Some (lhs_ty, sv1)" .
  from elab_emit_op_sim[OF rel2 ssa_s2_lhs h2 wl1 wr2 r3]
  obtain ops3 sv' ssa_s3 ssa_tys3 where
    op3: "elab_ops_rev st' = rev ops3 @ elab_ops_rev st2" and
    sl3: "elab_slots st' = elab_slots st2" and
    wres: "wf_ty \<tau>" and
    sop: "sym_op_val lhs_ty sv1 bop rhs_ty sv2 = Some (\<tau>, sv')" and
    ir3: "sym_eval_ir_ops (ssa_s2, slots_s, laws2) ops3 = Some (ssa_s3, slots_s, laws2)" and
    wf3: "wf_ir_ops (ssa_tys2, slot_tys) ops3 = Some (ssa_tys3, slot_tys)" and
    h3: "ssa_s3 ssa = Some (\<tau>, sv')" and
    rel3: "elab_rel st' vm laws2 ssa_s3 slots_s ssa_tys3 slot_tys" by blast
  let ?new_ops = "ops1 @ ops2 @ ops3"
  have "elab_ops_rev st' = rev ?new_ops @ elab_ops_rev st"
    using op1 op2 op3 by simp
  with sl1 sl2 sl3 wres ast1 ast2 sop ir1 ir2 ir3 wf1 wf2 wf3 h3 rel3
  show ?case
    by (intro exI[of _ ?new_ops] exI[of _ sv'] exI[of _ laws2]
              exI[of _ ssa_s3] exI[of _ ssa_tys3]) simp
next
  case (6 es st)
  from "6.prems"(2) obtain vals \<alpha>s st1 where
    ne: "es \<noteq> []" and
    rv: "elab_emit_vec_elems es st = Inr (vals, \<alpha>s, st1)" and
    ssa_eq: "ssa = print_nat (elab_next_id st1)" and
    tau_eq: "\<tau> = TVec \<alpha>s" and
    ops_eq: "elab_ops_rev st' = rev [IRVec ssa vals (TVec \<alpha>s)] @ elab_ops_rev st1" and
    sl_eq: "elab_slots st' = elab_slots st1" and
    nid: "elab_next_id st' = Suc (elab_next_id st1)"
    by (auto simp: bind_res_def elab_fresh_def elab_emit_def Let_def
             split: if_splits sum.splits)
  from "6.IH"[OF ne "6.prems"(1) rv] obtain ops1 ss laws1 ssa_s1 ssa_tys1 where
    op1: "elab_ops_rev st1 = rev ops1 @ elab_ops_rev st" and
    sl1: "elab_slots st1 = elab_slots st" and
    ast1: "sym_eval_ast_list vm laws es = Some (\<alpha>s, ss, laws1)" and
    ir1: "sym_eval_ir_ops (ssa_s, slots_s, laws) ops1 = Some (ssa_s1, slots_s, laws1)" and
    wf1: "wf_ir_ops (ssa_tys, slot_tys) ops1 = Some (ssa_tys1, slot_tys)" and
    lk1: "sym_lookup_scalars ssa_s1 vals = Some (\<alpha>s, ss)" and
    rel1: "elab_rel st1 vm laws1 ssa_s1 slots_s ssa_tys1 slot_tys" by blast
  have len_ve: "length vals = length es" and len_ae: "length \<alpha>s = length es" and len_se: "length ss = length es"
    using rv ast1
  proof -
    have "length vals = length es \<and> length \<alpha>s = length es"
      using rv by (induction es arbitrary: st vals \<alpha>s st1)
                  (auto simp: bind_res_def split: sum.splits ty.splits)
    moreover have "length ss = length es"
      using ast1 by (induction es arbitrary: laws \<alpha>s ss laws1)
                    (auto split: option.splits prod.splits ty.splits sym_val.splits)
    ultimately show "length vals = length es" "length \<alpha>s = length es" "length ss = length es"
      by simp_all
  qed
  from ne len_ve len_ae have vals_ne: "vals \<noteq> []" and wvec: "wf_ty (TVec \<alpha>s)" by auto
  have elems_tys:
    "(\<forall>e \<in> set vals. \<exists>\<alpha>. ssa_tys1 e = Some (TScalar \<alpha>)) \<and>
     \<alpha>s = map (\<lambda>e. case ssa_tys1 e of Some (TScalar \<alpha>) \<Rightarrow> \<alpha> | _ \<Rightarrow> TReal) vals"
    using lk1 rel1[unfolded elab_rel_def]
  proof (induction vals arbitrary: \<alpha>s ss)
    case Nil
    then show ?case by simp
  next
    case (Cons v vs)
    from Cons.prems(1) obtain \<alpha> s \<alpha>s' ss' where
      hv: "ssa_s1 v = Some (TScalar \<alpha>, SymScalar s)" and
      rest: "sym_lookup_scalars ssa_s1 vs = Some (\<alpha>s', ss')" and
      eqs: "\<alpha>s = \<alpha> # \<alpha>s'" "ss = s # ss'"
      by (auto split: option.splits prod.splits ty.splits sym_val.splits)
    from Cons.prems(2) hv have hvt: "ssa_tys1 v = Some (TScalar \<alpha>)" by simp
    from Cons.IH[OF rest Cons.prems(2)] hvt eqs show ?case by simp
  qed
  from rel1 have wfs1: "wf_ir_sym_state (length laws1) ssa_s1 slots_s"
    unfolding elab_rel_def by simp
  from sym_lookup_scalars_sound[OF _ lk1, of "length laws1"] wfs1
  have l2_ss: "list_all2 (sym_scalar_has_type (length laws1)) ss \<alpha>s"
    unfolding wf_ir_sym_state_def by blast
  from ne len_se have ness: "ss \<noteq> []" by auto
  have tvec: "sym_val_has_type (length laws1) (SymVec ss) (TVec \<alpha>s)" using ness l2_ss by simp
  note fr1 = elab_rel_fresh[OF rel1]
  let ?new_ops = "ops1 @ [IRVec ssa vals (TVec \<alpha>s)]"
  let ?ssa_s' = "ssa_s1(ssa \<mapsto> (TVec \<alpha>s, SymVec ss))"
  let ?ssa_tys' = "ssa_tys1(ssa \<mapsto> TVec \<alpha>s)"
  from elab_rel_step_ssa[OF rel1 le_refl nid sl_eq ssa_eq tvec]
  have rel': "elab_rel st' vm laws1 ?ssa_s' slots_s ?ssa_tys' slot_tys" .
  show ?case
    using rel'
    by (intro exI[of _ ?new_ops] exI[of _ "SymVec ss"] exI[of _ laws1]
              exI[of _ ?ssa_s'] exI[of _ ?ssa_tys'] conjI;
        simp add: ops_eq op1 sl_eq sl1 wvec tau_eq ne ast1 ir1 wf1 lk1 vals_ne elems_tys
                  fr1 ssa_eq sym_eval_ir_op_def wf_ir_op_step_def fun_upd_def)
next
  case (7 st)
  from "7.prems"(2) have eqs: "vals = []" "\<alpha>s = []" "st' = st" by simp_all
  from "7.prems"(1) eqs show ?case
    by (intro exI[of _ "[]"] exI[of _ "[]"] exI[of _ laws] exI[of _ ssa_s] exI[of _ ssa_tys]) simp
next
  case (8 e es' st)
  from "8.prems"(2) obtain v \<alpha> st1 vs \<alpha>s' where
    re: "elab_emit_expr e st = Inr (v, TScalar \<alpha>, st1)" and
    res: "elab_emit_vec_elems es' st1 = Inr (vs, \<alpha>s', st')" and
    eqs: "vals = v # vs" "\<alpha>s = \<alpha> # \<alpha>s'"
    by (auto simp: bind_res_def split: sum.splits ty.splits)
  from "8.IH"(1)[OF "8.prems"(1) re] obtain ops1 sv1 laws1 ssa_s1 ssa_tys1 where
    op1: "elab_ops_rev st1 = rev ops1 @ elab_ops_rev st" and
    sl1: "elab_slots st1 = elab_slots st" and
    ast1: "sym_eval_ast_expr vm laws e = Some (TScalar \<alpha>, sv1, laws1)" and
    ir1: "sym_eval_ir_ops (ssa_s, slots_s, laws) ops1 = Some (ssa_s1, slots_s, laws1)" and
    wf1: "wf_ir_ops (ssa_tys, slot_tys) ops1 = Some (ssa_tys1, slot_tys)" and
    hv: "ssa_s1 v = Some (TScalar \<alpha>, sv1)" and
    rel1: "elab_rel st1 vm laws1 ssa_s1 slots_s ssa_tys1 slot_tys" by blast
  from rel1 have wfs1: "wf_ir_sym_state (length laws1) ssa_s1 slots_s"
    unfolding elab_rel_def by simp
  from wfs1 hv have "sym_val_has_type (length laws1) sv1 (TScalar \<alpha>)"
    unfolding wf_ir_sym_state_def by blast
  then obtain s where sv1_eq: "sv1 = SymScalar s" by (cases sv1) auto
  from "8.IH"(2)[OF refl rel1 res] obtain ops2 ss' laws2 ssa_s2 ssa_tys2 where
    op2: "elab_ops_rev st' = rev ops2 @ elab_ops_rev st1" and
    sl2: "elab_slots st' = elab_slots st1" and
    ast2: "sym_eval_ast_list vm laws1 es' = Some (\<alpha>s', ss', laws2)" and
    ir2: "sym_eval_ir_ops (ssa_s1, slots_s, laws1) ops2 = Some (ssa_s2, slots_s, laws2)" and
    wf2: "wf_ir_ops (ssa_tys1, slot_tys) ops2 = Some (ssa_tys2, slot_tys)" and
    lk2: "sym_lookup_scalars ssa_s2 vs = Some (\<alpha>s', ss')" and
    rel2: "elab_rel st' vm laws2 ssa_s2 slots_s ssa_tys2 slot_tys" by blast
  from sym_eval_ir_ops_ssa_mono[OF ir2, of v "(TScalar \<alpha>, SymScalar s)"] hv sv1_eq
  have ssa_s2_v: "ssa_s2 v = Some (TScalar \<alpha>, SymScalar s)" by simp
  let ?new_ops = "ops1 @ ops2"
  from op1 op2 sl1 sl2 eqs ast1 sv1_eq ast2 ir1 ir2 wf1 wf2 ssa_s2_v lk2 rel2
  show ?case
    by (intro exI[of _ ?new_ops] exI[of _ "s # ss'"] exI[of _ laws2]
              exI[of _ ssa_s2] exI[of _ ssa_tys2]) simp
qed

lemma elab_store_slot_sim:
  assumes rel: "elab_rel st vm laws ssa_s slots_s ssa_tys slot_tys"
    and wt: "wf_ty val_ty"
    and hv: "ssa_s val = Some (val_ty, sv)"
    and sf: "elab_slot_for name val_ty st = (slot, st1)"
    and st': "st2 = elab_emit (IRStore val slot) st1"
  shows "\<exists>new_ops slots_s' slot_tys'.
           elab_ops_rev st2 = rev new_ops @ elab_ops_rev st \<and>
           sym_eval_ir_ops (ssa_s, slots_s, laws) new_ops = Some (ssa_s, slots_s', laws) \<and>
           wf_ir_ops (ssa_tys, slot_tys) new_ops = Some (ssa_tys, slot_tys') \<and>
           elab_rel st2 (vm(name \<mapsto> (val_ty, sv))) laws ssa_s slots_s' ssa_tys slot_tys'"
proof -
  from rel have
    h1: "wf_sym_env (length laws) vm" and
    h2: "wf_ir_sym_state (length laws) ssa_s slots_s" and
    h3: "\<forall>x. ssa_tys x = map_option fst (ssa_s x)" and
    h4: "\<forall>x. slot_tys x = map_option fst (slots_s x)" and
    h5: "\<forall>x \<in> dom ssa_s \<union> dom slots_s. \<exists>i < elab_next_id st. x = print_nat i" and
    h6: "\<forall>n1 n2 s1 \<tau>1 s2 \<tau>2. elab_slots st n1 = Some (s1, \<tau>1) \<longrightarrow>
           elab_slots st n2 = Some (s2, \<tau>2) \<longrightarrow> s1 = s2 \<longrightarrow> n1 = n2" and
    h7: "\<forall>name. case elab_slots st name of
                  None \<Rightarrow> vm name = None
                | Some (slot, \<tau>) \<Rightarrow>
                    (\<exists>sv. vm name = Some (\<tau>, sv) \<and>
                          slots_s slot = Some (\<tau>, Some sv) \<and> wf_ty \<tau>)"
    unfolding elab_rel_def by simp_all
  from h2 hv have tsv: "sym_val_has_type (length laws) sv val_ty"
    unfolding wf_ir_sym_state_def by blast
  from h3 hv have hvt: "ssa_tys val = Some val_ty" by simp
  from h1 tsv have h1': "wf_sym_env (length laws) (vm(name \<mapsto> (val_ty, sv)))"
    unfolding wf_sym_env_def by auto
  show ?thesis
  proof (cases "\<exists>s. elab_slots st name = Some (s, val_ty)")
    case True
    then obtain s where es: "elab_slots st name = Some (s, val_ty)" by blast
    with sf have s_eq: "slot = s" and st1_eq: "st1 = st"
      by (simp_all add: elab_slot_for_def)
    from h7[rule_format, of name] es s_eq obtain sv_old where
      sls: "slots_s slot = Some (val_ty, Some sv_old)" by auto
    from h4 sls have slt: "slot_tys slot = Some val_ty" by simp
    let ?op = "IRStore val slot"
    let ?slots_s' = "slots_s(slot \<mapsto> (val_ty, Some sv))"
    from h2 wt tsv have h2': "wf_ir_sym_state (length laws) ssa_s ?slots_s'"
      unfolding wf_ir_sym_state_def by auto
    from h4 sls have h4': "\<forall>x. slot_tys x = map_option fst (?slots_s' x)" by auto
    from h5 sls have h5': "\<forall>x \<in> dom ssa_s \<union> dom ?slots_s'. \<exists>i < elab_next_id st2. x = print_nat i"
      using st1_eq st' by (auto simp: elab_emit_def)
    have h6': "\<forall>n1 n2 s1 \<tau>1 s2 \<tau>2. elab_slots st2 n1 = Some (s1, \<tau>1) \<longrightarrow>
                 elab_slots st2 n2 = Some (s2, \<tau>2) \<longrightarrow> s1 = s2 \<longrightarrow> n1 = n2"
      using h6 st1_eq st' by (simp add: elab_emit_def)
    have h7': "\<forall>n. case elab_slots st2 n of
                     None \<Rightarrow> (vm(name \<mapsto> (val_ty, sv))) n = None
                   | Some (sl, \<tau>) \<Rightarrow>
                       (\<exists>sv0. (vm(name \<mapsto> (val_ty, sv))) n = Some (\<tau>, sv0) \<and>
                              ?slots_s' sl = Some (\<tau>, Some sv0) \<and> wf_ty \<tau>)"
    proof
      fix n
      show "case elab_slots st2 n of
              None \<Rightarrow> (vm(name \<mapsto> (val_ty, sv))) n = None
            | Some (sl, \<tau>) \<Rightarrow>
                (\<exists>sv0. (vm(name \<mapsto> (val_ty, sv))) n = Some (\<tau>, sv0) \<and>
                       ?slots_s' sl = Some (\<tau>, Some sv0) \<and> wf_ty \<tau>)"
      proof (cases "n = name")
        case True
        with es s_eq st1_eq st' wt show ?thesis by (simp add: elab_emit_def)
      next
        case False
        note ne_n = False
        show ?thesis
        proof (cases "elab_slots st n")
          case None
          with ne_n h7[rule_format, of n] st1_eq st' show ?thesis by (simp add: elab_emit_def)
        next
          case (Some p)
          then obtain sl \<tau> where ep: "elab_slots st n = Some (sl, \<tau>)" by (cases p) auto
          with h6 es s_eq ne_n have ne_sl: "sl \<noteq> slot" by blast
          from h7[rule_format, of n] ep obtain sv0 where
            "vm n = Some (\<tau>, sv0)" "slots_s sl = Some (\<tau>, Some sv0)" "wf_ty \<tau>" by auto
          with ne_n ne_sl ep st1_eq st' show ?thesis by (simp add: elab_emit_def)
        qed
      qed
    qed
    from h1' h2' h3 h4' h5' h6' h7'
    have rel': "elab_rel st2 (vm(name \<mapsto> (val_ty, sv))) laws ssa_s ?slots_s' ssa_tys slot_tys"
      unfolding elab_rel_def by simp
    from st' st1_eq hv sls hvt slt rel'
    show ?thesis
      by (intro exI[of _ "[?op]"] exI[of _ ?slots_s'] exI[of _ slot_tys])
         (simp add: elab_emit_def sym_eval_ir_op_def wf_ir_op_step_def)
  next
    case False
    with sf have
      slot_eq: "slot = print_nat (elab_next_id st)" and
      ops1: "elab_ops_rev st1 = rev [IRAlloca slot val_ty] @ elab_ops_rev st" and
      sl1: "elab_slots st1 = (elab_slots st)(name \<mapsto> (slot, val_ty))" and
      nid1: "elab_next_id st1 = Suc (elab_next_id st)"
      by (auto simp: elab_slot_for_def elab_fresh_def elab_emit_def Let_def
               split: option.splits if_splits)
    note fr = elab_rel_fresh[OF rel]
    let ?op1 = "IRAlloca slot val_ty"
    let ?op2 = "IRStore val slot"
    let ?slots_s1 = "slots_s(slot \<mapsto> (val_ty, None))"
    let ?slot_tys1 = "slot_tys(slot \<mapsto> val_ty)"
    let ?slots_s' = "slots_s(slot \<mapsto> (val_ty, Some sv))"
    have step1: "sym_eval_ir_op (ssa_s, slots_s, laws) ?op1 = Some (ssa_s, ?slots_s1, laws)"
      and wstep1: "wf_ir_op_step (ssa_tys, slot_tys) ?op1 = Some (ssa_tys, ?slot_tys1)"
      using fr slot_eq wt by (simp_all add: sym_eval_ir_op_def wf_ir_op_step_def)
    have step2: "sym_eval_ir_op (ssa_s, ?slots_s1, laws) ?op2 = Some (ssa_s, ?slots_s', laws)"
      and wstep2: "wf_ir_op_step (ssa_tys, ?slot_tys1) ?op2 = Some (ssa_tys, ?slot_tys1)"
      using hv hvt by (simp_all add: sym_eval_ir_op_def wf_ir_op_step_def)
    have slot_nmem_dom: "slot \<notin> dom slots_s"
      using fr(1) slot_eq by (simp add: DistIR.fresh_ssa_def)
    from h2 wt tsv have h2': "wf_ir_sym_state (length laws) ssa_s ?slots_s'"
      unfolding wf_ir_sym_state_def by auto
    from h4 have h4': "\<forall>x. ?slot_tys1 x = map_option fst (?slots_s' x)" by auto
    have h5': "\<forall>x \<in> dom ssa_s \<union> dom ?slots_s'. \<exists>i < elab_next_id st2. x = print_nat i"
    proof
      fix x assume hx: "x \<in> dom ssa_s \<union> dom ?slots_s'"
      show "\<exists>i < elab_next_id st2. x = print_nat i"
      proof (cases "x = slot")
        case True
        with slot_eq nid1 st' show ?thesis by (auto simp: elab_emit_def)
      next
        case False
        with hx h5 obtain i where "i < elab_next_id st" and "x = print_nat i" by auto
        with nid1 st' show ?thesis by (auto simp: elab_emit_def intro: less_SucI)
      qed
    qed
    have h6': "\<forall>n1 n2 s1 \<tau>1 s2 \<tau>2. elab_slots st2 n1 = Some (s1, \<tau>1) \<longrightarrow>
                 elab_slots st2 n2 = Some (s2, \<tau>2) \<longrightarrow> s1 = s2 \<longrightarrow> n1 = n2"
    proof (intro allI impI)
      fix n1 n2 s1 \<tau>1 s2 \<tau>2
      assume p1: "elab_slots st2 n1 = Some (s1, \<tau>1)"
        and p2: "elab_slots st2 n2 = Some (s2, \<tau>2)"
        and eqs: "s1 = s2"
      show "n1 = n2"
      proof (cases "n1 = name")
        case n1_eq: True
        show ?thesis
        proof (cases "n2 = name")
          case True
          with n1_eq show ?thesis by simp
        next
          case False
          with n1_eq p1 p2 eqs sl1 st' have "s1 = slot" and "elab_slots st n2 = Some (s2, \<tau>2)"
            by (simp_all add: elab_emit_def)
          with h7[rule_format, of n2] eqs slot_nmem_dom show ?thesis by auto
        qed
      next
        case n1_ne: False
        show ?thesis
        proof (cases "n2 = name")
          case True
          with n1_ne p1 p2 eqs sl1 st' have "s2 = slot" and "elab_slots st n1 = Some (s1, \<tau>1)"
            by (simp_all add: elab_emit_def)
          with h7[rule_format, of n1] eqs slot_nmem_dom show ?thesis by auto
        next
          case False
          with n1_ne p1 p2 eqs sl1 st' h6 show ?thesis by (simp add: elab_emit_def)
        qed
      qed
    qed
    have h7': "\<forall>n. case elab_slots st2 n of
                     None \<Rightarrow> (vm(name \<mapsto> (val_ty, sv))) n = None
                   | Some (sl, \<tau>) \<Rightarrow>
                       (\<exists>sv0. (vm(name \<mapsto> (val_ty, sv))) n = Some (\<tau>, sv0) \<and>
                              ?slots_s' sl = Some (\<tau>, Some sv0) \<and> wf_ty \<tau>)"
    proof
      fix n
      show "case elab_slots st2 n of
              None \<Rightarrow> (vm(name \<mapsto> (val_ty, sv))) n = None
            | Some (sl, \<tau>) \<Rightarrow>
                (\<exists>sv0. (vm(name \<mapsto> (val_ty, sv))) n = Some (\<tau>, sv0) \<and>
                       ?slots_s' sl = Some (\<tau>, Some sv0) \<and> wf_ty \<tau>)"
      proof (cases "n = name")
        case True
        with sl1 st' wt show ?thesis by (simp add: elab_emit_def)
      next
        case False
        note ne_n = False
        show ?thesis
        proof (cases "elab_slots st n")
          case None
          with ne_n h7[rule_format, of n] sl1 st' show ?thesis by (simp add: elab_emit_def)
        next
          case (Some p)
          then obtain sl \<tau> where ep: "elab_slots st n = Some (sl, \<tau>)" by (cases p) auto
          with h7[rule_format, of n] obtain sv0 where
            hvm: "vm n = Some (\<tau>, sv0)" and hsl: "slots_s sl = Some (\<tau>, Some sv0)" and wft0: "wf_ty \<tau>"
            by auto
          from hsl slot_nmem_dom have ne_sl: "sl \<noteq> slot" by auto
          with ne_n ep sl1 st' hvm hsl wft0 show ?thesis by (simp add: elab_emit_def)
        qed
      qed
    qed
    from h1' h2' h3 h4' h5' h6' h7'
    have rel': "elab_rel st2 (vm(name \<mapsto> (val_ty, sv))) laws ssa_s ?slots_s' ssa_tys ?slot_tys1"
      unfolding elab_rel_def by simp
    from ops1 st' step1 step2 wstep1 wstep2 rel'
    show ?thesis
      by (intro exI[of _ "[?op1, ?op2]"] exI[of _ ?slots_s'] exI[of _ ?slot_tys1])
         (simp add: elab_emit_def)
  qed
qed

lemma elab_emit_stmt_sim:
  assumes rel: "elab_rel st vm laws ssa_s slots_s ssa_tys slot_tys"
    and est: "elab_emit_stmt s st = Inr st'"
  shows "\<exists>new_ops vm' laws' ssa_s' slots_s' ssa_tys' slot_tys'.
           elab_ops_rev st' = rev new_ops @ elab_ops_rev st \<and>
           sym_eval_ast_stmt vm laws s = Some (vm', laws') \<and>
           sym_eval_ir_ops (ssa_s, slots_s, laws) new_ops = Some (ssa_s', slots_s', laws') \<and>
           wf_ir_ops (ssa_tys, slot_tys) new_ops = Some (ssa_tys', slot_tys') \<and>
           elab_rel st' vm' laws' ssa_s' slots_s' ssa_tys' slot_tys'"
proof (cases s)
  case (ASAssign name e)
  with est obtain val val_ty st1 slot st2 where
    re: "elab_emit_expr e st = Inr (val, val_ty, st1)" and
    sf: "elab_slot_for name val_ty st1 = (slot, st2)" and
    st'_eq: "st' = elab_emit (IRStore val slot) st2"
    by (auto simp: elab_emit_stmt_def bind_res_def split: sum.splits prod.splits)
  from elab_emit_expr_sim[OF rel re] obtain ops1 sv laws1 ssa_s1 ssa_tys1 where
    op1: "elab_ops_rev st1 = rev ops1 @ elab_ops_rev st" and
    wvt: "wf_ty val_ty" and
    ast1: "sym_eval_ast_expr vm laws e = Some (val_ty, sv, laws1)" and
    ir1: "sym_eval_ir_ops (ssa_s, slots_s, laws) ops1 = Some (ssa_s1, slots_s, laws1)" and
    wf1: "wf_ir_ops (ssa_tys, slot_tys) ops1 = Some (ssa_tys1, slot_tys)" and
    hv: "ssa_s1 val = Some (val_ty, sv)" and
    rel1: "elab_rel st1 vm laws1 ssa_s1 slots_s ssa_tys1 slot_tys" by blast
  from elab_store_slot_sim[OF rel1 wvt hv sf st'_eq] obtain ops2 slots_s' slot_tys' where
    op2: "elab_ops_rev st' = rev ops2 @ elab_ops_rev st1" and
    ir2: "sym_eval_ir_ops (ssa_s1, slots_s, laws1) ops2 = Some (ssa_s1, slots_s', laws1)" and
    wf2: "wf_ir_ops (ssa_tys1, slot_tys) ops2 = Some (ssa_tys1, slot_tys')" and
    rel': "elab_rel st' (vm(name \<mapsto> (val_ty, sv))) laws1 ssa_s1 slots_s' ssa_tys1 slot_tys'"
    by blast
  let ?new_ops = "ops1 @ ops2"
  from op1 op2 ASAssign ast1 ir1 ir2 wf1 wf2 rel'
  show ?thesis
    by (intro exI[of _ ?new_ops] exI[of _ "vm(name \<mapsto> (val_ty, sv))"]
              exI[of _ laws1] exI[of _ ssa_s1] exI[of _ slots_s']
              exI[of _ ssa_tys1] exI[of _ slot_tys']) simp
next
  case (ASUpdate name bop e)
  with est obtain slot target_ty rhs_val rhs_ty st1 lhs_val st2 res_val res_ty st4 target_slot st5 where
    esl: "elab_slots st name = Some (slot, target_ty)" and
    re: "elab_emit_expr e st = Inr (rhs_val, rhs_ty, st1)" and
    sc: "\<not> ((bop = Mul \<or> bop = Div) \<and> \<not> is_scalar_ty rhs_ty)" and
    fr1: "elab_fresh st1 = (lhs_val, st2)" and
    eop: "elab_emit_op bop lhs_val target_ty rhs_val rhs_ty (elab_emit (IRLoad lhs_val slot target_ty) st2) = Inr (res_val, res_ty, st4)" and
    sf: "elab_slot_for name res_ty st4 = (target_slot, st5)" and
    st'_eq: "st' = elab_emit (IRStore res_val target_slot) st5"
    by (auto simp: elab_emit_stmt_def bind_res_def split: option.splits sum.splits if_splits prod.splits)
  from rel esl obtain sv_x where
    vmx: "vm name = Some (target_ty, sv_x)" and
    sls: "slots_s slot = Some (target_ty, Some sv_x)" and
    wtx: "wf_ty target_ty"
    unfolding elab_rel_def by (auto dest!: spec[where x=name])
  from elab_emit_expr_sim[OF rel re] obtain ops1 sv_e laws1 ssa_s1 ssa_tys1 where
    op1: "elab_ops_rev st1 = rev ops1 @ elab_ops_rev st" and
    sl1: "elab_slots st1 = elab_slots st" and
    wre: "wf_ty rhs_ty" and
    ast1: "sym_eval_ast_expr vm laws e = Some (rhs_ty, sv_e, laws1)" and
    ir1: "sym_eval_ir_ops (ssa_s, slots_s, laws) ops1 = Some (ssa_s1, slots_s, laws1)" and
    wf1: "wf_ir_ops (ssa_tys, slot_tys) ops1 = Some (ssa_tys1, slot_tys)" and
    hrhs: "ssa_s1 rhs_val = Some (rhs_ty, sv_e)" and
    rel1: "elab_rel st1 vm laws1 ssa_s1 slots_s ssa_tys1 slot_tys" by blast
  note fr_l = elab_rel_fresh[OF rel1]
  from fr1 have lhs_eq: "lhs_val = print_nat (elab_next_id st1)"
    and nid2: "elab_next_id st2 = Suc (elab_next_id st1)"
    and ops2: "elab_ops_rev st2 = elab_ops_rev st1"
    and sl2: "elab_slots st2 = elab_slots st1"
    by (auto simp: elab_fresh_def Let_def)
  let ?st3 = "elab_emit (IRLoad lhs_val slot target_ty) st2"
  let ?ssa_s2 = "ssa_s1(lhs_val \<mapsto> (target_ty, sv_x))"
  let ?ssa_tys2 = "ssa_tys1(lhs_val \<mapsto> target_ty)"
  from rel1 have wfs1: "wf_ir_sym_state (length laws1) ssa_s1 slots_s"
    and st1_tys: "\<forall>x. slot_tys x = map_option fst (slots_s x)"
    unfolding elab_rel_def by simp_all
  from wfs1 sls have tsvx: "sym_val_has_type (length laws1) sv_x target_ty"
    unfolding wf_ir_sym_state_def by blast
  from st1_tys sls have slt: "slot_tys slot = Some target_ty" by simp
  have nid3: "elab_next_id ?st3 = Suc (elab_next_id st1)"
    and sl3: "elab_slots ?st3 = elab_slots st1"
    using nid2 sl2 by (simp_all add: elab_emit_def)
  from elab_rel_step_ssa[OF rel1 le_refl nid3 sl3 lhs_eq tsvx]
  have rel3: "elab_rel ?st3 vm laws1 ?ssa_s2 slots_s ?ssa_tys2 slot_tys" .
  have load_ir: "sym_eval_ir_op (ssa_s1, slots_s, laws1) (IRLoad lhs_val slot target_ty) =
                 Some (?ssa_s2, slots_s, laws1)"
    and load_wf: "wf_ir_op_step (ssa_tys1, slot_tys) (IRLoad lhs_val slot target_ty) =
                  Some (?ssa_tys2, slot_tys)"
    using fr_l lhs_eq sls slt wtx by (simp_all add: sym_eval_ir_op_def wf_ir_op_step_def)
  have rhs_ne_lhs: "rhs_val \<noteq> lhs_val"
    using hrhs fr_l(1) lhs_eq by (auto simp: DistIR.fresh_ssa_def)
  from elab_emit_op_sim[OF rel3 _ _ wtx wre eop] hrhs rhs_ne_lhs
  obtain ops3 sv' ssa_s3 ssa_tys3 where
    op3: "elab_ops_rev st4 = rev ops3 @ elab_ops_rev ?st3" and
    wres: "wf_ty res_ty" and
    sop: "sym_op_val target_ty sv_x bop rhs_ty sv_e = Some (res_ty, sv')" and
    ir3: "sym_eval_ir_ops (?ssa_s2, slots_s, laws1) ops3 = Some (ssa_s3, slots_s, laws1)" and
    wf3: "wf_ir_ops (?ssa_tys2, slot_tys) ops3 = Some (ssa_tys3, slot_tys)" and
    hres: "ssa_s3 res_val = Some (res_ty, sv')" and
    rel4: "elab_rel st4 vm laws1 ssa_s3 slots_s ssa_tys3 slot_tys" by simp blast
  from elab_store_slot_sim[OF rel4 wres hres sf st'_eq] obtain ops4 slots_s' slot_tys' where
    op4: "elab_ops_rev st' = rev ops4 @ elab_ops_rev st4" and
    ir4: "sym_eval_ir_ops (ssa_s3, slots_s, laws1) ops4 = Some (ssa_s3, slots_s', laws1)" and
    wf4: "wf_ir_ops (ssa_tys3, slot_tys) ops4 = Some (ssa_tys3, slot_tys')" and
    rel': "elab_rel st' (vm(name \<mapsto> (res_ty, sv'))) laws1 ssa_s3 slots_s' ssa_tys3 slot_tys'"
    by blast
  let ?new_ops = "ops1 @ [IRLoad lhs_val slot target_ty] @ ops3 @ ops4"
  have "elab_ops_rev st' = rev ?new_ops @ elab_ops_rev st"
    using op1 ops2 op3 op4 by (simp add: elab_emit_def)
  with ASUpdate vmx ast1 sc sop ir1 load_ir ir3 ir4 wf1 load_wf wf3 wf4 rel'
  show ?thesis
    by (intro exI[of _ ?new_ops] exI[of _ "vm(name \<mapsto> (res_ty, sv'))"]
              exI[of _ laws1] exI[of _ ssa_s3] exI[of _ slots_s']
              exI[of _ ssa_tys3] exI[of _ slot_tys']) simp
next
  case (ASExpr e)
  with est obtain v \<tau> where re: "elab_emit_expr e st = Inr (v, \<tau>, st')"
    by (auto simp: elab_emit_stmt_def bind_res_def split: sum.splits)
  from elab_emit_expr_sim[OF rel re] obtain new_ops sv laws' ssa_s' ssa_tys' where
    op1: "elab_ops_rev st' = rev new_ops @ elab_ops_rev st" and
    ast1: "sym_eval_ast_expr vm laws e = Some (\<tau>, sv, laws')" and
    ir1: "sym_eval_ir_ops (ssa_s, slots_s, laws) new_ops = Some (ssa_s', slots_s, laws')" and
    wf1: "wf_ir_ops (ssa_tys, slot_tys) new_ops = Some (ssa_tys', slot_tys)" and
    rel': "elab_rel st' vm laws' ssa_s' slots_s ssa_tys' slot_tys" by blast
  from op1 ASExpr ast1 ir1 wf1 rel'
  show ?thesis
    by (intro exI[of _ new_ops] exI[of _ vm] exI[of _ laws']
              exI[of _ ssa_s'] exI[of _ slots_s] exI[of _ ssa_tys'] exI[of _ slot_tys]) simp
qed

lemma elab_emit_stmts_sim:
  "elab_rel st vm laws ssa_s slots_s ssa_tys slot_tys \<Longrightarrow>
   elab_emit_stmts ss st = Inr st' \<Longrightarrow>
   \<exists>new_ops vm' laws' ssa_s' slots_s' ssa_tys' slot_tys'.
     elab_ops_rev st' = rev new_ops @ elab_ops_rev st \<and>
     sym_eval_ast_stmts vm laws ss = Some (vm', laws') \<and>
     sym_eval_ir_ops (ssa_s, slots_s, laws) new_ops = Some (ssa_s', slots_s', laws') \<and>
     wf_ir_ops (ssa_tys, slot_tys) new_ops = Some (ssa_tys', slot_tys') \<and>
     elab_rel st' vm' laws' ssa_s' slots_s' ssa_tys' slot_tys'"
proof (induction ss arbitrary: st vm laws ssa_s slots_s ssa_tys slot_tys)
  case Nil
  then show ?case
    by (intro exI[of _ "[]"] exI[of _ vm] exI[of _ laws]
              exI[of _ ssa_s] exI[of _ slots_s] exI[of _ ssa_tys] exI[of _ slot_tys]) simp
next
  case (Cons s ss')
  from Cons.prems(2) obtain st1 where
    r1: "elab_emit_stmt s st = Inr st1" and
    r2: "elab_emit_stmts ss' st1 = Inr st'"
    by (auto simp: bind_res_def split: sum.splits)
  from elab_emit_stmt_sim[OF Cons.prems(1) r1]
  obtain ops1 vm1 laws1 ssa_s1 slots_s1 ssa_tys1 slot_tys1 where
    op1: "elab_ops_rev st1 = rev ops1 @ elab_ops_rev st" and
    ast1: "sym_eval_ast_stmt vm laws s = Some (vm1, laws1)" and
    ir1: "sym_eval_ir_ops (ssa_s, slots_s, laws) ops1 = Some (ssa_s1, slots_s1, laws1)" and
    wf1: "wf_ir_ops (ssa_tys, slot_tys) ops1 = Some (ssa_tys1, slot_tys1)" and
    rel1: "elab_rel st1 vm1 laws1 ssa_s1 slots_s1 ssa_tys1 slot_tys1" by blast
  from Cons.IH[OF rel1 r2]
  obtain ops2 vm' laws' ssa_s' slots_s' ssa_tys' slot_tys' where
    op2: "elab_ops_rev st' = rev ops2 @ elab_ops_rev st1" and
    ast2: "sym_eval_ast_stmts vm1 laws1 ss' = Some (vm', laws')" and
    ir2: "sym_eval_ir_ops (ssa_s1, slots_s1, laws1) ops2 = Some (ssa_s', slots_s', laws')" and
    wf2: "wf_ir_ops (ssa_tys1, slot_tys1) ops2 = Some (ssa_tys', slot_tys')" and
    rel': "elab_rel st' vm' laws' ssa_s' slots_s' ssa_tys' slot_tys'" by blast
  from op1 op2 ast1 ast2 ir1 ir2 wf1 wf2 rel'
  show ?case
    by (intro exI[of _ "ops1 @ ops2"] exI[of _ vm'] exI[of _ laws']
              exI[of _ ssa_s'] exI[of _ slots_s'] exI[of _ ssa_tys'] exI[of _ slot_tys']) simp
qed

lemma elaborate_ast_sim:
  assumes "elaborate_ast p = Inr ir"
  shows "wf_typed_ir_prog ir \<and>
         (\<exists>s laws. sym_eval_ast p = Some (s, laws) \<and> sym_eval_ir ir = Some (s, laws))"
proof -
  obtain ss ret_e where p_eq: "p = AProg ss ret_e" by (cases p) auto
  with assms obtain st1 ret_val ret_ty st2 where
    rs: "elab_emit_stmts ss elab_init = Inr st1" and
    re: "elab_emit_expr ret_e st1 = Inr (ret_val, ret_ty, st2)" and
    sc: "is_scalar_ty ret_ty" and
    ir_eq: "ir = IRProg (rev (elab_ops_rev st2)) ret_val ret_ty"
    by (auto simp: elaborate_ast_def bind_res_def split: sum.splits prod.splits if_splits)
  from elab_emit_stmts_sim[OF elab_rel_init rs]
  obtain ops1 vm1 laws1 ssa_s1 slots_s1 ssa_tys1 slot_tys1 where
    op1: "elab_ops_rev st1 = rev ops1 @ elab_ops_rev elab_init" and
    ast1: "sym_eval_ast_stmts Map.empty [] ss = Some (vm1, laws1)" and
    ir1: "sym_eval_ir_ops (Map.empty, Map.empty, []) ops1 = Some (ssa_s1, slots_s1, laws1)" and
    wf1: "wf_ir_ops (Map.empty, Map.empty) ops1 = Some (ssa_tys1, slot_tys1)" and
    rel1: "elab_rel st1 vm1 laws1 ssa_s1 slots_s1 ssa_tys1 slot_tys1" by blast
  from elab_emit_expr_sim[OF rel1 re]
  obtain ops2 sv2 laws2 ssa_s2 ssa_tys2 where
    op2: "elab_ops_rev st2 = rev ops2 @ elab_ops_rev st1" and
    wt2: "wf_ty ret_ty" and
    ast2: "sym_eval_ast_expr vm1 laws1 ret_e = Some (ret_ty, sv2, laws2)" and
    ir2: "sym_eval_ir_ops (ssa_s1, slots_s1, laws1) ops2 = Some (ssa_s2, slots_s1, laws2)" and
    wf2: "wf_ir_ops (ssa_tys1, slot_tys1) ops2 = Some (ssa_tys2, slot_tys1)" and
    h2: "ssa_s2 ret_val = Some (ret_ty, sv2)" and
    rel2: "elab_rel st2 vm1 laws2 ssa_s2 slots_s1 ssa_tys2 slot_tys1" by blast
  from sc obtain \<alpha> where ty_eq: "ret_ty = TScalar \<alpha>" by (cases ret_ty) auto
  from rel2 have wfs2: "wf_ir_sym_state (length laws2) ssa_s2 slots_s1"
    by (simp add: elab_rel_def)
  from wfs2 h2 ty_eq have "sym_val_has_type (length laws2) sv2 (TScalar \<alpha>)"
    unfolding wf_ir_sym_state_def by blast
  then obtain s where sv2_eq: "sv2 = SymScalar s" by (cases sv2) auto
  have ops_eq: "rev (elab_ops_rev st2) = ops1 @ ops2"
    using op1 op2 by (simp add: elab_init_def)
  have ret_dom: "ret_val \<in> dom ssa_s2" using h2 by blast
  from rel2 have dt2: "\<forall>x. ssa_tys2 x = map_option fst (ssa_s2 x)"
    and bnd2: "\<forall>x \<in> dom ssa_s2 \<union> dom slots_s1. \<exists>i < elab_next_id st2. x = print_nat i"
    unfolding elab_rel_def by simp_all
  from dt2 h2 have h2_ty: "ssa_tys2 ret_val = Some ret_ty" by simp
  from bnd2[rule_format] ret_dom obtain i where "ret_val = print_nat i" by blast
  then have ret_wf: "wf_ssa_name ret_val" by simp
  have wf_ir: "wf_typed_ir_prog ir"
    using ir_eq ops_eq wt2 ret_wf wf1 wf2 h2_ty
    by (simp add: wf_typed_ir_prog_def)
  have sym_ast: "sym_eval_ast p = Some (s, laws2)"
    using p_eq ast1 ast2 ty_eq sv2_eq
    by (simp add: sym_eval_ast_def)
  have sym_ir: "sym_eval_ir ir = Some (s, laws2)"
    using ir_eq ops_eq ir1 ir2 h2 sc sv2_eq
    by (simp add: sym_eval_ir_def)
  from wf_ir sym_ast sym_ir show ?thesis by blast
qed

section \<open>Top-Level Elaborator Correctness and Text-Level Soundness\<close>

theorem elaborate_ast_wf_typed_ir_prog:
  assumes "elaborate_ast p = Inr ir"
  shows "wf_typed_ir_prog ir"
  using elaborate_ast_sim[OF assms] by blast

theorem elaborate_ast_correct:
  "\<forall>p ir L. wf_law_env L \<longrightarrow> has_type_p Map.empty (interp_prog L p) \<longrightarrow>
     elaborate_ast p = Inr ir \<longrightarrow>
     denote_p Map.empty Map.empty (interp_prog L p) = denote_ir L ir"
proof (intro allI impI)
  fix p ir L
  assume wfl: "wf_law_env L"
    and elab_ok: "elaborate_ast p = Inr ir"
  from elaborate_ast_sim[OF elab_ok] obtain s laws where
    ast_ok: "sym_eval_ast p = Some (s, laws)" and
    ir_ok: "sym_eval_ir ir = Some (s, laws)" by blast
  from sym_eval_ast_sound[OF wfl ast_ok] sym_eval_ir_sound[OF wfl ir_ok]
  show "denote_p Map.empty Map.empty (interp_prog L p) = denote_ir L ir"
    by simp
qed

theorem compile_pre_text_sound:
  assumes "SourceSyntax.parse_src src = Some ast"
    and "elaborate_ast ast = Inr ir"
    and "wf_law_env L"
  shows "wf_typed_ir_prog ir \<and>
         MLIRSyntax.parse_mlir (MLIRSyntax.print_mlir ir) = Some ir \<and>
         (\<exists>\<mu>. denote_p Map.empty Map.empty (interp_prog L ast) = Some \<mu> \<and>
              denote_ir L ir = Some \<mu>)"
proof -
  from elaborate_ast_sim[OF assms(2)] obtain s laws where
    wf_ir: "wf_typed_ir_prog ir" and
    ast_ok: "sym_eval_ast ast = Some (s, laws)" and
    ir_ok: "sym_eval_ir ir = Some (s, laws)" by blast
  from parse_print_mlir_roundtrip[OF wf_ir]
  have rt: "MLIRSyntax.parse_mlir (MLIRSyntax.print_mlir ir) = Some ir" .
  from sym_eval_ast_sound[OF assms(3) ast_ok] sym_eval_ir_sound[OF assms(3) ir_ok]
  obtain \<mu> where "denote_p Map.empty Map.empty (interp_prog L ast) = Some \<mu>"
    and "denote_ir L ir = Some \<mu>" by blast
  with wf_ir rt show ?thesis by blast
qed

theorem compile_pre_text_complete_roundtrip:
  assumes "wf_ast_syntax ast"
    and "wf_law_env L"
    and "has_type_p Map.empty (interp_prog L ast)"
  shows "\<exists>ir. SourceSyntax.parse_src (SourceSyntax.print_src ast) = Some ast \<and>
              elaborate_ast ast = Inr ir \<and>
              wf_typed_ir_prog ir \<and>
              MLIRSyntax.parse_mlir (MLIRSyntax.print_mlir ir) = Some ir \<and>
              denote_p Map.empty Map.empty (interp_prog L ast) = denote_ir L ir"
proof -
  from parse_print_src_roundtrip[OF assms(1)]
  have src_rt: "SourceSyntax.parse_src (SourceSyntax.print_src ast) = Some ast" .
  from elaborate_ast_complete[OF assms(3)] obtain ir where
    elab: "elaborate_ast ast = Inr ir" by blast
  from compile_pre_text_sound[OF src_rt elab assms(2)]
  show ?thesis using src_rt elab by auto
qed

end
