theory MLIRParserProofs
  imports MLIRLexerProofs
begin

section \<open>Roadmap\<close>

text \<open>
  Parser inversion and full generic MLIR syntactic round-trip:
  \<^item> Type, attribute, and SSA-list parser inversion
    (\<open>parse_scalar_ty_toks\<close>, \<open>parse_ty_toks\<close>, \<open>parse_memref_ty_toks\<close>, \<open>parse_rat_attr_toks\<close>)
  \<^item> Operation and operation-list parser inversion
    (\<open>parse_mlir_op_toks\<close>, \<open>parse_mlir_ops_toks\<close>)
  \<^item> Program-level token round-trip (\<open>parse_mlir_toks_roundtrip\<close>)
    culminating in \<open>parse_print_mlir_roundtrip\<close>
\<close>

section \<open>Type, Attribute, and List Parser Inversion\<close>

lemma expect_toks_append[simp]:
  "expect_toks pat (pat @ rest) = Some rest"
  by (induction pat) simp_all

lemma parse_scalar_ty_toks[simp]:
  "parse_scalar_ty (toks_of_scalar_ty st @ rest) = Some (st, rest)"
  by (cases st)
     (simp_all add: parse_scalar_ty_def vdist_real_ty_toks_def vdist_dist_ty_toks_def)

lemma parse_scalar_tys_tail_toks:
  "parse_scalar_tys_tail (concat (map (\<lambda>st. MTComma # toks_of_scalar_ty st) sts) @ MTRAngle # rest) =
     Some (sts, rest)"
proof (induction sts)
  case Nil
  then show ?case by (subst parse_scalar_tys_tail.simps) simp
next
  case (Cons st sts')
  show ?case
    by (subst parse_scalar_tys_tail.simps) (simp add: Cons.IH)
qed

lemma parse_ty_toks[simp]:
  "wf_ty t \<Longrightarrow> parse_ty (toks_of_ty t @ rest) = Some (t, rest)"
proof (cases t)
  case (TScalar st)
  then show ?thesis
    by (cases st)
       (simp_all add: parse_ty_def parse_scalar_ty_def
                      vdist_real_ty_toks_def vdist_dist_ty_toks_def)
next
  case (TVec sts)
  assume "wf_ty t"
  with TVec obtain st sts' where sts_eq: "sts = st # sts'" by (cases sts) auto
  show ?thesis
    using TVec sts_eq parse_scalar_tys_tail_toks[of sts' rest]
    by (simp add: parse_ty_def)
qed

lemma parse_memref_ty_toks[simp]:
  "wf_ty t \<Longrightarrow> parse_memref_ty (toks_of_memref_ty t @ rest) = Some (t, rest)"
  by (simp add: parse_memref_ty_def toks_of_memref_ty_def)

lemma parse_int_tok_toks[simp]:
  "parse_int_tok (toks_of_int i @ rest) = Some (i, rest)"
  by (auto simp: parse_int_tok_def toks_of_int_def)

lemma parse_rat_attr_toks[simp]:
  "parse_rat_attr (toks_of_rat r @ rest) = Some (r, rest)"
proof -
  obtain n d where nd: "quotient_of r = (n, d)" by (cases "quotient_of r") auto
  from quotient_of_denom_pos[OF nd] have d_pos: "d > 0" .
  have frac_eq: "Rat.Fract n d = r"
  proof (cases r)
    case (Fract a b)
    with nd quotient_of_eq[of a b n d] show ?thesis by simp
  qed
  show ?thesis
    using nd d_pos frac_eq
    by (simp add: parse_rat_attr_def toks_of_rat_def)
qed

lemma parse_ssa_list_tail_toks:
  "parse_ssa_list_tail (concat (map (\<lambda>e. [MTComma, MTSSA e]) es) @ MTRParen # rest) =
     Some (es, rest)"
  by (induction es) simp_all

lemma parse_ssa_list_toks:
  assumes "es \<noteq> []"
  shows "parse_ssa_list (tl (concat (map (\<lambda>e. [MTComma, MTSSA e]) es)) @ MTRParen # rest) =
           Some (es, rest)"
  using assms
proof (cases es)
  case Nil
  with assms show ?thesis by simp
next
  case (Cons e es')
  then show ?thesis using parse_ssa_list_tail_toks[of es' rest] by simp
qed

lemma parse_ty_list_tail_toks:
  assumes "\<forall>t \<in> set ts. wf_ty t"
  shows "parse_ty_list_tail
           (concat (map (\<lambda>t. MTComma # toks_of_ty t) ts) @ MTRParen # rest) =
           Some (ts, rest)"
  using assms
proof (induction ts)
  case Nil
  show ?case by (subst parse_ty_list_tail.simps) simp
next
  case (Cons t ts')
  from Cons.prems have wf_t: "wf_ty t" and wf_ts': "\<forall>x \<in> set ts'. wf_ty x" by simp_all
  show ?case
    by (subst parse_ty_list_tail.simps) (simp add: wf_t Cons.IH[OF wf_ts'])
qed

lemma parse_ty_list_toks:
  assumes "ts \<noteq> []" "\<forall>t \<in> set ts. wf_ty t"
  shows "parse_ty_list (tl (concat (map (\<lambda>t. MTComma # toks_of_ty t) ts)) @ MTRParen # rest) =
           Some (ts, rest)"
proof -
  from assms(1) obtain t ts' where ts_eq: "ts = t # ts'" by (cases ts) auto
  from assms(2) ts_eq have wf_t: "wf_ty t" and wf_ts': "\<forall>x \<in> set ts'. wf_ty x" by simp_all
  show ?thesis
    unfolding ts_eq
    using wf_t parse_ty_list_tail_toks[OF wf_ts']
    by (simp add: parse_ty_list_def)
qed

section \<open>Operation and Program Round-Trip Theorem\<close>

lemma parse_binop_print_binop[simp]:
  "parse_binop_name (print_binop_name bop) = Some bop"
  by (cases bop) (simp_all add: parse_binop_name_def)

lemma print_binop_not_other[simp]:
  "print_binop_name bop \<noteq> ''memref.alloca''"
  "print_binop_name bop \<noteq> ''memref.load''"
  "print_binop_name bop \<noteq> ''vdist.const''"
  "print_binop_name bop \<noteq> ''vdist.dist''"
  "print_binop_name bop \<noteq> ''vdist.dot''"
  "print_binop_name bop \<noteq> ''vdist.vec''"
  "print_binop_name bop \<noteq> ''vdist.extract''"
  "print_binop_name bop \<noteq> ''vdist.instance''"
  "print_binop_name bop \<noteq> ''vdist.return''"
  by (cases bop; simp)+

lemma parse_binary_ssa_sig_toks:
  "wf_ty l_ty \<Longrightarrow> wf_ty r_ty \<Longrightarrow> wf_ty res_ty \<Longrightarrow>
   parse_binary_ssa_sig
     (MTLParen # MTSSA l # MTComma # MTSSA r # MTRParen # MTColon # MTLParen #
      toks_of_ty l_ty @ MTComma # toks_of_ty r_ty @ MTRParen # MTArrow #
      toks_of_ty res_ty @ rest) =
     Some ((l, r, res_ty), rest)"
  by (simp add: parse_binary_ssa_sig_def)

declare parse_binary_ssa_sig_toks[simp]

lemma parse_mlir_op_toks:
  assumes "wf_ir_op_step (ssa_tys, slot_tys) op = Some env'"
          "\<forall>x \<in> dom ssa_tys. \<exists>t. ssa_tys x = Some t \<and> wf_ty t"
          "\<forall>x \<in> dom slot_tys. \<exists>t. slot_tys x = Some t \<and> wf_ty t"
  shows "parse_mlir_op (toks_of_ir_op ssa_tys slot_tys op @ rest) = Some (op, rest)"
proof (cases op)
  case (IRAlloca dst t)
  with assms(1) have wf_t: "wf_ty t" by (auto simp: wf_ir_op_step_def split: if_splits)
  show ?thesis
    using IRAlloca wf_t
    by (simp add: parse_mlir_op_def toks_of_ir_op_def parse_alloca_attrs_def alloca_attrs_toks_def)
next
  case (IRStore val slot)
  with assms(1) obtain \<tau> where s1: "ssa_tys val = Some \<tau>" and s2: "slot_tys slot = Some \<tau>"
    by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
  from s1 assms(2) have wf_t: "wf_ty \<tau>" by (auto simp: dom_def)
  from s1 s2 have lk1: "lookup_ty ssa_tys val = \<tau>" and lk2: "lookup_ty slot_tys slot = \<tau>"
    by (simp_all add: lookup_ty_def)
  show ?thesis
    using IRStore wf_t lk1 lk2
    by (simp add: parse_mlir_op_def toks_of_ir_op_def mlir_void_sig_toks_def)
next
  case (IRLoad dst slot t)
  with assms(1) have wf_t: "wf_ty t" by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
  show ?thesis
    using IRLoad wf_t
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRConst dst r)
  show ?thesis
    using IRConst
    by (simp add: parse_mlir_op_def toks_of_ir_op_def vdist_real_ty_toks_def)
next
  case (IRDist dst law)
  show ?thesis
    using IRDist
    by (simp add: parse_mlir_op_def toks_of_ir_op_def vdist_dist_ty_toks_def)
next
  case (IROp dst bop l r res_t)
  with assms(1) obtain l_ty r_ty where wf_res: "wf_ty res_t"
    and sl: "ssa_tys l = Some l_ty" and sr: "ssa_tys r = Some r_ty"
    by (auto simp: wf_ir_op_step_def split: option.splits if_splits)
  from sl assms(2) have wf_tl: "wf_ty (lookup_ty ssa_tys l)" by (auto simp: lookup_ty_def dom_def)
  from sr assms(2) have wf_tr: "wf_ty (lookup_ty ssa_tys r)" by (auto simp: lookup_ty_def dom_def)
  show ?thesis
    using IROp wf_res wf_tl wf_tr
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRDot dst l r res_t)
  with assms(1) obtain ls rs where wf_res: "wf_ty res_t"
    and sl: "ssa_tys l = Some (TVec ls)" and sr: "ssa_tys r = Some (TVec rs)"
    by (auto simp: wf_ir_op_step_def split: option.splits ty.splits if_splits)
  from sl assms(2) have wf_tl: "wf_ty (lookup_ty ssa_tys l)" by (auto simp: lookup_ty_def dom_def)
  from sr assms(2) have wf_tr: "wf_ty (lookup_ty ssa_tys r)" by (auto simp: lookup_ty_def dom_def)
  show ?thesis
    using IRDot wf_res wf_tl wf_tr
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRVec dst elems res_t)
  with assms(1) have elems_ne: "elems \<noteq> []" and wf_res: "wf_ty res_t"
    and all_e: "\<forall>e \<in> set elems. \<exists>\<alpha>. ssa_tys e = Some (TScalar \<alpha>)"
    by (auto simp: wf_ir_op_step_def split: if_splits)
  have wf_tys: "\<forall>t \<in> set (map (\<lambda>e. lookup_ty ssa_tys e) elems). wf_ty t"
    using all_e by (auto simp: lookup_ty_def)
  have map_concat:
    "concat (map (\<lambda>e. MTComma # toks_of_ty (lookup_ty ssa_tys e)) elems) =
     concat (map (\<lambda>t. MTComma # toks_of_ty t) (map (\<lambda>e. lookup_ty ssa_tys e) elems))"
    by (simp add: comp_def)
  have tl_concat:
    "tl (concat (map (\<lambda>e. MTComma # toks_of_ty (lookup_ty ssa_tys e)) elems)) =
     tl (concat (map (\<lambda>t. MTComma # toks_of_ty t) (map (\<lambda>e. lookup_ty ssa_tys e) elems)))"
    using map_concat by simp
  have map_ne: "map (\<lambda>e. lookup_ty ssa_tys e) elems \<noteq> []" using elems_ne by simp
  show ?thesis
    using IRVec wf_res parse_ssa_list_toks[OF elems_ne]
      parse_ty_list_toks[OF map_ne wf_tys] tl_concat
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRExtract dst v idx res_t)
  with assms(1) obtain \<alpha>s where wf_res: "wf_ty res_t" and sv: "ssa_tys v = Some (TVec \<alpha>s)"
    by (auto simp: wf_ir_op_step_def split: option.splits ty.splits if_splits)
  from sv assms(2) have wf_tv: "wf_ty (lookup_ty ssa_tys v)" by (auto simp: lookup_ty_def dom_def)
  show ?thesis
    using IRExtract wf_res wf_tv
    by (simp add: parse_mlir_op_def toks_of_ir_op_def)
next
  case (IRInstance dst x)
  show ?thesis
    using IRInstance
    by (simp add: parse_mlir_op_def toks_of_ir_op_def vdist_dist_ty_toks_def)
qed

lemma toks_of_ir_op_head:
  "(\<exists>s r. toks_of_ir_op ssa_tys slot_tys op = MTString s # r \<and> s \<noteq> ''vdist.return'') \<or>
   (\<exists>d r. toks_of_ir_op ssa_tys slot_tys op = MTSSA d # r)"
  by (cases op) (auto simp: toks_of_ir_op_def)

lemma parse_mlir_ops_toks:
  assumes "wf_ir_ops (ssa_tys, slot_tys) ops = Some env'"
          "\<forall>x \<in> dom ssa_tys. wf_ssa_name x \<and> (\<exists>t. ssa_tys x = Some t \<and> wf_ty t)"
          "\<forall>x \<in> dom slot_tys. wf_ssa_name x \<and> (\<exists>t. slot_tys x = Some t \<and> wf_ty t)"
  shows "parse_mlir_ops
           (toks_of_ir_ops ssa_tys slot_tys ops @ MTString ''vdist.return'' # rest) =
           Some (ops, MTString ''vdist.return'' # rest)"
  using assms
proof (induction ops arbitrary: ssa_tys slot_tys)
  case Nil
  show ?case by (subst parse_mlir_ops.simps) simp
next
  case (Cons op ops')
  from Cons.prems(1) obtain ssa_tys' slot_tys'
    where step: "wf_ir_op_step (ssa_tys, slot_tys) op = Some (ssa_tys', slot_tys')"
      and rest_wf: "wf_ir_ops (ssa_tys', slot_tys') ops' = Some env'"
    by (auto split: option.splits)
  have step_eq: "step_ir_tys (ssa_tys, slot_tys) op = (ssa_tys', slot_tys')"
    using wf_ir_op_step_tys[OF step] by simp
  have dom_ok:
    "\<forall>x \<in> dom ssa_tys'. wf_ssa_name x \<and> (\<exists>t. ssa_tys' x = Some t \<and> wf_ty t)"
    "\<forall>x \<in> dom slot_tys'. wf_ssa_name x \<and> (\<exists>t. slot_tys' x = Some t \<and> wf_ty t)"
    using wf_ir_op_step_ssa_wf[OF step Cons.prems(2,3)]
    by blast+
  have dom_ty:
    "\<forall>x \<in> dom ssa_tys. \<exists>t. ssa_tys x = Some t \<and> wf_ty t"
    "\<forall>x \<in> dom slot_tys. \<exists>t. slot_tys x = Some t \<and> wf_ty t"
    using Cons.prems(2,3) by blast+
  have IH: "parse_mlir_ops
              (toks_of_ir_ops ssa_tys' slot_tys' ops' @ MTString ''vdist.return'' # rest) =
              Some (ops', MTString ''vdist.return'' # rest)"
    by (rule Cons.IH[OF rest_wf dom_ok])
  have pop: "parse_mlir_op
               (toks_of_ir_op ssa_tys slot_tys op @
                toks_of_ir_ops ssa_tys' slot_tys' ops' @ MTString ''vdist.return'' # rest) =
               Some (op, toks_of_ir_ops ssa_tys' slot_tys' ops' @ MTString ''vdist.return'' # rest)"
    by (rule parse_mlir_op_toks[OF step dom_ty])
  show ?case
    using toks_of_ir_op_head[of ssa_tys slot_tys op] pop IH step_eq
    by (subst parse_mlir_ops.simps) auto
qed

lemma parse_mlir_toks_roundtrip:
  assumes "wf_typed_ir_prog p"
  shows "parse_mlir_toks (toks_of_ir_prog p) = Some p"
proof -
  obtain ops ret_ssa ret_ty where p_eq: "p = IRProg ops ret_ssa ret_ty"
    by (cases p) auto
  from assms p_eq obtain ssa_tys slot_tys where
    wf_ty_ret: "wf_ty ret_ty" and
    wf_ops: "wf_ir_ops (Map.empty, Map.empty) ops = Some (ssa_tys, slot_tys)"
    unfolding wf_typed_ir_prog_def by (auto split: option.splits)
  show ?thesis
    unfolding p_eq parse_mlir_toks_def toks_of_ir_prog_def
      mlir_prog_header_toks_def mlir_prog_trailer_toks_def
    using wf_ty_ret parse_mlir_ops_toks[OF wf_ops]
    by (simp add: parse_func_attrs_def)
qed

theorem parse_print_mlir_roundtrip:
  assumes "wf_typed_ir_prog p"
  shows "parse_mlir (print_mlir p) = Some p"
  using lex_mlir_print_mlir[OF assms] parse_mlir_toks_roundtrip[OF assms]
  by (simp add: parse_mlir_def)

end
