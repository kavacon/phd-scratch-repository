theory RegSyntaxProofs
  imports RegSyntax MLIRLexerProofs MLIRParserProofs
begin

section \<open>Token Representation and Lexer Inversion for \<open>vreg\<close> MLIR\<close>

text \<open>
  Reuses \<open>MLIRLexerProofs\<close> and \<open>MLIRParserProofs\<close> stepping and inversion
  lemmas to prove \<open>parse_print_reg_mlir_roundtrip\<close> with zero proof gaps.
\<close>

definition toks_of_nat_attr :: "string \<Rightarrow> nat \<Rightarrow> mlir_tok list" where
  "toks_of_nat_attr k n = [MTIdent k, MTEq, MTNat n, MTColon, MTIdent ''i64'']"

definition toks_of_i64_attr :: "string \<Rightarrow> int \<Rightarrow> mlir_tok list" where
  "toks_of_i64_attr k v = [MTIdent k, MTEq] @ toks_of_int v @ [MTColon, MTIdent ''i64'']"

definition toks_of_qubit_array_attr :: "qubit_id list \<Rightarrow> mlir_tok list" where
  "toks_of_qubit_array_attr qs =
     (if qs = [] then
        [MTIdent ''qubits'', MTEq, MTIdent ''array'', MTLAngle, MTIdent ''i64'', MTRAngle]
      else
        [MTIdent ''qubits'', MTEq, MTIdent ''array'', MTLAngle, MTIdent ''i64'', MTColon] @
        tl (concat (map (\<lambda>q. [MTComma, MTNat q]) qs)) @ [MTRAngle])"

definition wrap_reg_op_toks :: "string \<Rightarrow> mlir_tok list list \<Rightarrow> mlir_tok list" where
  "wrap_reg_op_toks opname attrs =
     [MTString opname, MTLParen, MTRParen, MTLAngle, MTLBrace] @
     join_sep [MTComma] attrs @ reg_op_sig_toks"

definition toks_of_reg_op :: "reg_op \<Rightarrow> mlir_tok list" where
  "toks_of_reg_op op =
     (case op of
        VRPrepConst r qs v w \<Rightarrow>
          wrap_reg_op_toks ''vreg.prep_const''
            [toks_of_qubit_array_attr qs, toks_of_nat_attr ''reg'' r,
             toks_of_i64_attr ''value'' v, toks_of_nat_attr ''width'' w]
      | VRPrepDist r qs lo hi w \<Rightarrow>
          wrap_reg_op_toks ''vreg.prep_dist''
            [toks_of_qubit_array_attr qs, toks_of_nat_attr ''reg'' r,
             toks_of_i64_attr ''start'' lo, toks_of_i64_attr ''stop'' hi,
             toks_of_nat_attr ''width'' w]
      | VRBinOp bop dst qs lhs rhs w \<Rightarrow>
          wrap_reg_op_toks (print_reg_binop_name bop)
            [toks_of_nat_attr ''dst'' dst, toks_of_nat_attr ''lhs'' lhs,
             toks_of_qubit_array_attr qs, toks_of_nat_attr ''rhs'' rhs,
             toks_of_nat_attr ''width'' w]
      | VRInplace iop target amount w \<Rightarrow>
          wrap_reg_op_toks (print_reg_inplace_name iop)
            [toks_of_nat_attr ''amount'' amount, toks_of_nat_attr ''target'' target,
             toks_of_nat_attr ''width'' w]
      | VRConstInplace iop target c w \<Rightarrow>
          wrap_reg_op_toks (print_reg_const_inplace_name iop)
            [toks_of_i64_attr ''amount'' c, toks_of_nat_attr ''target'' target,
             toks_of_nat_attr ''width'' w]
      | VRRelease r \<Rightarrow>
          wrap_reg_op_toks ''vreg.release'' [toks_of_nat_attr ''reg'' r])"

definition toks_of_reg_prog :: "reg_prog \<Rightarrow> mlir_tok list" where
  "toks_of_reg_prog p =
     (case p of
        RegProg pool ops ret_reg \<Rightarrow>
          mlir_prog_header_toks @
          [MTLAngle, MTLBrace, MTIdent ''function_type'', MTEq,
           MTLParen, MTRParen, MTArrow, MTLParen, MTRParen,
           MTComma, MTIdent ''sym_name'', MTEq, MTString ''main'',
           MTRBrace, MTRAngle, MTLParen, MTLBrace] @
          wrap_reg_op_toks ''vreg.pool'' [toks_of_nat_attr ''qubits'' pool] @
          concat (map toks_of_reg_op ops) @
          wrap_reg_op_toks ''vreg.return'' [toks_of_nat_attr ''reg'' ret_reg] @
          reg_prog_trailer_toks)"

lemma reg_attr_idents_valid[simp]:
  "is_valid_mlir_ident ''qubits''"
  "is_valid_mlir_ident ''array''"
  "is_valid_mlir_ident ''i64''"
  "is_valid_mlir_ident ''reg''"
  "is_valid_mlir_ident ''value''"
  "is_valid_mlir_ident ''width''"
  "is_valid_mlir_ident ''start''"
  "is_valid_mlir_ident ''stop''"
  "is_valid_mlir_ident ''dst''"
  "is_valid_mlir_ident ''lhs''"
  "is_valid_mlir_ident ''rhs''"
  "is_valid_mlir_ident ''amount''"
  "is_valid_mlir_ident ''target''"
  "is_valid_mlir_ident ''function_type''"
  "is_valid_mlir_ident ''sym_name''"
  by (auto simp: is_valid_mlir_ident_def is_ident_start_def is_ident_char_def
                 is_alpha_char_def is_digit_char_def)

lemma reg_non_ident_hd[simp]:
  "\<not> is_ident_char (CHR '' '')"
  "\<not> is_ident_char (CHR ''<'')"
  "\<not> is_ident_char (CHR ''>'')"
  "\<not> is_ident_char (CHR ''}'')"
  "\<not> is_ident_char (CHR '','')"
  "\<not> is_ident_char (CHR '':'' )"
  "\<not> is_ident_char (CHR ''='')"
  "\<not> is_ident_char nl_ch"
  "\<not> is_digit_char (CHR '' '')"
  "\<not> is_digit_char (CHR ''>'')"
  "\<not> is_digit_char (CHR '','')"
  unfolding is_ident_char_def is_alpha_char_def is_digit_char_def is_ws_char_def nl_ch_def
  by (simp_all add: of_char_of of_char_eq_iff[where 'a=nat, symmetric])

lemma lex_mlir_print_nat_attr:
  assumes "is_valid_mlir_ident k" "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (print_nat_attr k n @ cs) =
           map_option (\<lambda>ts. toks_of_nat_attr k n @ ts) (lex_mlir cs)"
  unfolding print_nat_attr_def toks_of_nat_attr_def
  using assms lex_mlir_ident[OF assms(1)] lex_mlir_ident[OF _ assms(2), of "''i64''"]
    lex_mlir_ws[of "CHR '' ''"] lex_mlir_char_tok lex_mlir_nat
  by (simp add: option.map_comp o_def)

lemma lex_mlir_print_nat_attr_nil[simp]:
  assumes "is_valid_mlir_ident k"
  shows "lex_mlir (print_nat_attr k n) = Some (toks_of_nat_attr k n)"
  using lex_mlir_print_nat_attr[OF assms, of "[]" n] by simp

lemma lex_mlir_print_i64_attr:
  assumes "is_valid_mlir_ident k" "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (print_i64_attr k v @ cs) =
           map_option (\<lambda>ts. toks_of_i64_attr k v @ ts) (lex_mlir cs)"
  unfolding print_i64_attr_def toks_of_i64_attr_def toks_of_int_def
  using assms lex_mlir_ident[OF assms(1)] lex_mlir_ident[OF _ assms(2), of "''i64''"]
    lex_mlir_ws[of "CHR '' ''"] lex_mlir_char_tok lex_mlir_int[of "'' : i64'' @ cs" v]
  by (simp add: option.map_comp o_def)

lemma lex_mlir_print_i64_attr_nil[simp]:
  assumes "is_valid_mlir_ident k"
  shows "lex_mlir (print_i64_attr k v) = Some (toks_of_i64_attr k v)"
  using lex_mlir_print_i64_attr[OF assms, of "[]" v] by simp

lemma lex_mlir_join_nat_list:
  assumes "qs \<noteq> []" "cs = [] \<or> \<not> is_digit_char (hd cs)"
  shows "lex_mlir (join_sep '', '' (map print_nat qs) @ cs) =
           map_option (\<lambda>ts. tl (concat (map (\<lambda>q. [MTComma, MTNat q]) qs)) @ ts) (lex_mlir cs)"
  using assms
proof (induction qs)
  case Nil
  then show ?case by (simp add: option.map_ident)
next
  case (Cons q qs')
  show ?case
  proof (cases qs')
    case Nil
    with Cons.prems(2) show ?thesis by (simp add: lex_mlir_nat)
  next
    case (Cons q2 qs'')
    have jc: "join_sep '', '' (map print_nat (q # q2 # qs'')) @ cs =
              print_nat q @ '', '' @ join_sep '', '' (map print_nat (q2 # qs'')) @ cs"
      by simp
    have IH: "lex_mlir (join_sep '', '' (map print_nat (q2 # qs'')) @ cs) =
              map_option (\<lambda>ts. tl (concat (map (\<lambda>q. [MTComma, MTNat q]) (q2 # qs''))) @ ts)
                (lex_mlir cs)"
      using Cons.IH Cons Cons.prems(2) by simp
    show ?thesis
      unfolding Cons jc
      using lex_mlir_nat[of "'', '' @ join_sep '', '' (map print_nat (q2 # qs'')) @ cs" q]
        lex_mlir_char_tok[of "CHR '',''"] lex_mlir_ws[of "CHR '' ''"] IH
      by (simp add: option.map_comp o_def)
  qed
qed

lemma lex_mlir_print_qubit_array_attr:
  assumes "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (print_qubit_array_attr qs @ cs) =
           map_option (\<lambda>ts. toks_of_qubit_array_attr qs @ ts) (lex_mlir cs)"
proof (cases qs)
  case Nil
  show ?thesis
    unfolding Nil print_qubit_array_attr_def toks_of_qubit_array_attr_def
    using lex_mlir_ident[of "''qubits''"] lex_mlir_ident[of "''array''"]
      lex_mlir_ident[of "''i64''"] lex_mlir_ws[of "CHR '' ''"] lex_mlir_char_tok
    by (simp add: option.map_comp o_def)
next
  case (Cons q qs')
  have ne: "qs \<noteq> []" using Cons by simp
  show ?thesis
    unfolding print_qubit_array_attr_def toks_of_qubit_array_attr_def
    using ne lex_mlir_ident[of "''qubits''"] lex_mlir_ident[of "''array''"]
      lex_mlir_ident[of "''i64''"] lex_mlir_ws[of "CHR '' ''"] lex_mlir_char_tok
      lex_mlir_join_nat_list[OF ne, of "''>'' @ cs"]
    by (simp add: option.map_comp o_def)
qed

lemma lex_mlir_print_qubit_array_attr_nil[simp]:
  "lex_mlir (print_qubit_array_attr qs) = Some (toks_of_qubit_array_attr qs)"
  using lex_mlir_print_qubit_array_attr[of "[]" qs] by simp

lemma lex_mlir_join_attrs:
  assumes "length strs = length toks_list"
    and "\<forall>(s, ts) \<in> set (zip strs toks_list). \<forall>cs. (cs = [] \<or> \<not> is_ident_char (hd cs)) \<longrightarrow>
            lex_mlir (s @ cs) = map_option (\<lambda>r. ts @ r) (lex_mlir cs)"
    and "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (join_sep '', '' strs @ cs) =
           map_option (\<lambda>r. join_sep [MTComma] toks_list @ r) (lex_mlir cs)"
  using assms
proof (induction strs toks_list rule: list_induct2)
  case Nil
  then show ?case by (simp add: option.map_ident)
next
  case (Cons s ss t ts)
  show ?case
  proof (cases ss)
    case Nil
    with Cons.hyps have ts_nil: "ts = []" by simp
    from Cons.prems(1) have step: "lex_mlir (s @ cs) = map_option (\<lambda>r. t @ r) (lex_mlir cs)"
      using Cons.prems(2) by auto
    show ?thesis unfolding Nil ts_nil using step by simp
  next
    case (Cons s2 ss')
    from Cons.hyps Cons obtain t2 ts' where ts_eq: "ts = t2 # ts'" by (cases ts) auto
    have jc1: "join_sep '', '' (s # s2 # ss') @ cs = s @ '', '' @ join_sep '', '' (s2 # ss') @ cs"
      by simp
    have jc2: "join_sep [MTComma] (t # t2 # ts') = t @ [MTComma] @ join_sep [MTComma] (t2 # ts')"
      by simp
    have step: "lex_mlir (s @ '', '' @ join_sep '', '' (s2 # ss') @ cs) =
                map_option (\<lambda>r. t @ r) (lex_mlir ('', '' @ join_sep '', '' (s2 # ss') @ cs))"
      using Cons.prems(1) by auto
    have IH: "lex_mlir (join_sep '', '' (s2 # ss') @ cs) =
              map_option (\<lambda>r. join_sep [MTComma] (t2 # ts') @ r) (lex_mlir cs)"
      using Cons.IH Cons ts_eq Cons.prems by auto
    show ?thesis
      unfolding Cons ts_eq jc1 jc2
      using step lex_mlir_char_tok[of "CHR '',''"] lex_mlir_ws[of "CHR '' ''"] IH
      by (simp add: option.map_comp o_def)
  qed
qed

lemma lex_mlir_wrap_reg_op:
  assumes "length strs = length toks_list"
    and "\<forall>(s, ts) \<in> set (zip strs toks_list). \<forall>cs. (cs = [] \<or> \<not> is_ident_char (hd cs)) \<longrightarrow>
            lex_mlir (s @ cs) = map_option (\<lambda>r. ts @ r) (lex_mlir cs)"
    and "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (wrap_reg_op opname strs @ cs) =
           map_option (\<lambda>ts. wrap_reg_op_toks opname toks_list @ ts) (lex_mlir cs)"
  unfolding wrap_reg_op_def wrap_reg_op_toks_def reg_op_sig_toks_def
  using lex_mlir_str lex_mlir_char_tok lex_mlir_ws[of "CHR '' ''"] lex_mlir_arrow
    lex_mlir_join_attrs[OF assms(1,2), of "''}> : () -> ()'' @ cs"]
  by (simp add: option.map_comp o_def)

lemma lex_mlir_print_reg_op:
  assumes "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (print_reg_op op @ cs) =
           map_option (\<lambda>ts. toks_of_reg_op op @ ts) (lex_mlir cs)"
proof (cases op)
  case (VRPrepConst r qs v w)
  show ?thesis
    unfolding VRPrepConst print_reg_op_def toks_of_reg_op_def reg_op.case
    by (rule lex_mlir_wrap_reg_op[OF _ _ assms])
       (auto simp: lex_mlir_print_qubit_array_attr lex_mlir_print_nat_attr lex_mlir_print_i64_attr)
next
  case (VRPrepDist r qs lo hi w)
  show ?thesis
    unfolding VRPrepDist print_reg_op_def toks_of_reg_op_def reg_op.case
    by (rule lex_mlir_wrap_reg_op[OF _ _ assms])
       (auto simp: lex_mlir_print_qubit_array_attr lex_mlir_print_nat_attr lex_mlir_print_i64_attr)
next
  case (VRBinOp bop dst qs lhs rhs w)
  show ?thesis
    unfolding VRBinOp print_reg_op_def toks_of_reg_op_def reg_op.case
    by (rule lex_mlir_wrap_reg_op[OF _ _ assms])
       (auto simp: lex_mlir_print_qubit_array_attr lex_mlir_print_nat_attr)
next
  case (VRInplace iop target amount w)
  show ?thesis
    unfolding VRInplace print_reg_op_def toks_of_reg_op_def reg_op.case
    by (rule lex_mlir_wrap_reg_op[OF _ _ assms])
       (auto simp: lex_mlir_print_nat_attr)
next
  case (VRConstInplace iop target c w)
  show ?thesis
    unfolding VRConstInplace print_reg_op_def toks_of_reg_op_def reg_op.case
    by (rule lex_mlir_wrap_reg_op[OF _ _ assms])
       (auto simp: lex_mlir_print_nat_attr lex_mlir_print_i64_attr)
next
  case (VRRelease r)
  show ?thesis
    unfolding VRRelease print_reg_op_def toks_of_reg_op_def reg_op.case
    by (rule lex_mlir_wrap_reg_op[OF _ _ assms])
       (auto simp: lex_mlir_print_nat_attr)
qed

lemma lex_mlir_print_reg_ops:
  assumes "cs = [] \<or> \<not> is_ident_char (hd cs)"
  shows "lex_mlir (print_reg_ops ops @ cs) =
           map_option (\<lambda>ts. concat (map toks_of_reg_op ops) @ ts) (lex_mlir cs)"
  using assms
proof (induction ops)
  case Nil
  then show ?case by (simp add: option.map_ident)
next
  case (Cons op ops')
  have ws4: "\<forall>c \<in> set ''    ''. is_ws_char c" by simp
  have ws_nl: "is_ws_char nl_ch" by simp
  have ni: "[nl_ch] @ print_reg_ops ops' @ cs = [] \<or>
            \<not> is_ident_char (hd ([nl_ch] @ print_reg_ops ops' @ cs))" by simp
  show ?case
    using lex_mlir_ws_str[OF ws4] lex_mlir_print_reg_op[OF ni, of op]
      lex_mlir_ws[OF ws_nl] Cons.IH[OF Cons.prems]
    by (simp add: option.map_comp o_def)
qed

lemma lex_mlir_print_reg_mlir:
  "lex_mlir (print_reg_mlir p) = Some (toks_of_reg_prog p)"
proof -
  obtain pool ops ret_reg where p_eq: "p = RegProg pool ops ret_reg" by (cases p) auto
  have ws_sp: "is_ws_char (CHR '' '')"
   and ws_nl: "is_ws_char nl_ch"
   and ws2: "\<forall>c \<in> set ''  ''. is_ws_char c"
   and ws4: "\<forall>c \<in> set ''    ''. is_ws_char c"
    by simp_all
  have pool_ok: "lex_mlir (wrap_reg_op ''vreg.pool'' [print_nat_attr ''qubits'' pool] @
                  [nl_ch] @ print_reg_ops ops @ ''    '' @
                  wrap_reg_op ''vreg.return'' [print_nat_attr ''reg'' ret_reg] @ [nl_ch] @
                  ''  }) : () -> ()'' @ [nl_ch] @ ''}) : () -> ()'' @ [nl_ch]) =
                 map_option (\<lambda>ts. wrap_reg_op_toks ''vreg.pool'' [toks_of_nat_attr ''qubits'' pool] @ ts)
                   (lex_mlir ([nl_ch] @ print_reg_ops ops @ ''    '' @
                     wrap_reg_op ''vreg.return'' [print_nat_attr ''reg'' ret_reg] @ [nl_ch] @
                     ''  }) : () -> ()'' @ [nl_ch] @ ''}) : () -> ()'' @ [nl_ch]))"
    by (rule lex_mlir_wrap_reg_op) (auto simp: lex_mlir_print_nat_attr)
  have ret_ok: "lex_mlir (wrap_reg_op ''vreg.return'' [print_nat_attr ''reg'' ret_reg] @ [nl_ch] @
                  ''  }) : () -> ()'' @ [nl_ch] @ ''}) : () -> ()'' @ [nl_ch]) =
                map_option (\<lambda>ts. wrap_reg_op_toks ''vreg.return'' [toks_of_nat_attr ''reg'' ret_reg] @ ts)
                  (lex_mlir ([nl_ch] @ ''  }) : () -> ()'' @ [nl_ch] @ ''}) : () -> ()'' @ [nl_ch]))"
    by (rule lex_mlir_wrap_reg_op) (auto simp: lex_mlir_print_nat_attr)
  show ?thesis
    unfolding p_eq print_reg_mlir_def toks_of_reg_prog_def
      mlir_prog_header_toks_def reg_prog_trailer_toks_def
    using lex_mlir_str lex_mlir_char_tok lex_mlir_ws[OF ws_sp] lex_mlir_ws[OF ws_nl]
      lex_mlir_ws_str[OF ws2] lex_mlir_ws_str[OF ws4]
      lex_mlir_ident[of "''function_type''"] lex_mlir_ident[of "''sym_name''"]
      lex_mlir_arrow pool_ok lex_mlir_print_reg_ops[of "''    '' @ wrap_reg_op ''vreg.return'' [print_nat_attr ''reg'' ret_reg] @ [nl_ch] @ ''  }) : () -> ()'' @ [nl_ch] @ ''}) : () -> ()'' @ [nl_ch]" ops]
      ret_ok
    by (simp add: option.map_comp o_def)
qed

section \<open>Parser Inversion and \<open>vreg\<close> MLIR Round-Trip Theorem\<close>

lemma parse_nat_attr_toks[simp]:
  "parse_nat_attr k (toks_of_nat_attr k n @ rest) = Some (n, rest)"
  by (simp add: parse_nat_attr_def toks_of_nat_attr_def)

lemma parse_i64_attr_toks[simp]:
  "parse_i64_attr k (toks_of_i64_attr k v @ rest) = Some (v, rest)"
  by (simp add: parse_i64_attr_def toks_of_i64_attr_def)

lemma parse_nat_list_tail_toks:
  "parse_nat_list_tail (concat (map (\<lambda>q. [MTComma, MTNat q]) qs) @ MTRAngle # rest) =
     Some (qs, rest)"
  by (induction qs) simp_all

lemma parse_qubit_array_attr_toks[simp]:
  "parse_qubit_array_attr (toks_of_qubit_array_attr qs @ rest) = Some (qs, rest)"
proof (cases qs)
  case Nil
  then show ?thesis by (simp add: parse_qubit_array_attr_def toks_of_qubit_array_attr_def)
next
  case (Cons q qs')
  show ?thesis
    unfolding Cons using parse_nat_list_tail_toks[of qs' rest]
    by (simp add: parse_qubit_array_attr_def toks_of_qubit_array_attr_def)
qed

lemma parse_reg_binop_name_simps[simp]:
  "parse_reg_binop_name (print_reg_binop_name bop) = Some bop"
  "print_reg_binop_name bop \<noteq> ''vreg.prep_const''"
  "print_reg_binop_name bop \<noteq> ''vreg.prep_dist''"
  "print_reg_binop_name bop \<noteq> ''vreg.release''"
  "print_reg_binop_name bop \<noteq> ''vreg.return''"
  by (cases bop; simp add: parse_reg_binop_name_def)+

lemma parse_reg_inplace_name_simps[simp]:
  "parse_reg_inplace_name (print_reg_inplace_name iop) = Some iop"
  "parse_reg_const_inplace_name (print_reg_const_inplace_name iop) = Some iop"
  "print_reg_inplace_name iop \<noteq> ''vreg.prep_const''"
  "print_reg_inplace_name iop \<noteq> ''vreg.prep_dist''"
  "print_reg_inplace_name iop \<noteq> ''vreg.release''"
  "print_reg_inplace_name iop \<noteq> ''vreg.return''"
  "parse_reg_binop_name (print_reg_inplace_name iop) = None"
  "print_reg_const_inplace_name iop \<noteq> ''vreg.prep_const''"
  "print_reg_const_inplace_name iop \<noteq> ''vreg.prep_dist''"
  "print_reg_const_inplace_name iop \<noteq> ''vreg.release''"
  "print_reg_const_inplace_name iop \<noteq> ''vreg.return''"
  "parse_reg_binop_name (print_reg_const_inplace_name iop) = None"
  "parse_reg_inplace_name (print_reg_const_inplace_name iop) = None"
  by (cases iop; simp add: parse_reg_binop_name_def parse_reg_inplace_name_def parse_reg_const_inplace_name_def)+

lemma parse_reg_op_toks[simp]:
  "parse_reg_op (toks_of_reg_op op @ rest) = Some (op, rest)"
  by (cases op)
     (simp_all add: parse_reg_op_def toks_of_reg_op_def wrap_reg_op_toks_def)

lemma toks_of_reg_op_head:
  "\<exists>s r. toks_of_reg_op op = MTString s # r \<and> s \<noteq> ''vreg.return''"
  by (cases op) (auto simp: toks_of_reg_op_def wrap_reg_op_toks_def)

lemma parse_reg_ops_toks:
  "parse_reg_ops (concat (map toks_of_reg_op ops) @ MTString ''vreg.return'' # rest) =
     Some (ops, MTString ''vreg.return'' # rest)"
proof (induction ops)
  case Nil
  show ?case by (subst parse_reg_ops.simps) simp
next
  case (Cons op ops')
  obtain s r where hd_eq: "toks_of_reg_op op = MTString s # r" "s \<noteq> ''vreg.return''"
    using toks_of_reg_op_head by blast
  have step: "parse_reg_op (MTString s # r @ concat (map toks_of_reg_op ops') @ MTString ''vreg.return'' # rest) =
              Some (op, concat (map toks_of_reg_op ops') @ MTString ''vreg.return'' # rest)"
    using parse_reg_op_toks[of op "concat (map toks_of_reg_op ops') @ MTString ''vreg.return'' # rest"] hd_eq(1)
    by simp
  show ?case
    by (subst parse_reg_ops.simps) (simp add: hd_eq step Cons.IH)
qed

lemma parse_reg_mlir_toks_roundtrip:
  "parse_reg_mlir_toks (toks_of_reg_prog p) = Some p"
proof -
  obtain pool ops ret_reg where p_eq: "p = RegProg pool ops ret_reg" by (cases p) auto
  show ?thesis
    unfolding p_eq parse_reg_mlir_toks_def toks_of_reg_prog_def
      parse_reg_func_attrs_def parse_reg_pool_op_def parse_reg_return_op_def
      wrap_reg_op_toks_def mlir_prog_header_toks_def reg_prog_trailer_toks_def
    using parse_reg_ops_toks[of ops]
    by simp
qed

theorem parse_print_reg_mlir_roundtrip:
  assumes "wf_reg_syntax p"
  shows "parse_reg_mlir (print_reg_mlir p) = Some p"
  using lex_mlir_print_reg_mlir[of p] parse_reg_mlir_toks_roundtrip[of p]
  by (simp add: parse_reg_mlir_def)

end
