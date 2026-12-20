theory RegSyntax
  imports RegIR MLIRSyntax
begin

section \<open>Generic \<open>vreg\<close> MLIR Syntax, Parser, and Canonical Printer\<close>

text \<open>
  Parser and canonical generic MLIR printer for the \<open>vreg\<close> dialect matching
  the frozen Section 2 wire format (\<open>--mlir-print-op-generic\<close>) with strict
  ASCII alphabetical attribute ordering. Reuses \<open>MLIRSyntax.lex_mlir\<close> and
  shared token primitives without duplicating lexer definitions.
\<close>

definition reg_op_sig_toks :: "mlir_tok list" where
  "reg_op_sig_toks =
     [MTRBrace, MTRAngle, MTColon, MTLParen, MTRParen, MTArrow, MTLParen, MTRParen]"

definition reg_prog_trailer_toks :: "mlir_tok list" where
  "reg_prog_trailer_toks =
     [MTRBrace, MTRParen, MTColon, MTLParen, MTRParen, MTArrow, MTLParen, MTRParen,
      MTRBrace, MTRParen, MTColon, MTLParen, MTRParen, MTArrow, MTLParen, MTRParen]"

definition parse_nat_attr :: "string \<Rightarrow> mlir_tok list \<Rightarrow> (nat \<times> mlir_tok list) option" where
  "parse_nat_attr name toks =
     (case toks of
        MTIdent k # eq # MTNat n # col # MTIdent ty # rest \<Rightarrow>
          if k = name \<and> eq = MTEq \<and> col = MTColon \<and> ty = ''i64''
          then Some (n, rest) else None
      | _ \<Rightarrow> None)"

lemma parse_nat_attr_len:
  "parse_nat_attr name toks = Some (n, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_nat_attr_def
  by (auto split: list.split_asm mlir_tok.split_asm if_split_asm)

definition parse_i64_attr :: "string \<Rightarrow> mlir_tok list \<Rightarrow> (int \<times> mlir_tok list) option" where
  "parse_i64_attr name toks = do {
     r1 \<leftarrow> expect_toks [MTIdent name, MTEq] toks;
     (v, r2) \<leftarrow> parse_int_tok r1;
     r3 \<leftarrow> expect_toks [MTColon, MTIdent ''i64''] r2;
     Some (v, r3)
   }"

lemma parse_i64_attr_len:
  "parse_i64_attr name toks = Some (v, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_i64_attr_def
  by (auto elim!: option_bind_someE dest!: expect_toks_len parse_int_tok_len)

fun parse_nat_list_tail :: "mlir_tok list \<Rightarrow> (nat list \<times> mlir_tok list) option" where
  "parse_nat_list_tail (MTPunct c # rest) =
     (if c = CHR ''>'' then Some ([], rest)
      else if c = CHR '','' then
        (case rest of
           MTNat q # rest' \<Rightarrow>
             map_option (\<lambda>(qs, r). (q # qs, r)) (parse_nat_list_tail rest')
         | _ \<Rightarrow> None)
      else None)"
| "parse_nat_list_tail _ = None"

lemma parse_nat_list_tail_len:
  "parse_nat_list_tail toks = Some (qs, rest) \<Longrightarrow> length rest < length toks"
proof (induction toks arbitrary: qs rest rule: length_induct)
  case (1 toks)
  obtain c r where toks_eq: "toks = MTPunct c # r"
  proof (cases toks)
    case Nil
    with "1.prems" show ?thesis by simp
  next
    case (Cons a list)
    with "1.prems" show ?thesis by (cases a) (auto intro: that)
  qed
  show ?case
  proof (cases "c = CHR ''>''")
    case True
    with "1.prems" toks_eq show ?thesis by simp
  next
    case False
    with "1.prems" toks_eq obtain q r' qs' where
      "c = CHR '',''" "r = MTNat q # r'" "parse_nat_list_tail r' = Some (qs', rest)"
      by (auto split: if_split_asm list.split_asm mlir_tok.split_asm)
    with "1.IH"[rule_format, of r' qs' rest] toks_eq show ?thesis by simp
  qed
qed

definition parse_qubit_array_attr :: "mlir_tok list \<Rightarrow> (nat list \<times> mlir_tok list) option" where
  "parse_qubit_array_attr toks =
     (case expect_toks [MTIdent ''qubits'', MTEq, MTIdent ''array'', MTLAngle, MTIdent ''i64''] toks of
        None \<Rightarrow> None
      | Some (MTPunct c # rest) \<Rightarrow>
          if c = CHR ''>'' then Some ([], rest)
          else if c = CHR '':'' then
            (case rest of
               MTNat q # rest' \<Rightarrow>
                 map_option (\<lambda>(qs, r). (q # qs, r)) (parse_nat_list_tail rest')
             | _ \<Rightarrow> None)
          else None
      | Some _ \<Rightarrow> None)"

lemma parse_qubit_array_attr_len:
  "parse_qubit_array_attr toks = Some (qs, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_qubit_array_attr_def
  by (auto dest!: expect_toks_len parse_nat_list_tail_len
           split: option.split_asm list.split_asm mlir_tok.split_asm if_split_asm)

definition parse_reg_binop_name :: "string \<Rightarrow> reg_binop option" where
  "parse_reg_binop_name s =
     (if s = ''vreg.add'' then Some RAdd
      else if s = ''vreg.sub'' then Some RSub
      else if s = ''vreg.mul'' then Some RMul
      else None)"

definition parse_reg_inplace_name :: "string \<Rightarrow> reg_inplace_op option" where
  "parse_reg_inplace_name s =
     (if s = ''vreg.add_inplace'' then Some RIAdd
      else if s = ''vreg.sub_inplace'' then Some RISub
      else None)"

definition parse_reg_const_inplace_name :: "string \<Rightarrow> reg_inplace_op option" where
  "parse_reg_const_inplace_name s =
     (if s = ''vreg.add_const_inplace'' then Some RIAdd
      else if s = ''vreg.sub_const_inplace'' then Some RISub
      else None)"

definition parse_reg_op :: "mlir_tok list \<Rightarrow> (reg_op \<times> mlir_tok list) option" where
  "parse_reg_op toks =
     (case toks of
        MTString opname # r0 \<Rightarrow>
          do {
            r1 \<leftarrow> expect_toks [MTLParen, MTRParen, MTLAngle, MTLBrace] r0;
            (op, r2) \<leftarrow>
              (if opname = ''vreg.prep_const'' then do {
                 (qs, a1) \<leftarrow> parse_qubit_array_attr r1;
                 a2 \<leftarrow> expect_toks [MTComma] a1;
                 (r, a3) \<leftarrow> parse_nat_attr ''reg'' a2;
                 a4 \<leftarrow> expect_toks [MTComma] a3;
                 (v, a5) \<leftarrow> parse_i64_attr ''value'' a4;
                 a6 \<leftarrow> expect_toks [MTComma] a5;
                 (w, a7) \<leftarrow> parse_nat_attr ''width'' a6;
                 Some (VRPrepConst r qs v w, a7)
               }
               else if opname = ''vreg.prep_dist'' then do {
                 (qs, a1) \<leftarrow> parse_qubit_array_attr r1;
                 a2 \<leftarrow> expect_toks [MTComma] a1;
                 (r, a3) \<leftarrow> parse_nat_attr ''reg'' a2;
                 a4 \<leftarrow> expect_toks [MTComma] a3;
                 (lo, a5) \<leftarrow> parse_i64_attr ''start'' a4;
                 a6 \<leftarrow> expect_toks [MTComma] a5;
                 (hi, a7) \<leftarrow> parse_i64_attr ''stop'' a6;
                 a8 \<leftarrow> expect_toks [MTComma] a7;
                 (w, a9) \<leftarrow> parse_nat_attr ''width'' a8;
                 Some (VRPrepDist r qs lo hi w, a9)
               }
               else if opname = ''vreg.release'' then do {
                 (r, a1) \<leftarrow> parse_nat_attr ''reg'' r1;
                 Some (VRRelease r, a1)
               }
               else case parse_reg_binop_name opname of
                 Some bop \<Rightarrow> do {
                   (dst, a1) \<leftarrow> parse_nat_attr ''dst'' r1;
                   a2 \<leftarrow> expect_toks [MTComma] a1;
                   (lhs, a3) \<leftarrow> parse_nat_attr ''lhs'' a2;
                   a4 \<leftarrow> expect_toks [MTComma] a3;
                   (qs, a5) \<leftarrow> parse_qubit_array_attr a4;
                   a6 \<leftarrow> expect_toks [MTComma] a5;
                   (rhs, a7) \<leftarrow> parse_nat_attr ''rhs'' a6;
                   a8 \<leftarrow> expect_toks [MTComma] a7;
                   (w, a9) \<leftarrow> parse_nat_attr ''width'' a8;
                   Some (VRBinOp bop dst qs lhs rhs w, a9)
                 }
               | None \<Rightarrow>
                   (case parse_reg_inplace_name opname of
                      Some iop \<Rightarrow> do {
                        (amt, a1) \<leftarrow> parse_nat_attr ''amount'' r1;
                        a2 \<leftarrow> expect_toks [MTComma] a1;
                        (tgt, a3) \<leftarrow> parse_nat_attr ''target'' a2;
                        a4 \<leftarrow> expect_toks [MTComma] a3;
                        (w, a5) \<leftarrow> parse_nat_attr ''width'' a4;
                        Some (VRInplace iop tgt amt w, a5)
                      }
                    | None \<Rightarrow> do {
                        iop \<leftarrow> parse_reg_const_inplace_name opname;
                        (c, a1) \<leftarrow> parse_i64_attr ''amount'' r1;
                        a2 \<leftarrow> expect_toks [MTComma] a1;
                        (tgt, a3) \<leftarrow> parse_nat_attr ''target'' a2;
                        a4 \<leftarrow> expect_toks [MTComma] a3;
                        (w, a5) \<leftarrow> parse_nat_attr ''width'' a4;
                        Some (VRConstInplace iop tgt c w, a5)
                      }));
            r3 \<leftarrow> expect_toks reg_op_sig_toks r2;
            Some (op, r3)
          }
      | _ \<Rightarrow> None)"

lemma parse_reg_op_len:
  assumes "parse_reg_op toks = Some (op, rest)"
  shows "length rest < length toks"
  using assms
  unfolding parse_reg_op_def
  by (auto elim!: option_bind_someE
           dest!: parse_nat_attr_len parse_i64_attr_len parse_qubit_array_attr_len expect_toks_len
           split: list.split_asm mlir_tok.split_asm if_split_asm option.split_asm)

function parse_reg_ops :: "mlir_tok list \<Rightarrow> (reg_op list \<times> mlir_tok list) option" where
  "parse_reg_ops toks =
     (case toks of
        MTString s # rest \<Rightarrow>
          if s = ''vreg.return'' then Some ([], MTString s # rest)
          else do {
            (op, r') \<leftarrow> parse_reg_op (MTString s # rest);
            (ops, r'') \<leftarrow> parse_reg_ops r';
            Some (op # ops, r'')
          }
      | _ \<Rightarrow> None)"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure length")
     (auto elim!: option_bind_someE dest!: parse_reg_op_len)

declare parse_reg_ops.simps[simp del]

definition parse_reg_func_attrs :: "mlir_tok list \<Rightarrow> mlir_tok list option" where
  "parse_reg_func_attrs toks =
     (case expect_toks
             [MTLAngle, MTLBrace, MTIdent ''function_type'', MTEq,
              MTLParen, MTRParen, MTArrow, MTLParen, MTRParen,
              MTComma, MTIdent ''sym_name'', MTEq, MTString ''main'',
              MTRBrace, MTRAngle] toks of
        Some rest \<Rightarrow> Some rest
      | None \<Rightarrow>
          expect_toks
            [MTLAngle, MTLBrace, MTIdent ''sym_name'', MTEq, MTString ''main'',
             MTComma, MTIdent ''function_type'', MTEq,
             MTLParen, MTRParen, MTArrow, MTLParen, MTRParen,
             MTRBrace, MTRAngle] toks)"

definition parse_reg_pool_op :: "mlir_tok list \<Rightarrow> (nat \<times> mlir_tok list) option" where
  "parse_reg_pool_op toks = do {
     r1 \<leftarrow> expect_toks [MTString ''vreg.pool'', MTLParen, MTRParen, MTLAngle, MTLBrace] toks;
     (pool, r2) \<leftarrow> parse_nat_attr ''qubits'' r1;
     r3 \<leftarrow> expect_toks reg_op_sig_toks r2;
     Some (pool, r3)
   }"

definition parse_reg_return_op :: "mlir_tok list \<Rightarrow> (reg_id \<times> mlir_tok list) option" where
  "parse_reg_return_op toks = do {
     r1 \<leftarrow> expect_toks [MTString ''vreg.return'', MTLParen, MTRParen, MTLAngle, MTLBrace] toks;
     (ret_reg, r2) \<leftarrow> parse_nat_attr ''reg'' r1;
     r3 \<leftarrow> expect_toks reg_op_sig_toks r2;
     Some (ret_reg, r3)
   }"

definition parse_reg_mlir_toks :: "mlir_tok list \<Rightarrow> reg_prog option" where
  "parse_reg_mlir_toks toks = do {
     r1 \<leftarrow> expect_toks mlir_prog_header_toks toks;
     r2 \<leftarrow> parse_reg_func_attrs r1;
     r3 \<leftarrow> expect_toks [MTLParen, MTLBrace] r2;
     (pool, r4) \<leftarrow> parse_reg_pool_op r3;
     (ops, r5) \<leftarrow> parse_reg_ops r4;
     (ret_reg, r6) \<leftarrow> parse_reg_return_op r5;
     r7 \<leftarrow> expect_toks reg_prog_trailer_toks r6;
     if r7 = [] then Some (RegProg pool ops ret_reg) else None
   }"

definition parse_reg_mlir :: "string \<Rightarrow> reg_prog option" where
  "parse_reg_mlir s = Option.bind (lex_mlir s) parse_reg_mlir_toks"

section \<open>Canonical Generic \<open>vreg\<close> MLIR Printer\<close>

fun print_reg_binop_name :: "reg_binop \<Rightarrow> string" where
  "print_reg_binop_name RAdd = ''vreg.add''"
| "print_reg_binop_name RSub = ''vreg.sub''"
| "print_reg_binop_name RMul = ''vreg.mul''"

fun print_reg_inplace_name :: "reg_inplace_op \<Rightarrow> string" where
  "print_reg_inplace_name RIAdd = ''vreg.add_inplace''"
| "print_reg_inplace_name RISub = ''vreg.sub_inplace''"

fun print_reg_const_inplace_name :: "reg_inplace_op \<Rightarrow> string" where
  "print_reg_const_inplace_name RIAdd = ''vreg.add_const_inplace''"
| "print_reg_const_inplace_name RISub = ''vreg.sub_const_inplace''"

definition print_nat_attr :: "string \<Rightarrow> nat \<Rightarrow> string" where
  "print_nat_attr k n = k @ '' = '' @ print_nat n @ '' : i64''"

definition print_i64_attr :: "string \<Rightarrow> int \<Rightarrow> string" where
  "print_i64_attr k v = k @ '' = '' @ print_int v @ '' : i64''"

definition print_qubit_array_attr :: "qubit_id list \<Rightarrow> string" where
  "print_qubit_array_attr qs =
     (if qs = [] then ''qubits = array<i64>''
      else ''qubits = array<i64: '' @ join_sep '', '' (map print_nat qs) @ ''>'')"

definition wrap_reg_op :: "string \<Rightarrow> string list \<Rightarrow> string" where
  "wrap_reg_op opname attrs =
     quote_mlir_str opname @ ''() <{'' @ join_sep '', '' attrs @ ''}> : () -> ()''"

definition print_reg_op :: "reg_op \<Rightarrow> string" where
  "print_reg_op op =
     (case op of
        VRPrepConst r qs v w \<Rightarrow>
          wrap_reg_op ''vreg.prep_const''
            [print_qubit_array_attr qs, print_nat_attr ''reg'' r,
             print_i64_attr ''value'' v, print_nat_attr ''width'' w]
      | VRPrepDist r qs lo hi w \<Rightarrow>
          wrap_reg_op ''vreg.prep_dist''
            [print_qubit_array_attr qs, print_nat_attr ''reg'' r,
             print_i64_attr ''start'' lo, print_i64_attr ''stop'' hi,
             print_nat_attr ''width'' w]
      | VRBinOp bop dst qs lhs rhs w \<Rightarrow>
          wrap_reg_op (print_reg_binop_name bop)
            [print_nat_attr ''dst'' dst, print_nat_attr ''lhs'' lhs,
             print_qubit_array_attr qs, print_nat_attr ''rhs'' rhs,
             print_nat_attr ''width'' w]
      | VRInplace iop target amount w \<Rightarrow>
          wrap_reg_op (print_reg_inplace_name iop)
            [print_nat_attr ''amount'' amount, print_nat_attr ''target'' target,
             print_nat_attr ''width'' w]
      | VRConstInplace iop target c w \<Rightarrow>
          wrap_reg_op (print_reg_const_inplace_name iop)
            [print_i64_attr ''amount'' c, print_nat_attr ''target'' target,
             print_nat_attr ''width'' w]
      | VRRelease r \<Rightarrow>
          wrap_reg_op ''vreg.release'' [print_nat_attr ''reg'' r])"

fun print_reg_ops :: "reg_op list \<Rightarrow> string" where
  "print_reg_ops [] = ''''"
| "print_reg_ops (op # ops) = ''    '' @ print_reg_op op @ [nl_ch] @ print_reg_ops ops"

definition print_reg_mlir :: "reg_prog \<Rightarrow> string" where
  "print_reg_mlir p =
     (case p of
        RegProg pool ops ret_reg \<Rightarrow>
          quote_mlir_str ''builtin.module'' @ ''() ({'' @ [nl_ch] @
          ''  '' @ quote_mlir_str ''func.func'' @
          ''() <{function_type = () -> (), sym_name = '' @ quote_mlir_str ''main'' @ ''}> ({'' @ [nl_ch] @
          ''    '' @ wrap_reg_op ''vreg.pool'' [print_nat_attr ''qubits'' pool] @ [nl_ch] @
          print_reg_ops ops @
          ''    '' @ wrap_reg_op ''vreg.return'' [print_nat_attr ''reg'' ret_reg] @ [nl_ch] @
          ''  }) : () -> ()'' @ [nl_ch] @
          ''}) : () -> ()'' @ [nl_ch])"

section \<open>Syntactic Well-Formedness\<close>

fun wf_reg_op_syntax :: "reg_op \<Rightarrow> bool" where
  "wf_reg_op_syntax (VRPrepConst _ qs _ w) = (w \<ge> 1 \<and> length qs = w)"
| "wf_reg_op_syntax (VRPrepDist _ qs _ _ w) = (w \<ge> 1 \<and> length qs = w)"
| "wf_reg_op_syntax (VRBinOp _ _ qs _ _ w) = (w \<ge> 1 \<and> length qs = w)"
| "wf_reg_op_syntax (VRInplace _ _ _ w) = (w \<ge> 1)"
| "wf_reg_op_syntax (VRConstInplace _ _ _ w) = (w \<ge> 1)"
| "wf_reg_op_syntax (VRRelease _) = True"

definition wf_reg_syntax :: "reg_prog \<Rightarrow> bool" where
  "wf_reg_syntax p \<longleftrightarrow> (case p of RegProg _ ops _ \<Rightarrow> list_all wf_reg_op_syntax ops)"

end
