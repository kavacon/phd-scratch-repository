theory CircuitSyntax
  imports CircuitIR SyntaxCommon
begin

section \<open>OpenQASM 2.0 Subset Tokens and Lexer\<close>

text \<open>
  Executable, total lexer, recursive-descent parser, and canonical printer for
  the exact OpenQASM 2.0 subset emitted for \<open>circ_prog\<close> programs.
  Reuses \<open>SyntaxCommon\<close> lexical and numeric helpers (\<open>print_nat\<close>, \<open>print_int\<close>,
  \<open>nat_of_digits\<close>, \<open>is_digit_char\<close>, \<open>is_ws_char\<close>, \<open>nl_ch\<close>, \<open>take_while\<close>).
  Never emits or accepts \<open>cp\<close> gates or custom \<open>gate\<close> definitions.
\<close>

datatype qasm_tok =
  QTIdent string
| QTNat nat
| QTString string
| QTSemi
| QTComma
| QTLBracket
| QTRBracket
| QTLParen
| QTRParen
| QTMinus
| QTSlash
| QTDot
| QTArrow

definition is_qasm_ident_char :: "char \<Rightarrow> bool" where
  "is_qasm_ident_char c \<longleftrightarrow> is_alpha_char c \<or> is_digit_char c \<or> c = CHR ''_''"

lemma is_qasm_ident_char_simps[simp]:
  "is_alpha_char c \<Longrightarrow> is_qasm_ident_char c"
  "is_digit_char c \<Longrightarrow> is_qasm_ident_char c"
  "is_qasm_ident_char (CHR ''_'')"
  by (simp_all add: is_qasm_ident_char_def)

fun skip_line_comment :: "string \<Rightarrow> string" where
  "skip_line_comment [] = []"
| "skip_line_comment (c # cs) =
     (if c = nl_ch then cs else skip_line_comment cs)"

lemma skip_line_comment_len: "length (skip_line_comment cs) \<le> length cs"
  by (induction cs) auto

fun lex_qasm_string :: "string \<Rightarrow> (string \<times> string) option" where
  "lex_qasm_string [] = None"
| "lex_qasm_string (c # cs) =
     (if c = quote_ch then Some ([], cs)
      else if c = nl_ch \<or> c = cr_ch then None
      else (case lex_qasm_string cs of
              None \<Rightarrow> None
            | Some (s, rest) \<Rightarrow> Some (c # s, rest)))"

lemma lex_qasm_string_len:
  "lex_qasm_string cs = Some (s, rest) \<Longrightarrow> length rest < length cs"
proof (induction cs arbitrary: s rest)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  then show ?case
    by (auto split: if_split_asm option.split_asm prod.split_asm)
qed

function lex_qasm :: "string \<Rightarrow> qasm_tok list option" where
  "lex_qasm [] = Some []"
| "lex_qasm (c # cs) =
     (if is_ws_char c then lex_qasm cs
      else if c = CHR ''/'' then
        (case cs of
           c2 # cs' \<Rightarrow>
             if c2 = CHR ''/'' then lex_qasm (skip_line_comment cs')
             else map_option (Cons QTSlash) (lex_qasm cs)
         | [] \<Rightarrow> map_option (Cons QTSlash) (lex_qasm []))
      else if c = CHR ''-'' then
        (case cs of
           c2 # cs' \<Rightarrow>
             if c2 = CHR ''>'' then map_option (Cons QTArrow) (lex_qasm cs')
             else map_option (Cons QTMinus) (lex_qasm cs)
         | [] \<Rightarrow> map_option (Cons QTMinus) (lex_qasm []))
      else if c = CHR '';'' then map_option (Cons QTSemi) (lex_qasm cs)
      else if c = CHR '','' then map_option (Cons QTComma) (lex_qasm cs)
      else if c = CHR ''['' then map_option (Cons QTLBracket) (lex_qasm cs)
      else if c = CHR '']'' then map_option (Cons QTRBracket) (lex_qasm cs)
      else if c = CHR ''('' then map_option (Cons QTLParen) (lex_qasm cs)
      else if c = CHR '')'' then map_option (Cons QTRParen) (lex_qasm cs)
      else if c = CHR ''.'' then map_option (Cons QTDot) (lex_qasm cs)
      else if c = quote_ch then
        (case lex_qasm_string cs of
           None \<Rightarrow> None
         | Some (s, rest) \<Rightarrow> map_option (Cons (QTString s)) (lex_qasm rest))
      else if is_digit_char c then
        (case take_while is_digit_char cs of
           (ds, rest) \<Rightarrow>
             map_option (Cons (QTNat (nat_of_digits (c # ds)))) (lex_qasm rest))
      else if is_ident_start c then
        (case take_while is_qasm_ident_char cs of
           (id_s, rest) \<Rightarrow>
             map_option (Cons (QTIdent (c # id_s))) (lex_qasm rest))
      else None)"
  by pat_completeness auto
termination
proof (relation "Wellfounded.measure length")
  show "wf (Wellfounded.measure length)" by simp
qed (auto dest: lex_qasm_string_len take_while_pair_len
          simp: Suc_le_eq
          intro: le_less_trans[OF skip_line_comment_len]
                 le_less_trans[OF take_while_pair_len]
                 less_trans[OF lex_qasm_string_len]
                 less_SucI)

declare lex_qasm.simps[simp del]

section \<open>Recursive-Descent OpenQASM 2.0 Subset Parser\<close>

fun expect_qasm_toks :: "qasm_tok list \<Rightarrow> qasm_tok list \<Rightarrow> qasm_tok list option" where
  "expect_qasm_toks [] rest = Some rest"
| "expect_qasm_toks (t # ts) (t' # rest) =
     (if t = t' then expect_qasm_toks ts rest else None)"
| "expect_qasm_toks (_ # _) [] = None"

lemma expect_qasm_toks_append[simp]:
  "expect_qasm_toks ts (ts @ rest) = Some rest"
  by (induction ts) simp_all

definition qasm_header_toks :: "qasm_tok list" where
  "qasm_header_toks =
     [QTIdent ''OPENQASM'', QTNat 2, QTDot, QTNat 0, QTSemi,
      QTIdent ''include'', QTString ''qelib1.inc'', QTSemi]"

definition parse_qasm_int :: "qasm_tok list \<Rightarrow> (int \<times> qasm_tok list) option" where
  "parse_qasm_int toks =
     (case toks of
        QTMinus # QTNat n # rest \<Rightarrow> Some (- int n, rest)
      | QTNat n # rest \<Rightarrow> Some (int n, rest)
      | _ \<Rightarrow> None)"

definition parse_qasm_rat :: "qasm_tok list \<Rightarrow> (rat \<times> qasm_tok list) option" where
  "parse_qasm_rat toks =
     (case parse_qasm_int toks of
        None \<Rightarrow> None
      | Some (num, QTSlash # QTNat den # rest) \<Rightarrow>
          if den > 0 then Some (Rat.Fract num (int den), rest) else None
      | Some (_, QTSlash # _) \<Rightarrow> None
      | Some (num, rest) \<Rightarrow> Some (Rat.Fract num 1, rest))"

definition parse_qubit_ref :: "qasm_tok list \<Rightarrow> (nat \<times> qasm_tok list) option" where
  "parse_qubit_ref toks =
     (case toks of
        QTIdent name # QTLBracket # QTNat idx # QTRBracket # rest \<Rightarrow>
          if name = ''q'' then Some (idx, rest) else None
      | _ \<Rightarrow> None)"

definition parse_result_ref :: "qasm_tok list \<Rightarrow> (nat \<times> qasm_tok list) option" where
  "parse_result_ref toks =
     (case toks of
        QTIdent name # QTLBracket # QTNat idx # QTRBracket # rest \<Rightarrow>
          if name = ''result'' then Some (idx, rest) else None
      | _ \<Rightarrow> None)"

definition parse_single_gate :: "(nat \<Rightarrow> circ_gate) \<Rightarrow> qasm_tok list \<Rightarrow> (circ_gate \<times> qasm_tok list) option" where
  "parse_single_gate ctor toks =
     (case parse_qubit_ref toks of
        Some (t, QTSemi # rest) \<Rightarrow> Some (ctor t, rest)
      | _ \<Rightarrow> None)"

definition parse_two_gate ::
  "(nat \<Rightarrow> nat \<Rightarrow> circ_gate) \<Rightarrow> qasm_tok list \<Rightarrow> (circ_gate \<times> qasm_tok list) option" where
  "parse_two_gate ctor toks =
     (case parse_qubit_ref toks of
        Some (c, QTComma # r1) \<Rightarrow>
          (case parse_qubit_ref r1 of
             Some (t, QTSemi # rest) \<Rightarrow> Some (ctor c t, rest)
           | _ \<Rightarrow> None)
      | _ \<Rightarrow> None)"

definition parse_three_gate ::
  "(nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> circ_gate) \<Rightarrow> qasm_tok list \<Rightarrow> (circ_gate \<times> qasm_tok list) option" where
  "parse_three_gate ctor toks =
     (case parse_qubit_ref toks of
        Some (c1, QTComma # r1) \<Rightarrow>
          (case parse_qubit_ref r1 of
             Some (c2, QTComma # r2) \<Rightarrow>
               (case parse_qubit_ref r2 of
                  Some (t, QTSemi # rest) \<Rightarrow> Some (ctor c1 c2 t, rest)
                | _ \<Rightarrow> None)
           | _ \<Rightarrow> None)
      | _ \<Rightarrow> None)"

definition parse_rot_gate ::
  "(rat \<Rightarrow> nat \<Rightarrow> circ_gate) \<Rightarrow> qasm_tok list \<Rightarrow> (circ_gate \<times> qasm_tok list) option" where
  "parse_rot_gate ctor toks =
     (case toks of
        QTLParen # r1 \<Rightarrow>
          (case parse_qasm_rat r1 of
             Some (ang, QTRParen # r2) \<Rightarrow>
               (case parse_qubit_ref r2 of
                  Some (t, QTSemi # rest) \<Rightarrow> Some (ctor ang t, rest)
                | _ \<Rightarrow> None)
           | _ \<Rightarrow> None)
      | _ \<Rightarrow> None)"

definition parse_gate :: "qasm_tok list \<Rightarrow> (circ_gate \<times> qasm_tok list) option" where
  "parse_gate toks =
     (case toks of
        QTIdent name # rest \<Rightarrow>
          if name = ''x'' then parse_single_gate GX rest
          else if name = ''z'' then parse_single_gate GZ rest
          else if name = ''h'' then parse_single_gate GH rest
          else if name = ''s'' then parse_single_gate GS rest
          else if name = ''sdg'' then parse_single_gate GSdg rest
          else if name = ''t'' then parse_single_gate GT rest
          else if name = ''tdg'' then parse_single_gate GTdg rest
          else if name = ''cx'' then parse_two_gate GCX rest
          else if name = ''ch'' then parse_two_gate GCH rest
          else if name = ''ccx'' then parse_three_gate GCCX rest
          else if name = ''ry'' then parse_rot_gate GRy rest
          else if name = ''rz'' then parse_rot_gate GRz rest
          else None
      | _ \<Rightarrow> None)"

lemma parse_qasm_int_len:
  "parse_qasm_int toks = Some (n, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_qasm_int_def
  by (auto split: list.split_asm qasm_tok.split_asm)

lemma parse_qasm_rat_len:
  "parse_qasm_rat toks = Some (r, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_qasm_rat_def
  by (auto dest!: parse_qasm_int_len
           split: option.split_asm list.split_asm qasm_tok.split_asm if_split_asm)

lemma parse_qubit_ref_len:
  "parse_qubit_ref toks = Some (idx, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_qubit_ref_def
  by (auto split: list.split_asm qasm_tok.split_asm if_split_asm)

lemma parse_single_gate_len:
  "parse_single_gate ctor toks = Some (g, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_single_gate_def
  by (auto dest!: parse_qubit_ref_len
           split: option.split_asm list.split_asm qasm_tok.split_asm)

lemma parse_two_gate_len:
  "parse_two_gate ctor toks = Some (g, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_two_gate_def
  by (auto dest!: parse_qubit_ref_len
           split: option.split_asm list.split_asm qasm_tok.split_asm)

lemma parse_three_gate_len:
  "parse_three_gate ctor toks = Some (g, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_three_gate_def
  by (auto dest!: parse_qubit_ref_len
           split: option.split_asm list.split_asm qasm_tok.split_asm)

lemma parse_rot_gate_len:
  "parse_rot_gate ctor toks = Some (g, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_rot_gate_def
  by (auto dest!: parse_qasm_rat_len parse_qubit_ref_len
           split: option.split_asm list.split_asm qasm_tok.split_asm)

lemma parse_gate_len:
  "parse_gate toks = Some (g, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_gate_def
  by (auto dest!: parse_single_gate_len parse_two_gate_len parse_three_gate_len parse_rot_gate_len
           split: list.split_asm qasm_tok.split_asm if_split_asm)

function parse_gates :: "qasm_tok list \<Rightarrow> (circ_gate list \<times> qasm_tok list) option" where
  "parse_gates toks =
     (case toks of
        [] \<Rightarrow> Some ([], [])
      | QTIdent name # rest \<Rightarrow>
          if name = ''measure'' then Some ([], QTIdent name # rest)
          else (case parse_gate (QTIdent name # rest) of
                  None \<Rightarrow> None
                | Some (g, r1) \<Rightarrow>
                    (case parse_gates r1 of
                       None \<Rightarrow> None
                     | Some (gs, r2) \<Rightarrow> Some (g # gs, r2)))
      | _ \<Rightarrow> None)"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure length")
     (auto dest!: parse_gate_len)

declare parse_gates.simps[simp del]

definition parse_measure_stmt :: "nat \<Rightarrow> qasm_tok list \<Rightarrow> (nat \<times> qasm_tok list) option" where
  "parse_measure_stmt expected_idx toks =
     (case toks of
        QTIdent name # r0 \<Rightarrow>
          if name = ''measure'' then
            (case parse_qubit_ref r0 of
               Some (qidx, QTArrow # r1) \<Rightarrow>
                 (case parse_result_ref r1 of
                    Some (cidx, QTSemi # rest) \<Rightarrow>
                      if cidx = expected_idx then Some (qidx, rest) else None
                  | _ \<Rightarrow> None)
             | _ \<Rightarrow> None)
          else None
      | _ \<Rightarrow> None)"

lemma parse_result_ref_len:
  "parse_result_ref toks = Some (idx, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_result_ref_def
  by (auto split: list.split_asm qasm_tok.split_asm if_split_asm)

lemma parse_measure_stmt_len:
  "parse_measure_stmt idx toks = Some (qidx, rest) \<Longrightarrow> length rest < length toks"
  unfolding parse_measure_stmt_def
  by (auto dest!: parse_qubit_ref_len parse_result_ref_len
           split: list.split_asm qasm_tok.split_asm if_split_asm option.split_asm)

function parse_measures :: "nat \<Rightarrow> qasm_tok list \<Rightarrow> (nat list \<times> qasm_tok list) option" where
  "parse_measures idx [] = Some ([], [])"
| "parse_measures idx (t # rest) =
     (case parse_measure_stmt idx (t # rest) of
        None \<Rightarrow> None
      | Some (qidx, r1) \<Rightarrow>
          (case parse_measures (idx + 1) r1 of
             None \<Rightarrow> None
           | Some (ms, r2) \<Rightarrow> Some (qidx # ms, r2)))"
  by pat_completeness auto
termination
  by (relation "Wellfounded.measure (\<lambda>(_, toks). length toks)")
     (auto dest: parse_measure_stmt_len)

declare parse_measures.simps[simp del]

definition parse_circ_toks :: "qasm_tok list \<Rightarrow> circ_prog option" where
  "parse_circ_toks toks =
     (case expect_qasm_toks qasm_header_toks toks of
        None \<Rightarrow> None
      | Some r1 \<Rightarrow>
          (case expect_qasm_toks [QTIdent ''qreg'', QTIdent ''q'', QTLBracket] r1 of
             Some (QTNat nq # QTRBracket # QTSemi # r2) \<Rightarrow>
               (case expect_qasm_toks [QTIdent ''creg'', QTIdent ''result'', QTLBracket] r2 of
                  Some (QTNat nc # QTRBracket # QTSemi # r3) \<Rightarrow>
                    (case parse_gates r3 of
                       None \<Rightarrow> None
                     | Some (gs, r4) \<Rightarrow>
                         (case parse_measures 0 r4 of
                            None \<Rightarrow> None
                          | Some (ms, r5) \<Rightarrow>
                              if r5 = [] \<and> length ms = nc
                              then Some (CircProg nq gs ms)
                              else None))
                | _ \<Rightarrow> None)
           | _ \<Rightarrow> None))"

definition parse_circ :: "string \<Rightarrow> circ_prog option" where
  "parse_circ s = Option.bind (lex_qasm s) parse_circ_toks"

section \<open>Canonical OpenQASM 2.0 Subset Printer\<close>

definition print_rat :: "rat \<Rightarrow> string" where
  "print_rat r =
     (case quotient_of r of
        (num, den) \<Rightarrow> print_int num @ ''/'' @ print_nat (nat den))"

definition print_qubit_ref :: "nat \<Rightarrow> string" where
  "print_qubit_ref idx = ''q['' @ print_nat idx @ '']''"

definition print_result_ref :: "nat \<Rightarrow> string" where
  "print_result_ref idx = ''result['' @ print_nat idx @ '']''"

fun print_gate :: "circ_gate \<Rightarrow> string" where
  "print_gate (GX t) = ''x '' @ print_qubit_ref t @ '';''"
| "print_gate (GZ t) = ''z '' @ print_qubit_ref t @ '';''"
| "print_gate (GH t) = ''h '' @ print_qubit_ref t @ '';''"
| "print_gate (GS t) = ''s '' @ print_qubit_ref t @ '';''"
| "print_gate (GSdg t) = ''sdg '' @ print_qubit_ref t @ '';''"
| "print_gate (GT t) = ''t '' @ print_qubit_ref t @ '';''"
| "print_gate (GTdg t) = ''tdg '' @ print_qubit_ref t @ '';''"
| "print_gate (GCX c t) = ''cx '' @ print_qubit_ref c @ '', '' @ print_qubit_ref t @ '';''"
| "print_gate (GCH c t) = ''ch '' @ print_qubit_ref c @ '', '' @ print_qubit_ref t @ '';''"
| "print_gate (GCCX c1 c2 t) =
     ''ccx '' @ print_qubit_ref c1 @ '', '' @ print_qubit_ref c2 @ '', '' @ print_qubit_ref t @ '';''"
| "print_gate (GRy r t) = ''ry('' @ print_rat r @ '') '' @ print_qubit_ref t @ '';''"
| "print_gate (GRz r t) = ''rz('' @ print_rat r @ '') '' @ print_qubit_ref t @ '';''"

fun print_gates :: "circ_gate list \<Rightarrow> string" where
  "print_gates [] = ''''"
| "print_gates (g # gs) = print_gate g @ [nl_ch] @ print_gates gs"

definition print_measure_stmt :: "nat \<Rightarrow> nat \<Rightarrow> string" where
  "print_measure_stmt qidx cidx =
     ''measure '' @ print_qubit_ref qidx @ '' -> '' @ print_result_ref cidx @ '';''"

fun print_measures :: "nat \<Rightarrow> nat list \<Rightarrow> string" where
  "print_measures _ [] = ''''"
| "print_measures idx (m # ms) =
     print_measure_stmt m idx @ [nl_ch] @ print_measures (idx + 1) ms"

definition print_circ :: "circ_prog \<Rightarrow> string" where
  "print_circ cp =
     ''OPENQASM 2.0;'' @ [nl_ch] @
     ''include '' @ [quote_ch] @ ''qelib1.inc'' @ [quote_ch] @ '';'' @ [nl_ch] @
     ''qreg q['' @ print_nat (cp_qubits cp) @ ''];'' @ [nl_ch] @
     ''creg result['' @ print_nat (length (cp_measured cp)) @ ''];'' @ [nl_ch] @
     print_gates (cp_gates cp) @
     print_measures 0 (cp_measured cp)"

end
