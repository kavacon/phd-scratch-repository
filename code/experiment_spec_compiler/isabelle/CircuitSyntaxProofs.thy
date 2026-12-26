theory CircuitSyntaxProofs
  imports CircuitSyntax
begin

section \<open>Syntactic Well-Formedness\<close>

text \<open>
  \<open>wf_circ_syntax\<close> records wire-range well-formedness for a \<open>circ_prog\<close>;
  the OpenQASM 2.0 codec round-trip theorem \<open>parse_print_circ_roundtrip\<close> holds
  unconditionally for all \<open>circ_prog\<close> values.
\<close>

fun circ_syntax_gate_wires :: "circ_gate \<Rightarrow> nat list" where
  "circ_syntax_gate_wires (GX t) = [t]"
| "circ_syntax_gate_wires (GZ t) = [t]"
| "circ_syntax_gate_wires (GH t) = [t]"
| "circ_syntax_gate_wires (GS t) = [t]"
| "circ_syntax_gate_wires (GSdg t) = [t]"
| "circ_syntax_gate_wires (GT t) = [t]"
| "circ_syntax_gate_wires (GTdg t) = [t]"
| "circ_syntax_gate_wires (GCX c t) = [c, t]"
| "circ_syntax_gate_wires (GCH c t) = [c, t]"
| "circ_syntax_gate_wires (GCCX c1 c2 t) = [c1, c2, t]"
| "circ_syntax_gate_wires (GRy _ t) = [t]"
| "circ_syntax_gate_wires (GRz _ t) = [t]"

definition wf_circ_syntax :: "circ_prog \<Rightarrow> bool" where
  "wf_circ_syntax cp \<longleftrightarrow>
     (\<forall>g \<in> set (cp_gates cp). \<forall>w \<in> set (circ_syntax_gate_wires g). w < cp_qubits cp) \<and>
     (\<forall>m \<in> set (cp_measured cp). m < cp_qubits cp)"

section \<open>Token Representation and Character Disjointness\<close>

definition toks_of_int :: "int \<Rightarrow> qasm_tok list" where
  "toks_of_int i =
     (if i < 0 then [QTMinus, QTNat (nat (- i))] else [QTNat (nat i)])"

definition toks_of_rat :: "rat \<Rightarrow> qasm_tok list" where
  "toks_of_rat r =
     (case quotient_of r of
        (num, den) \<Rightarrow> toks_of_int num @ [QTSlash, QTNat (nat den)])"

definition toks_of_qubit_ref :: "nat \<Rightarrow> qasm_tok list" where
  "toks_of_qubit_ref idx = [QTIdent ''q'', QTLBracket, QTNat idx, QTRBracket]"

definition toks_of_result_ref :: "nat \<Rightarrow> qasm_tok list" where
  "toks_of_result_ref idx = [QTIdent ''result'', QTLBracket, QTNat idx, QTRBracket]"

fun toks_of_gate :: "circ_gate \<Rightarrow> qasm_tok list" where
  "toks_of_gate (GX t) = QTIdent ''x'' # toks_of_qubit_ref t @ [QTSemi]"
| "toks_of_gate (GZ t) = QTIdent ''z'' # toks_of_qubit_ref t @ [QTSemi]"
| "toks_of_gate (GH t) = QTIdent ''h'' # toks_of_qubit_ref t @ [QTSemi]"
| "toks_of_gate (GS t) = QTIdent ''s'' # toks_of_qubit_ref t @ [QTSemi]"
| "toks_of_gate (GSdg t) = QTIdent ''sdg'' # toks_of_qubit_ref t @ [QTSemi]"
| "toks_of_gate (GT t) = QTIdent ''t'' # toks_of_qubit_ref t @ [QTSemi]"
| "toks_of_gate (GTdg t) = QTIdent ''tdg'' # toks_of_qubit_ref t @ [QTSemi]"
| "toks_of_gate (GCX c t) =
     QTIdent ''cx'' # toks_of_qubit_ref c @ [QTComma] @ toks_of_qubit_ref t @ [QTSemi]"
| "toks_of_gate (GCH c t) =
     QTIdent ''ch'' # toks_of_qubit_ref c @ [QTComma] @ toks_of_qubit_ref t @ [QTSemi]"
| "toks_of_gate (GCCX c1 c2 t) =
     QTIdent ''ccx'' # toks_of_qubit_ref c1 @ [QTComma] @ toks_of_qubit_ref c2 @
     [QTComma] @ toks_of_qubit_ref t @ [QTSemi]"
| "toks_of_gate (GRy r t) =
     QTIdent ''ry'' # QTLParen # toks_of_rat r @ [QTRParen] @ toks_of_qubit_ref t @ [QTSemi]"
| "toks_of_gate (GRz r t) =
     QTIdent ''rz'' # QTLParen # toks_of_rat r @ [QTRParen] @ toks_of_qubit_ref t @ [QTSemi]"

fun toks_of_measures :: "nat \<Rightarrow> nat list \<Rightarrow> qasm_tok list" where
  "toks_of_measures _ [] = []"
| "toks_of_measures idx (m # ms) =
     QTIdent ''measure'' # toks_of_qubit_ref m @ [QTArrow] @
     toks_of_result_ref idx @ [QTSemi] @ toks_of_measures (idx + 1) ms"

definition toks_of_circ :: "circ_prog \<Rightarrow> qasm_tok list" where
  "toks_of_circ cp =
     qasm_header_toks @
     [QTIdent ''qreg'', QTIdent ''q'', QTLBracket, QTNat (cp_qubits cp), QTRBracket, QTSemi,
      QTIdent ''creg'', QTIdent ''result'', QTLBracket, QTNat (length (cp_measured cp)), QTRBracket, QTSemi] @
     concat (map toks_of_gate (cp_gates cp)) @
     toks_of_measures 0 (cp_measured cp)"

lemma qasm_char_disjoint_simps[simp]:
  "\<not> is_ws_char (CHR ''/'')"
  "\<not> is_ws_char (CHR ''-'')"
  "\<not> is_ws_char (CHR '';'')"
  "\<not> is_ws_char (CHR '','')"
  "\<not> is_ws_char (CHR ''['')"
  "\<not> is_ws_char (CHR '']'')"
  "\<not> is_ws_char (CHR ''('')"
  "\<not> is_ws_char (CHR '')'')"
  "\<not> is_ws_char (CHR ''.'')"
  "\<not> is_ws_char quote_ch"
  "\<not> is_digit_char (CHR '' '')"
  "\<not> is_digit_char (CHR ''/'')"
  "\<not> is_digit_char (CHR '']'')"
  "\<not> is_digit_char (CHR '')'')"
  "\<not> is_digit_char (CHR ''.'')"
  "\<not> is_digit_char (CHR ''>'')"
  "\<not> is_digit_char (CHR ''-'')"
  "\<not> is_digit_char (CHR '';'')"
  "\<not> is_digit_char (CHR '','')"
  "\<not> is_digit_char (CHR ''['')"
  "\<not> is_digit_char (CHR ''('')"
  "\<not> is_digit_char quote_ch"
  "\<not> is_digit_char nl_ch"
  "quote_ch \<noteq> CHR ''/''"
  "quote_ch \<noteq> CHR ''-''"
  "quote_ch \<noteq> CHR '';''"
  "quote_ch \<noteq> CHR '',''"
  "quote_ch \<noteq> CHR ''[''"
  "quote_ch \<noteq> CHR '']''"
  "quote_ch \<noteq> CHR ''(''"
  "quote_ch \<noteq> CHR '')''"
  "quote_ch \<noteq> CHR ''.''"
  "\<not> is_qasm_ident_char (CHR '' '')"
  "\<not> is_qasm_ident_char (CHR ''['')"
  "\<not> is_qasm_ident_char (CHR ''('')"
  "\<not> is_qasm_ident_char (CHR '';'')"
  "\<not> is_qasm_ident_char (CHR '','')"
  "\<not> is_qasm_ident_char (CHR '')'')"
  "\<not> is_qasm_ident_char (CHR '']'')"
  "\<not> is_qasm_ident_char (CHR ''/'')"
  "\<not> is_qasm_ident_char (CHR ''-'')"
  "\<not> is_qasm_ident_char (CHR ''.'')"
  "\<not> is_qasm_ident_char quote_ch"
  "\<not> is_qasm_ident_char nl_ch"
  "\<not> is_ident_start (CHR ''/'')"
  "\<not> is_ident_start (CHR ''-'')"
  "\<not> is_ident_start (CHR '';'')"
  "\<not> is_ident_start (CHR '','')"
  "\<not> is_ident_start (CHR ''['')"
  "\<not> is_ident_start (CHR '']'')"
  "\<not> is_ident_start (CHR ''('')"
  "\<not> is_ident_start (CHR '')'')"
  "\<not> is_ident_start (CHR ''.'')"
  "\<not> is_ident_start quote_ch"
  "CHR ''/'' \<noteq> CHR ''-''"
  "CHR ''/'' \<noteq> quote_ch"
  "CHR ''-'' \<noteq> quote_ch"
  "CHR ''q'' \<noteq> CHR ''/''"
  "CHR ''q'' \<noteq> CHR ''-''"
  "CHR ''q'' \<noteq> quote_ch"
  "CHR ''e'' \<noteq> quote_ch"
  "CHR ''l'' \<noteq> quote_ch"
  "CHR ''i'' \<noteq> quote_ch"
  "CHR ''b'' \<noteq> quote_ch"
  "CHR ''1'' \<noteq> quote_ch"
  "CHR ''.'' \<noteq> quote_ch"
  "CHR ''n'' \<noteq> quote_ch"
  "CHR ''c'' \<noteq> quote_ch"
  "CHR ''q'' \<noteq> nl_ch" "CHR ''q'' \<noteq> cr_ch"
  "CHR ''e'' \<noteq> nl_ch" "CHR ''e'' \<noteq> cr_ch"
  "CHR ''l'' \<noteq> nl_ch" "CHR ''l'' \<noteq> cr_ch"
  "CHR ''i'' \<noteq> nl_ch" "CHR ''i'' \<noteq> cr_ch"
  "CHR ''b'' \<noteq> nl_ch" "CHR ''b'' \<noteq> cr_ch"
  "CHR ''1'' \<noteq> nl_ch" "CHR ''1'' \<noteq> cr_ch"
  "CHR ''.'' \<noteq> nl_ch" "CHR ''.'' \<noteq> cr_ch"
  "CHR ''n'' \<noteq> nl_ch" "CHR ''n'' \<noteq> cr_ch"
  "CHR ''c'' \<noteq> nl_ch" "CHR ''c'' \<noteq> cr_ch"
  unfolding is_ws_char_def is_digit_char_def is_qasm_ident_char_def is_alpha_char_def
    is_ident_start_def tab_ch_def nl_ch_def cr_ch_def quote_ch_def
  by (simp_all add: of_char_of of_char_eq_iff[where 'a=nat, symmetric])

section \<open>Lexer Stepping and Inversion Lemmas\<close>

lemma is_digit_char_not_qasm_punct:
  assumes "is_digit_char c"
  shows "c \<noteq> CHR '';''" and "c \<noteq> CHR '',''" and "c \<noteq> CHR ''[''"
    and "c \<noteq> CHR '']''" and "c \<noteq> CHR ''(''" and "c \<noteq> CHR '')''"
    and "c \<noteq> quote_ch"
  using assms unfolding is_digit_char_def quote_ch_def
  by (auto simp: of_char_of of_char_eq_iff[where 'a=nat, symmetric])

lemma is_ident_start_not_qasm_punct:
  assumes "is_ident_start c"
  shows "c \<noteq> CHR '';''" and "c \<noteq> CHR '',''" and "c \<noteq> CHR ''[''"
    and "c \<noteq> CHR '']''" and "c \<noteq> CHR ''(''" and "c \<noteq> CHR '')''"
    and "c \<noteq> quote_ch"
  using assms unfolding is_ident_start_def is_alpha_char_def quote_ch_def
  by (auto simp: of_char_of of_char_eq_iff[where 'a=nat, symmetric])

lemma lex_qasm_nil[simp]:
  "lex_qasm [] = Some []"
  by (subst lex_qasm.simps) simp

lemma lex_qasm_ws:
  assumes "is_ws_char c"
  shows "lex_qasm (c # cs) = lex_qasm cs"
  by (subst lex_qasm.simps) (simp add: assms)

lemma lex_qasm_nl[simp]:
  "lex_qasm (nl_ch # cs) = lex_qasm cs"
  by (simp add: lex_qasm_ws)

lemma lex_qasm_sp[simp]:
  "lex_qasm (CHR '' '' # cs) = lex_qasm cs"
  by (simp add: lex_qasm_ws)

lemma lex_qasm_semi[simp]:
  "lex_qasm (CHR '';'' # cs) = map_option (Cons QTSemi) (lex_qasm cs)"
  by (subst lex_qasm.simps) simp

lemma lex_qasm_comma[simp]:
  "lex_qasm (CHR '','' # cs) = map_option (Cons QTComma) (lex_qasm cs)"
  by (subst lex_qasm.simps) simp

lemma lex_qasm_lbracket[simp]:
  "lex_qasm (CHR ''['' # cs) = map_option (Cons QTLBracket) (lex_qasm cs)"
  by (subst lex_qasm.simps) simp

lemma lex_qasm_rbracket[simp]:
  "lex_qasm (CHR '']'' # cs) = map_option (Cons QTRBracket) (lex_qasm cs)"
  by (subst lex_qasm.simps) simp

lemma lex_qasm_lparen[simp]:
  "lex_qasm (CHR ''('' # cs) = map_option (Cons QTLParen) (lex_qasm cs)"
  by (subst lex_qasm.simps) simp

lemma lex_qasm_rparen[simp]:
  "lex_qasm (CHR '')'' # cs) = map_option (Cons QTRParen) (lex_qasm cs)"
  by (subst lex_qasm.simps) simp

lemma lex_qasm_dot[simp]:
  "lex_qasm (CHR ''.'' # cs) = map_option (Cons QTDot) (lex_qasm cs)"
  by (subst lex_qasm.simps) simp

lemma lex_qasm_slash:
  assumes "cs = [] \<or> hd cs \<noteq> CHR ''/''"
  shows "lex_qasm (CHR ''/'' # cs) = map_option (Cons QTSlash) (lex_qasm cs)"
  using assms by (subst lex_qasm.simps) (cases cs; simp)

lemma lex_qasm_minus:
  assumes "cs = [] \<or> hd cs \<noteq> CHR ''>''"
  shows "lex_qasm (CHR ''-'' # cs) = map_option (Cons QTMinus) (lex_qasm cs)"
  using assms by (subst lex_qasm.simps) (cases cs; simp)

lemma lex_qasm_arrow[simp]:
  "lex_qasm (CHR ''-'' # CHR ''>'' # cs) = map_option (Cons QTArrow) (lex_qasm cs)"
  by (subst lex_qasm.simps) simp

lemma lex_qasm_quote[simp]:
  "lex_qasm (quote_ch # ''qelib1.inc'' @ quote_ch # cs) =
     map_option (Cons (QTString ''qelib1.inc'')) (lex_qasm cs)"
proof -
  have str_eq: "lex_qasm_string (''qelib1.inc'' @ quote_ch # cs) = Some (''qelib1.inc'', cs)"
    by simp
  show ?thesis
    by (subst lex_qasm.simps) (simp add: str_eq)
qed

lemma lex_qasm_nat:
  assumes "cs = [] \<or> \<not> is_digit_char (hd cs)"
  shows "lex_qasm (print_nat n @ cs) =
           map_option (Cons (QTNat n)) (lex_qasm cs)"
proof -
  obtain d ds where pn_eq: "print_nat n = d # ds"
    using print_nat_nonempty[of n] by (cases "print_nat n") auto
  from print_nat_digits[of n] pn_eq
  have d_dig: "is_digit_char d" and ds_dig: "\<forall>c \<in> set ds. is_digit_char c"
    by (simp_all add: list_all_iff)
  from take_while_append[OF ds_dig assms]
  have tw: "take_while is_digit_char (ds @ cs) = (ds, cs)" .
  have val: "nat_of_digits (d # ds) = n"
    using pn_eq nat_of_digits_print_nat[of n] by simp
  show ?thesis
    unfolding pn_eq append_Cons
    by (subst lex_qasm.simps)
       (simp add: d_dig tw val is_digit_char_disjoint[OF d_dig]
                  is_digit_char_not_qasm_punct[OF d_dig])
qed

lemma print_nat_hd_props:
  shows "print_nat n \<noteq> []"
    and "hd (print_nat n) \<noteq> CHR ''/''"
    and "hd (print_nat n) \<noteq> CHR ''>''"
proof -
  obtain d ds where pn_eq: "print_nat n = d # ds"
    using print_nat_nonempty[of n] by (cases "print_nat n") auto
  from print_nat_digits[of n] pn_eq have d_dig: "is_digit_char d" by simp
  show "print_nat n \<noteq> []" using pn_eq by simp
  show "hd (print_nat n) \<noteq> CHR ''/''"
    using pn_eq is_digit_char_disjoint(7)[OF d_dig] by simp
  show "hd (print_nat n) \<noteq> CHR ''>''"
    using pn_eq d_dig
    unfolding is_digit_char_def
    by (auto simp: of_char_of of_char_eq_iff[where 'a=nat, symmetric])
qed

lemma lex_qasm_int:
  assumes "cs = [] \<or> \<not> is_digit_char (hd cs)"
  shows "lex_qasm (print_int i @ cs) =
           map_option (\<lambda>ts. toks_of_int i @ ts) (lex_qasm cs)"
proof (cases "i < 0")
  case True
  have hd_ng: "print_nat (nat (- i)) @ cs = [] \<or> hd (print_nat (nat (- i)) @ cs) \<noteq> CHR ''>''"
    using print_nat_hd_props(1,3)[of "nat (- i)"]
    by (cases "print_nat (nat (- i))") simp_all
  show ?thesis
    unfolding print_int_def toks_of_int_def
    using True lex_qasm_minus[OF hd_ng] lex_qasm_nat[OF assms, of "nat (- i)"]
    by (simp add: option.map_comp o_def)
next
  case False
  show ?thesis
    unfolding print_int_def toks_of_int_def
    using False lex_qasm_nat[OF assms, of "nat i"]
    by simp
qed

lemma lex_qasm_print_rat:
  assumes "cs = [] \<or> \<not> is_digit_char (hd cs)"
  shows "lex_qasm (print_rat r @ cs) =
           map_option (\<lambda>ts. toks_of_rat r @ ts) (lex_qasm cs)"
proof -
  obtain num den where q: "quotient_of r = (num, den)"
    by (cases "quotient_of r") auto
  have hd_nd: "print_nat (nat den) @ cs = [] \<or> hd (print_nat (nat den) @ cs) \<noteq> CHR ''/''"
    using print_nat_hd_props(1,2)[of "nat den"]
    by (cases "print_nat (nat den)") simp_all
  have slash_not_dig: "CHR ''/'' # print_nat (nat den) @ cs = [] \<or>
                       \<not> is_digit_char (hd (CHR ''/'' # print_nat (nat den) @ cs))"
    by simp
  show ?thesis
    unfolding print_rat_def toks_of_rat_def q prod.case
    using lex_qasm_int[OF slash_not_dig, of num]
      lex_qasm_slash[OF hd_nd]
      lex_qasm_nat[OF assms, of "nat den"]
    by (simp add: option.map_comp o_def)
qed

definition is_valid_qasm_ident :: "string \<Rightarrow> bool" where
  "is_valid_qasm_ident s \<longleftrightarrow>
     s \<noteq> [] \<and> is_ident_start (hd s) \<and> (\<forall>c \<in> set (tl s). is_qasm_ident_char c)"

lemma lex_qasm_ident:
  assumes "is_valid_qasm_ident s" "cs = [] \<or> \<not> is_qasm_ident_char (hd cs)"
  shows "lex_qasm (s @ cs) = map_option (Cons (QTIdent s)) (lex_qasm cs)"
proof -
  obtain c id_s where s_eq: "s = c # id_s"
    using assms(1) unfolding is_valid_qasm_ident_def by (cases s) auto
  from assms(1) s_eq have c_start: "is_ident_start c" and rest_ch: "\<forall>ch \<in> set id_s. is_qasm_ident_char ch"
    unfolding is_valid_qasm_ident_def by simp_all
  have tw: "take_while is_qasm_ident_char (id_s @ cs) = (id_s, cs)"
    using take_while_append[OF rest_ch assms(2)] .
  show ?thesis
    unfolding s_eq append_Cons
    by (subst lex_qasm.simps)
       (simp add: c_start tw is_ident_start_disjoint[OF c_start]
                  is_ident_start_not_qasm_punct[OF c_start])
qed

lemma qasm_keywords_valid[simp]:
  "is_valid_qasm_ident ''OPENQASM''"
  "is_valid_qasm_ident ''include''"
  "is_valid_qasm_ident ''qreg''"
  "is_valid_qasm_ident ''creg''"
  "is_valid_qasm_ident ''q''"
  "is_valid_qasm_ident ''result''"
  "is_valid_qasm_ident ''x''"
  "is_valid_qasm_ident ''z''"
  "is_valid_qasm_ident ''h''"
  "is_valid_qasm_ident ''s''"
  "is_valid_qasm_ident ''sdg''"
  "is_valid_qasm_ident ''t''"
  "is_valid_qasm_ident ''tdg''"
  "is_valid_qasm_ident ''cx''"
  "is_valid_qasm_ident ''ch''"
  "is_valid_qasm_ident ''ccx''"
  "is_valid_qasm_ident ''ry''"
  "is_valid_qasm_ident ''rz''"
  "is_valid_qasm_ident ''measure''"
  by (simp_all add: is_valid_qasm_ident_def is_ident_start_def is_alpha_char_def)

lemma lex_qasm_qubit_ref:
  "lex_qasm (print_qubit_ref idx @ cs) =
     map_option (\<lambda>ts. toks_of_qubit_ref idx @ ts) (lex_qasm cs)"
  unfolding print_qubit_ref_def toks_of_qubit_ref_def
  using lex_qasm_ident[of "''q''"] lex_qasm_nat[of "CHR '']'' # cs" idx]
  by (simp add: option.map_comp o_def)

lemma lex_qasm_result_ref:
  "lex_qasm (print_result_ref idx @ cs) =
     map_option (\<lambda>ts. toks_of_result_ref idx @ ts) (lex_qasm cs)"
  unfolding print_result_ref_def toks_of_result_ref_def
  using lex_qasm_ident[of "''result''"] lex_qasm_nat[of "CHR '']'' # cs" idx]
  by (simp add: option.map_comp o_def)

lemma lex_qasm_print_gate:
  "lex_qasm (print_gate g @ cs) =
     map_option (\<lambda>ts. toks_of_gate g @ ts) (lex_qasm cs)"
  by (cases g)
     (simp_all add: option.map_comp o_def
                    lex_qasm_ident[where s="''x''", simplified]
                    lex_qasm_ident[where s="''z''", simplified]
                    lex_qasm_ident[where s="''h''", simplified]
                    lex_qasm_ident[where s="''s''", simplified]
                    lex_qasm_ident[where s="''sdg''", simplified]
                    lex_qasm_ident[where s="''t''", simplified]
                    lex_qasm_ident[where s="''tdg''", simplified]
                    lex_qasm_ident[where s="''cx''", simplified]
                    lex_qasm_ident[where s="''ch''", simplified]
                    lex_qasm_ident[where s="''ccx''", simplified]
                    lex_qasm_ident[where s="''ry''", simplified]
                    lex_qasm_ident[where s="''rz''", simplified]
                    lex_qasm_qubit_ref lex_qasm_print_rat)

lemma lex_qasm_print_gates:
  "lex_qasm (print_gates gs @ cs) =
     map_option (\<lambda>ts. concat (map toks_of_gate gs) @ ts) (lex_qasm cs)"
proof (induction gs)
  case Nil
  then show ?case by (simp add: option.map_ident)
next
  case (Cons g gs')
  show ?case
    using lex_qasm_print_gate[of g "[nl_ch] @ print_gates gs' @ cs"] Cons.IH
    by (simp add: option.map_comp o_def)
qed

lemma lex_qasm_print_measure_stmt:
  "lex_qasm (print_measure_stmt qidx cidx @ cs) =
     map_option (\<lambda>ts.
       QTIdent ''measure'' # toks_of_qubit_ref qidx @ [QTArrow] @
       toks_of_result_ref cidx @ [QTSemi] @ ts) (lex_qasm cs)"
  unfolding print_measure_stmt_def
  using lex_qasm_ident[of "''measure''"] lex_qasm_qubit_ref lex_qasm_result_ref
  by (simp add: option.map_comp o_def)

lemma lex_qasm_print_measures:
  "lex_qasm (print_measures idx ms @ cs) =
     map_option (\<lambda>ts. toks_of_measures idx ms @ ts) (lex_qasm cs)"
proof (induction ms arbitrary: idx)
  case Nil
  then show ?case by (simp add: option.map_ident)
next
  case (Cons m ms')
  show ?case
    using lex_qasm_print_measure_stmt[of m idx "[nl_ch] @ print_measures (idx + 1) ms' @ cs"]
      Cons.IH[of "idx + 1"]
    by (simp add: option.map_comp o_def)
qed

lemma lex_qasm_print_circ:
  "lex_qasm (print_circ cp) = Some (toks_of_circ cp)"
proof -
  have pn0: "print_nat 0 = ''0''" by (simp add: print_nat_def)
  have pn2: "print_nat 2 = ''2''"
  proof -
    have "print_nat_pos 2 = [digit_char 2]"
      by (subst print_nat_pos.simps) (subst print_nat_pos.simps, simp)
    moreover have "digit_char 2 = CHR ''2''"
    proof (rule of_char_eqI)
      show "(of_char (digit_char 2) :: nat) = of_char (CHR ''2'')"
        by (simp add: digit_char_def of_char_of)
    qed
    ultimately show ?thesis by (simp add: print_nat_def)
  qed
  have lex_0: "\<And>cs. cs = [] \<or> \<not> is_digit_char (hd cs) \<Longrightarrow>
               lex_qasm (CHR ''0'' # cs) = map_option (Cons (QTNat 0)) (lex_qasm cs)"
    using lex_qasm_nat[where n=0] pn0 by simp
  have lex_2: "\<And>cs. cs = [] \<or> \<not> is_digit_char (hd cs) \<Longrightarrow>
               lex_qasm (CHR ''2'' # cs) = map_option (Cons (QTNat 2)) (lex_qasm cs)"
    using lex_qasm_nat[where n=2] pn2 by simp
  show ?thesis
    unfolding print_circ_def toks_of_circ_def qasm_header_toks_def
    by (simp add: option.map_comp o_def
                  lex_qasm_ident[where s="''OPENQASM''", simplified]
                  lex_qasm_ident[where s="''include''", simplified]
                  lex_qasm_ident[where s="''qreg''", simplified]
                  lex_qasm_ident[where s="''q''", simplified]
                  lex_qasm_ident[where s="''creg''", simplified]
                  lex_qasm_ident[where s="''result''", simplified]
                  lex_2 lex_0
                  lex_qasm_quote[simplified]
                  lex_qasm_nat
                  lex_qasm_print_gates
                  lex_qasm_print_measures
                  lex_qasm_print_measures[where cs="[]", simplified])
qed

section \<open>Parser Inversion and Round-Trip Theorems\<close>

lemma parse_qasm_int_toks[simp]:
  "parse_qasm_int (toks_of_int i @ rest) = Some (i, rest)"
  by (simp add: parse_qasm_int_def toks_of_int_def)

lemma parse_qasm_rat_toks[simp]:
  "parse_qasm_rat (toks_of_rat r @ rest) = Some (r, rest)"
proof -
  obtain num den where q: "quotient_of r = (num, den)"
    by (cases "quotient_of r") auto
  from quotient_of_denom_pos[OF q] have den_pos: "den > 0" .
  have nat_den_pos: "nat den > 0" and int_nat_den: "int (nat den) = den"
    using den_pos by simp_all
  have frac_eq: "Rat.Fract num den = r"
  proof (cases r)
    case (Fract a b)
    with q quotient_of_eq[of a b num den] show ?thesis by simp
  qed
  show ?thesis
    unfolding parse_qasm_rat_def toks_of_rat_def q prod.case
    using nat_den_pos int_nat_den frac_eq
    by simp
qed

lemma parse_rat_print_rat:
  "Option.bind (lex_qasm (print_rat r)) parse_qasm_rat = Some (r, [])"
  using lex_qasm_print_rat[of "[]" r] parse_qasm_rat_toks[of r "[]"]
  by simp

lemma parse_qubit_ref_toks[simp]:
  "parse_qubit_ref (toks_of_qubit_ref idx @ rest) = Some (idx, rest)"
  by (simp add: parse_qubit_ref_def toks_of_qubit_ref_def)

lemma parse_result_ref_toks[simp]:
  "parse_result_ref (toks_of_result_ref idx @ rest) = Some (idx, rest)"
  by (simp add: parse_result_ref_def toks_of_result_ref_def)

lemma parse_gate_toks[simp]:
  "parse_gate (toks_of_gate g @ rest) = Some (g, rest)"
  by (cases g)
     (simp_all add: parse_gate_def parse_single_gate_def parse_two_gate_def
                    parse_three_gate_def parse_rot_gate_def)

lemma parse_gate_print_gate:
  "Option.bind (lex_qasm (print_gate g)) parse_gate = Some (g, [])"
  using lex_qasm_print_gate[of g "[]"] parse_gate_toks[of g "[]"]
  by simp

lemma toks_of_gate_head_not_measure:
  "\<exists>name r. toks_of_gate g = QTIdent name # r \<and> name \<noteq> ''measure''"
  by (cases g) auto

lemma parse_gates_toks:
  assumes "rest = [] \<or> (\<exists>r. rest = QTIdent ''measure'' # r)"
  shows "parse_gates (concat (map toks_of_gate gs) @ rest) = Some (gs, rest)"
proof (induction gs)
  case Nil
  show ?case
    using assms by (subst parse_gates.simps) auto
next
  case (Cons g gs')
  obtain name r where hd_eq: "toks_of_gate g = QTIdent name # r" "name \<noteq> ''measure''"
    using toks_of_gate_head_not_measure by blast
  have step: "parse_gate (QTIdent name # r @ concat (map toks_of_gate gs') @ rest) =
              Some (g, concat (map toks_of_gate gs') @ rest)"
    using parse_gate_toks[of g "concat (map toks_of_gate gs') @ rest"] hd_eq(1) by simp
  show ?case
    by (subst parse_gates.simps) (simp add: hd_eq step Cons.IH)
qed

lemma parse_measures_toks:
  "parse_measures idx (toks_of_measures idx ms) = Some (ms, [])"
proof (induction ms arbitrary: idx)
  case Nil
  show ?case by (simp add: parse_measures.simps)
next
  case (Cons m ms')
  have step:
    "parse_measure_stmt idx
       (QTIdent ''measure'' # toks_of_qubit_ref m @ QTArrow #
        toks_of_result_ref idx @ QTSemi # toks_of_measures (Suc idx) ms') =
     Some (m, toks_of_measures (Suc idx) ms')"
    by (simp add: parse_measure_stmt_def)
  show ?case
    unfolding toks_of_measures.simps
    by (subst parse_measures.simps) (simp add: step Cons.IH[of "Suc idx"])
qed

lemma toks_of_measures_head:
  "toks_of_measures idx ms = [] \<or> (\<exists>r. toks_of_measures idx ms = QTIdent ''measure'' # r)"
  by (cases ms) auto

lemma parse_circ_toks_roundtrip:
  "parse_circ_toks (toks_of_circ cp) = Some cp"
proof -
  obtain nq gs ms where cp_eq: "cp = CircProg nq gs ms" by (cases cp) auto
  show ?thesis
    unfolding cp_eq parse_circ_toks_def toks_of_circ_def
    using parse_gates_toks[OF toks_of_measures_head, of gs 0 ms]
      parse_measures_toks[of 0 ms]
    by simp
qed

theorem parse_print_circ_roundtrip:
  "parse_circ (print_circ cp) = Some cp"
  using lex_qasm_print_circ[of cp] parse_circ_toks_roundtrip[of cp]
  by (simp add: parse_circ_def)

section \<open>No \<open>cp\<close> Gate Guarantee\<close>

lemma print_circ_no_cp_token:
  "QTIdent ''cp'' \<notin> set (toks_of_circ cp)"
proof -
  have no_gate: "\<forall>g. QTIdent ''cp'' \<notin> set (toks_of_gate g)"
  proof
    fix g
    have no_rat: "\<forall>r. QTIdent ''cp'' \<notin> set (toks_of_rat r)"
      by (auto simp: toks_of_rat_def toks_of_int_def split: prod.splits)
    show "QTIdent ''cp'' \<notin> set (toks_of_gate g)"
      by (cases g) (simp_all add: toks_of_qubit_ref_def no_rat)
  qed
  have no_meas: "\<And>idx ms. QTIdent ''cp'' \<notin> set (toks_of_measures idx ms)"
  proof -
    fix idx ms
    show "QTIdent ''cp'' \<notin> set (toks_of_measures idx ms)"
      by (induction ms arbitrary: idx)
         (simp_all add: toks_of_qubit_ref_def toks_of_result_ref_def)
  qed
  show ?thesis
    unfolding toks_of_circ_def qasm_header_toks_def
    using no_gate no_meas by auto
qed

fun has_cp :: "string \<Rightarrow> bool" where
  "has_cp [] = False"
| "has_cp [c] = False"
| "has_cp (c1 # c2 # rest) =
     ((c1 = CHR ''c'' \<and> c2 = CHR ''p'') \<or> has_cp (c2 # rest))"

lemma has_cp_iff:
  "has_cp s \<longleftrightarrow> (\<exists>p q. s = p @ ''cp'' @ q)"
proof (induction s rule: has_cp.induct)
  case 1
  then show ?case by simp
next
  case (2 c)
  show ?case
  proof
    assume "has_cp [c]" then show "\<exists>p q. [c] = p @ ''cp'' @ q" by simp
  next
    assume "\<exists>p q. [c] = p @ ''cp'' @ q"
    then obtain p q where eq: "[c] = p @ ''cp'' @ q" by blast
    have "length [c] = length (p @ ''cp'' @ q)" using eq by simp
    then show "has_cp [c]" by simp
  qed
next
  case (3 c1 c2 rest)
  show ?case
  proof (rule iffI)
    assume "has_cp (c1 # c2 # rest)"
    then have "c1 = CHR ''c'' \<and> c2 = CHR ''p'' \<or> has_cp (c2 # rest)" by simp
    then show "\<exists>p q. c1 # c2 # rest = p @ ''cp'' @ q"
    proof
      assume "c1 = CHR ''c'' \<and> c2 = CHR ''p''"
      then show ?thesis by (intro exI[where x="[]"] exI[where x=rest]) simp
    next
      assume "has_cp (c2 # rest)"
      with "3.IH" obtain p q where "c2 # rest = p @ ''cp'' @ q" by blast
      then show ?thesis by (intro exI[where x="c1 # p"] exI[where x=q]) simp
    qed
  next
    assume "\<exists>p q. c1 # c2 # rest = p @ ''cp'' @ q"
    then obtain p q where eq: "c1 # c2 # rest = p @ ''cp'' @ q" by blast
    show "has_cp (c1 # c2 # rest)"
    proof (cases p)
      case Nil
      with eq show ?thesis by simp
    next
      case (Cons a p')
      with eq have "c2 # rest = p' @ ''cp'' @ q" by simp
      with "3.IH" have "has_cp (c2 # rest)" by blast
      then show ?thesis by simp
    qed
  qed
qed

lemma has_cp_append:
  "has_cp (xs @ ys) \<longleftrightarrow>
     has_cp xs \<or> has_cp ys \<or>
     (xs \<noteq> [] \<and> ys \<noteq> [] \<and> last xs = CHR ''c'' \<and> hd ys = CHR ''p'')"
proof (induction xs rule: has_cp.induct)
  case 1
  then show ?case by simp
next
  case (2 c)
  then show ?case by (cases ys) auto
next
  case (3 c1 c2 rest)
  then show ?case by auto
qed

lemma has_cp_cons_not_c[simp]:
  "c \<noteq> CHR ''c'' \<Longrightarrow> has_cp (c # xs) \<longleftrightarrow> has_cp xs"
  by (cases xs) simp_all

lemma special_ch_not_cp[simp]:
  "nl_ch \<noteq> CHR ''c''" "nl_ch \<noteq> CHR ''p''"
  "quote_ch \<noteq> CHR ''c''" "quote_ch \<noteq> CHR ''p''"
  unfolding nl_ch_def quote_ch_def
  by (simp_all add: of_char_of of_char_eq_iff[where 'a=nat, symmetric])

lemma not_has_cp_digits:
  "list_all is_digit_char xs \<Longrightarrow> \<not> has_cp xs"
  by (induction xs rule: has_cp.induct) (auto simp: is_digit_char_def)

lemma print_nat_not_has_cp[simp]:
  "\<not> has_cp (print_nat n)"
  by (rule not_has_cp_digits[OF print_nat_digits])

lemma print_nat_hd_not_p[simp]:
  "hd (print_nat n) \<noteq> CHR ''p''"
proof -
  obtain d ds where eq: "print_nat n = d # ds"
    using print_nat_nonempty[of n] by (cases "print_nat n") auto
  from print_nat_digits[of n] eq have "is_digit_char d" by simp
  then show ?thesis using eq by (auto simp: is_digit_char_def)
qed

lemma print_nat_last_not_c[simp]:
  "last (print_nat n) \<noteq> CHR ''c''"
proof -
  have "last (print_nat n) \<in> set (print_nat n)"
    using last_in_set[OF print_nat_nonempty[of n]] .
  with print_nat_digits[of n] have "is_digit_char (last (print_nat n))"
    by (simp add: list_all_iff)
  then show ?thesis by (auto simp: is_digit_char_def)
qed

lemma print_int_not_has_cp[simp]:
  "\<not> has_cp (print_int i)"
proof -
  have minus_step: "\<And>n. \<not> has_cp (CHR ''-'' # print_nat n)"
  proof -
    fix n
    show "\<not> has_cp (CHR ''-'' # print_nat n)"
      using has_cp_append[of "[CHR ''-'']" "print_nat n"]
      by (simp add: print_nat_nonempty)
  qed
  show ?thesis
    using minus_step by (simp add: print_int_def)
qed

lemma print_int_last_not_c[simp]:
  "last (print_int i) \<noteq> CHR ''c''"
  by (simp add: print_int_def print_nat_nonempty)

lemma print_rat_not_has_cp[simp]:
  "\<not> has_cp (print_rat r)"
  unfolding print_rat_def
  by (cases "quotient_of r") (simp add: has_cp_append)

lemma print_qubit_ref_not_has_cp[simp]:
  "\<not> has_cp (print_qubit_ref idx)"
  by (simp add: print_qubit_ref_def has_cp_append)

lemma print_qubit_ref_hd[simp]:
  "print_qubit_ref idx \<noteq> []" "hd (print_qubit_ref idx) = CHR ''q''"
  by (simp_all add: print_qubit_ref_def)

lemma print_qubit_ref_last[simp]:
  "last (print_qubit_ref idx) = CHR '']''"
  by (simp add: print_qubit_ref_def)

lemma print_result_ref_not_has_cp[simp]:
  "\<not> has_cp (print_result_ref idx)"
  by (simp add: print_result_ref_def has_cp_append)

lemma print_result_ref_hd[simp]:
  "print_result_ref idx \<noteq> []" "hd (print_result_ref idx) = CHR ''r''"
  by (simp_all add: print_result_ref_def)

lemma print_result_ref_last[simp]:
  "last (print_result_ref idx) = CHR '']''"
  by (simp add: print_result_ref_def)

lemma print_gate_not_has_cp[simp]:
  "\<not> has_cp (print_gate g)"
  by (cases g) (simp_all add: has_cp_append)

lemma print_gate_nonempty[simp]:
  "print_gate g \<noteq> []"
  by (cases g) simp_all

lemma print_gate_last[simp]:
  "last (print_gate g) = CHR '';''"
  by (cases g) (simp_all add: last_appendR print_qubit_ref_def)

lemma print_gate_hd_not_p[simp]:
  "hd (print_gate g) \<noteq> CHR ''p''"
  by (cases g) simp_all

lemma print_gates_not_has_cp[simp]:
  "\<not> has_cp (print_gates gs)"
  by (induction gs) (simp_all add: has_cp_append)

lemma print_gates_hd_not_p[simp]:
  "gs \<noteq> [] \<Longrightarrow> hd (print_gates gs) \<noteq> CHR ''p''"
  by (cases gs) simp_all

lemma print_gates_nonempty[simp]:
  "gs \<noteq> [] \<Longrightarrow> print_gates gs \<noteq> []"
  by (cases gs) simp_all

lemma print_gates_last_not_c[simp]:
  "gs \<noteq> [] \<Longrightarrow> last (print_gates gs) \<noteq> CHR ''c''"
proof (induction gs)
  case Nil then show ?case by simp
next
  case (Cons g gs')
  show ?case
  proof (cases "gs' = []")
    case True then show ?thesis by (simp add: last_appendR)
  next
    case False
    with Cons.IH have ih: "last (print_gates gs') \<noteq> CHR ''c''" by simp
    have "last (print_gates (g # gs')) = last (print_gates gs')"
      using False by (simp add: last_appendR)
    with ih show ?thesis by simp
  qed
qed

lemma print_measure_stmt_not_has_cp[simp]:
  "\<not> has_cp (print_measure_stmt qidx cidx)"
  by (simp add: print_measure_stmt_def has_cp_append)

lemma print_measures_not_has_cp[simp]:
  "\<not> has_cp (print_measures idx ms)"
  by (induction ms arbitrary: idx)
     (simp_all add: has_cp_append print_measure_stmt_def)

lemma print_measures_hd_not_p[simp]:
  "ms \<noteq> [] \<Longrightarrow> hd (print_measures idx ms) \<noteq> CHR ''p''"
  by (cases ms) (simp_all add: print_measure_stmt_def)

lemma print_circ_not_has_cp:
  "\<not> has_cp (print_circ cp)"
  by (cases "cp_gates cp"; cases "cp_measured cp";
      simp add: print_circ_def has_cp_append print_measure_stmt_def)

theorem print_circ_no_cp:
  "\<not> (\<exists>p q. print_circ cp = p @ ''cp'' @ q)"
  using has_cp_iff print_circ_not_has_cp by blast

end
