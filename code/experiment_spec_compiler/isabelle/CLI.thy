theory CLI
  imports Elaborate RegSyntax RegValidator ResolveInstances CircuitLowering CircuitLoweringProofs CircuitSyntax
begin

section \<open>Raw-Text CLI Entrypoints\<close>

text \<open>
  Pure raw-text entrypoints exported to SML (\<open>Export.thy\<close>) and invoked by \<open>cli_main.sml\<close>.
  Error constructors carry unprefixed messages; \<open>cli_main.sml\<close> formats the canonical
  \<open>PARSE_ERROR:\<close>, \<open>ELABORATE_ERROR:\<close>, \<open>CERTIFIED\<close>, and \<open>REJECTED:\<close> stdout lines.
\<close>

datatype cli_result =
  CliOk String.literal
| CliParseErr String.literal
| CliElabErr String.literal

datatype cert_result =
  CertOk
| CertReject String.literal
| CertParseErr String.literal

definition compile_pre_text :: "String.literal \<Rightarrow> cli_result" where
  "compile_pre_text src_lit =
     (case SourceSyntax.parse_src (String.explode src_lit) of
        None \<Rightarrow> CliParseErr (String.implode ''failed to parse source program'')
      | Some ast \<Rightarrow>
          (case elaborate_ast ast of
             Inl err \<Rightarrow> CliElabErr (String.implode err)
           | Inr ir \<Rightarrow> CliOk (String.implode (MLIRSyntax.print_mlir ir))))"

definition certify_raw_text ::
  "String.literal \<Rightarrow> String.literal \<Rightarrow> String.literal \<Rightarrow> cert_result" where
  "certify_raw_text src_lit pre_lit post_lit =
     (case SourceSyntax.parse_src (String.explode src_lit) of
        None \<Rightarrow> CertParseErr (String.implode ''failed to parse source program'')
      | Some ast \<Rightarrow>
          (case MLIRSyntax.parse_mlir (String.explode pre_lit) of
             None \<Rightarrow> CertParseErr (String.implode ''failed to parse pre-MLIR'')
           | Some ir_pre \<Rightarrow>
               (case MLIRSyntax.parse_mlir (String.explode post_lit) of
                  None \<Rightarrow> CertParseErr (String.implode ''failed to parse post-MLIR'')
                | Some ir_post \<Rightarrow>
                    (case Validator.check_prog_eq_result ast ir_pre ir_post of
                       None \<Rightarrow> CertOk
                     | Some reason \<Rightarrow> CertReject (String.implode reason)))))"

definition roundtrip_mlir_text :: "String.literal \<Rightarrow> cli_result" where
  "roundtrip_mlir_text mlir_lit =
     (case MLIRSyntax.parse_mlir (String.explode mlir_lit) of
        None \<Rightarrow> CliParseErr (String.implode ''failed to parse MLIR'')
      | Some ir \<Rightarrow> CliOk (String.implode (MLIRSyntax.print_mlir ir)))"

definition roundtrip_src_text :: "String.literal \<Rightarrow> cli_result" where
  "roundtrip_src_text src_lit =
     (case SourceSyntax.parse_src (String.explode src_lit) of
        None \<Rightarrow> CliParseErr (String.implode ''failed to parse source program'')
      | Some ast \<Rightarrow> CliOk (String.implode (SourceSyntax.print_src ast)))"

definition certify_reg_raw_text ::
  "String.literal \<Rightarrow> String.literal \<Rightarrow> String.literal \<Rightarrow> String.literal \<Rightarrow> cert_result" where
  "certify_reg_raw_text src_lit pre_lit post_lit reg_lit =
     (case SourceSyntax.parse_src (String.explode src_lit) of
        None \<Rightarrow> CertParseErr (String.implode ''failed to parse source program'')
      | Some ast \<Rightarrow>
          (case MLIRSyntax.parse_mlir (String.explode pre_lit) of
             None \<Rightarrow> CertParseErr (String.implode ''failed to parse pre-MLIR'')
           | Some ir_pre \<Rightarrow>
               (case MLIRSyntax.parse_mlir (String.explode post_lit) of
                  None \<Rightarrow> CertParseErr (String.implode ''failed to parse post-MLIR'')
                | Some ir_post \<Rightarrow>
                    (case RegSyntax.parse_reg_mlir (String.explode reg_lit) of
                       None \<Rightarrow> CertParseErr (String.implode ''failed to parse reg-MLIR'')
                     | Some reg_p \<Rightarrow>
                         (case RegValidator.check_reg_prog_eq_result ast ir_pre ir_post reg_p of
                            None \<Rightarrow> CertOk
                          | Some reason \<Rightarrow> CertReject (String.implode reason))))))"

definition roundtrip_reg_text :: "String.literal \<Rightarrow> cli_result" where
  "roundtrip_reg_text reg_lit =
     (case RegSyntax.parse_reg_mlir (String.explode reg_lit) of
        None \<Rightarrow> CliParseErr (String.implode ''failed to parse reg-MLIR'')
      | Some reg_p \<Rightarrow> CliOk (String.implode (RegSyntax.print_reg_mlir reg_p)))"

definition resolve_instances_verified_text :: "String.literal \<Rightarrow> cli_result" where
  "resolve_instances_verified_text mlir_lit =
     (case MLIRSyntax.parse_mlir (String.explode mlir_lit) of
        None \<Rightarrow> CliParseErr (String.implode ''failed to parse MLIR'')
      | Some ir \<Rightarrow>
          (case ResolveInstances.resolve_ir_instances ir of
             Inl err \<Rightarrow> CliElabErr (String.implode err)
           | Inr ir' \<Rightarrow> CliOk (String.implode (MLIRSyntax.print_mlir ir'))))"

definition emit_circuit_text :: "String.literal \<Rightarrow> cli_result" where
  "emit_circuit_text reg_lit =
     (case RegSyntax.parse_reg_mlir (String.explode reg_lit) of
        None \<Rightarrow> CliParseErr (String.implode ''failed to parse reg-MLIR'')
      | Some reg_p \<Rightarrow>
          (case CircuitLowering.lower_reg_to_circ reg_p of
             Inl err \<Rightarrow> CliElabErr (String.implode err)
           | Inr cp \<Rightarrow> CliOk (String.implode (CircuitSyntax.print_circ cp))))"

definition roundtrip_circuit_text :: "String.literal \<Rightarrow> cli_result" where
  "roundtrip_circuit_text circ_lit =
     (case CircuitSyntax.parse_circ (String.explode circ_lit) of
        None \<Rightarrow> CliParseErr (String.implode ''failed to parse OpenQASM 2.0 circuit'')
      | Some cp \<Rightarrow> CliOk (String.implode (CircuitSyntax.print_circ cp)))"

definition certify_circuit_raw_text ::
  "String.literal \<Rightarrow> String.literal \<Rightarrow> String.literal \<Rightarrow> String.literal \<Rightarrow> String.literal \<Rightarrow> cert_result" where
  "certify_circuit_raw_text src_lit pre_lit post_lit reg_lit circ_lit =
     (case certify_reg_raw_text src_lit pre_lit post_lit reg_lit of
        CertParseErr msg \<Rightarrow> CertParseErr msg
      | CertReject msg \<Rightarrow> CertReject msg
      | CertOk \<Rightarrow>
          (case RegSyntax.parse_reg_mlir (String.explode reg_lit) of
             None \<Rightarrow> CertParseErr (String.implode ''failed to parse reg-MLIR'')
           | Some reg_p \<Rightarrow>
               (case CircuitSyntax.parse_circ (String.explode circ_lit) of
                  None \<Rightarrow> CertParseErr (String.implode ''failed to parse OpenQASM 2.0 circuit'')
                | Some cp \<Rightarrow>
                    (case CircuitLowering.lower_reg_to_circ reg_p of
                       Inl err \<Rightarrow> CertReject (String.implode err)
                     | Inr cp' \<Rightarrow>
                         if cp = cp' \<and> CircuitIR.wf_circ_prog cp then CertOk
                         else CertReject (String.implode ''circuit mismatch or ill-formed circuit'')))))"

theorem certify_circuit_raw_text_sound:
  assumes hL: "wf_uniform_pow2_law_env L"
    and ok: "certify_circuit_raw_text src_lit pre_lit post_lit reg_lit circ_lit = CertOk"
  shows "\<exists>ast ir_pre ir_post reg_p cp \<mu>.
           SourceSyntax.parse_src (String.explode src_lit) = Some ast \<and>
           MLIRSyntax.parse_mlir (String.explode pre_lit) = Some ir_pre \<and>
           MLIRSyntax.parse_mlir (String.explode post_lit) = Some ir_post \<and>
           RegSyntax.parse_reg_mlir (String.explode reg_lit) = Some reg_p \<and>
           CircuitSyntax.parse_circ (String.explode circ_lit) = Some cp \<and>
           CircuitIR.wf_circ_prog cp \<and>
           denote_p Map.empty Map.empty (interp_prog L ast) = Some \<mu> \<and>
           denote_ir L ir_pre = Some \<mu> \<and>
           denote_ir L ir_post = Some \<mu> \<and>
           denote_reg L reg_p = Some \<mu> \<and>
           CircuitIR.circ_out_law cp = \<mu> \<and>
           eval_p Map.empty Map.empty (interp_prog L ast) \<mu>"
proof -
  from ok have reg_ok: "certify_reg_raw_text src_lit pre_lit post_lit reg_lit = CertOk"
    by (auto simp: certify_circuit_raw_text_def split: cert_result.splits)
  from reg_ok obtain ast ir_pre ir_post reg_p where
    p_src: "SourceSyntax.parse_src (String.explode src_lit) = Some ast" and
    p_pre: "MLIRSyntax.parse_mlir (String.explode pre_lit) = Some ir_pre" and
    p_post: "MLIRSyntax.parse_mlir (String.explode post_lit) = Some ir_post" and
    p_reg: "RegSyntax.parse_reg_mlir (String.explode reg_lit) = Some reg_p" and
    chk: "RegValidator.check_reg_prog_eq ast ir_pre ir_post reg_p"
    by (auto simp: certify_reg_raw_text_def RegValidator.check_reg_prog_eq_def split: option.splits)
  from ok reg_ok p_reg obtain cp where
    p_circ: "CircuitSyntax.parse_circ (String.explode circ_lit) = Some cp" and
    hl: "CircuitLowering.lower_reg_to_circ reg_p = Inr cp" and
    hwf: "CircuitIR.wf_circ_prog cp"
    by (auto simp: certify_circuit_raw_text_def split: option.splits sum.splits if_splits)
  from hL have hL_int: "wf_int_range_law_env L"
    by (simp add: wf_uniform_pow2_law_env_def)
  from RegValidator.check_reg_prog_eq_sound[OF hL_int chk] obtain \<mu> where
    ast_mu: "denote_p Map.empty Map.empty (interp_prog L ast) = Some \<mu>" and
    pre_mu: "denote_ir L ir_pre = Some \<mu>" and
    post_mu: "denote_ir L ir_post = Some \<mu>" and
    reg_mu: "denote_reg L reg_p = Some \<mu>" and
    eval_mu: "eval_p Map.empty Map.empty (interp_prog L ast) \<mu>"
    by blast
  from lower_reg_to_circ_sound[OF hL reg_mu hl]
  have circ_mu: "CircuitIR.circ_out_law cp = \<mu>" .
  show ?thesis
    using p_src p_pre p_post p_reg p_circ hwf ast_mu pre_mu post_mu reg_mu circ_mu eval_mu
    by blast
qed

end
