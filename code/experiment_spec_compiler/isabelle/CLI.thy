theory CLI
  imports Elaborate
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

end
