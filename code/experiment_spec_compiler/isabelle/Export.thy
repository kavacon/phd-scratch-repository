theory Export
  imports CLI "HOL-Library.Code_Target_Numeral"
begin

section \<open>Poly/ML Warning-Free Code Equations\<close>

lemma equal_bool_code[code]:
  "HOL.equal (a :: bool) b \<longleftrightarrow> (if a then b else \<not> b)"
  by (cases a) (simp_all add: equal_bool_def)

lemma nth_code[code]:
  "(xs :: 'a list) ! n =
     (case xs of
        [] \<Rightarrow> Code.abort (STR ''nth: index out of bounds'') (\<lambda>_. [] ! n)
      | x # xs' \<Rightarrow> if n = 0 then x else xs' ! (n - 1))"
  by (cases xs; cases n) simp_all

section \<open>SML Code Generation for Raw-Text Spec Compiler & Validator CLI\<close>

export_code
  compile_pre_text certify_raw_text roundtrip_mlir_text roundtrip_src_text
  certify_reg_raw_text roundtrip_reg_text resolve_instances_verified_text
  CliOk CliParseErr CliElabErr CertOk CertReject CertParseErr
  in SML module_name SpecValidator file_prefix "spec_validator"

end
