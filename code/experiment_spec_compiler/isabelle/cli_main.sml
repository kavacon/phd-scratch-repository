(* Exit-code & stdout contract for spec-validator:
 *   0: success (CERTIFIED for --certify; printed text for --compile-pre / --roundtrip-src / --roundtrip-mlir)
 *   1: certification failed (REJECTED: <reason>)
 *   2: failure:
 *        PARSE_ERROR: <reason>      (surface or generic-MLIR parse failure)
 *        ELABORATE_ERROR: <reason>  (surface elaboration failure)
 *        CLI_ERROR: <reason>        (invalid CLI arguments / duplicate stdin '-')
 *        IO_ERROR: <reason>         (unreadable input file / OS I/O error)
 *)
structure SpecValidatorCLI = struct

exception CliUsageError of string

fun readFileOrStdin "-" = TextIO.inputAll TextIO.stdIn
  | readFileOrStdin path =
      let
        val ins = TextIO.openIn path
        val content = TextIO.inputAll ins
            handle ex => (TextIO.closeIn ins; raise ex)
      in
        TextIO.closeIn ins;
        content
      end

fun outAndExit (msg, code) =
  (TextIO.output (TextIO.stdOut, msg);
   TextIO.flushOut TextIO.stdOut;
   Posix.Process.exit (Word8.fromInt code))

fun handleCliResult (SpecValidator.CliOk text) = outAndExit (text, 0)
  | handleCliResult (SpecValidator.CliParseErr reason) =
      outAndExit ("PARSE_ERROR: " ^ reason ^ "\n", 2)
  | handleCliResult (SpecValidator.CliElabErr reason) =
      outAndExit ("ELABORATE_ERROR: " ^ reason ^ "\n", 2)

fun runCompilePre path =
  handleCliResult (SpecValidator.compile_pre_text (readFileOrStdin path))

fun runCertify (srcPath, prePath, postPath) =
  if List.length (List.filter (fn p => p = "-") [srcPath, prePath, postPath]) > 1 then
    raise CliUsageError "at most one input argument may be '-' (stdin)"
  else
    let
      val src = readFileOrStdin srcPath
      val pre = readFileOrStdin prePath
      val post = readFileOrStdin postPath
    in
      case SpecValidator.certify_raw_text src pre post of
        SpecValidator.CertOk => outAndExit ("CERTIFIED\n", 0)
      | SpecValidator.CertReject reason => outAndExit ("REJECTED: " ^ reason ^ "\n", 1)
      | SpecValidator.CertParseErr reason => outAndExit ("PARSE_ERROR: " ^ reason ^ "\n", 2)
    end

fun runRoundtripMlir path =
  handleCliResult (SpecValidator.roundtrip_mlir_text (readFileOrStdin path))

fun runRoundtripSrc path =
  handleCliResult (SpecValidator.roundtrip_src_text (readFileOrStdin path))

fun runCertifyReg (srcPath, prePath, postPath, regPath) =
  if List.length (List.filter (fn p => p = "-") [srcPath, prePath, postPath, regPath]) > 1 then
    raise CliUsageError "at most one input argument may be '-' (stdin)"
  else
    let
      val src = readFileOrStdin srcPath
      val pre = readFileOrStdin prePath
      val post = readFileOrStdin postPath
      val reg = readFileOrStdin regPath
    in
      case SpecValidator.certify_reg_raw_text src pre post reg of
        SpecValidator.CertOk => outAndExit ("CERTIFIED\n", 0)
      | SpecValidator.CertReject reason => outAndExit ("REJECTED: " ^ reason ^ "\n", 1)
      | SpecValidator.CertParseErr reason => outAndExit ("PARSE_ERROR: " ^ reason ^ "\n", 2)
    end

fun runRoundtripReg path =
  handleCliResult (SpecValidator.roundtrip_reg_text (readFileOrStdin path))

fun runResolveInstancesVerified path =
  handleCliResult (SpecValidator.resolve_instances_verified_text (readFileOrStdin path))

fun runEmitCircuit path =
  handleCliResult (SpecValidator.emit_circuit_text (readFileOrStdin path))

fun runRoundtripCircuit path =
  handleCliResult (SpecValidator.roundtrip_circuit_text (readFileOrStdin path))

fun runCertifyCircuit (srcPath, prePath, postPath, regPath, circPath) =
  if List.length (List.filter (fn p => p = "-") [srcPath, prePath, postPath, regPath, circPath]) > 1 then
    raise CliUsageError "at most one input argument may be '-' (stdin)"
  else
    let
      val src = readFileOrStdin srcPath
      val pre = readFileOrStdin prePath
      val post = readFileOrStdin postPath
      val reg = readFileOrStdin regPath
      val circ = readFileOrStdin circPath
    in
      case SpecValidator.certify_circuit_raw_text src pre post reg circ of
        SpecValidator.CertOk => outAndExit ("CERTIFIED\n", 0)
      | SpecValidator.CertReject reason => outAndExit ("REJECTED: " ^ reason ^ "\n", 1)
      | SpecValidator.CertParseErr reason => outAndExit ("PARSE_ERROR: " ^ reason ^ "\n", 2)
    end

fun run () =
  (case CommandLine.arguments () of
     ["--compile-pre", srcPath] => runCompilePre srcPath
   | ["--certify", srcPath, prePath, postPath] => runCertify (srcPath, prePath, postPath)
   | ["--roundtrip-mlir", mlirPath] => runRoundtripMlir mlirPath
   | ["--roundtrip-src", srcPath] => runRoundtripSrc srcPath
   | ["--certify-reg", srcPath, prePath, postPath, regPath] =>
       runCertifyReg (srcPath, prePath, postPath, regPath)
   | ["--roundtrip-reg", regPath] => runRoundtripReg regPath
   | ["--resolve-instances-verified", mlirPath] => runResolveInstancesVerified mlirPath
   | ["--emit-circuit", regPath] => runEmitCircuit regPath
   | ["--roundtrip-circuit", circPath] => runRoundtripCircuit circPath
   | ["--certify-circuit", srcPath, prePath, postPath, regPath, circPath] =>
       runCertifyCircuit (srcPath, prePath, postPath, regPath, circPath)
   | _ => raise CliUsageError "usage: spec-validator (--compile-pre <src> | --certify <src> <pre> <post> | --certify-reg <src> <pre> <post> <reg> | --certify-circuit <src> <pre> <post> <reg> <qasm> | --emit-circuit <reg> | --roundtrip-mlir <mlir> | --roundtrip-reg <reg> | --roundtrip-circuit <qasm> | --roundtrip-src <src> | --resolve-instances-verified <mlir>)")
  handle CliUsageError msg => outAndExit ("CLI_ERROR: " ^ msg ^ "\n", 2)
       | IO.Io {name, ...} => outAndExit ("IO_ERROR: cannot read input: " ^ name ^ "\n", 2)
       | ex => outAndExit ("CLI_ERROR: " ^ exnMessage ex ^ "\n", 2)

end

fun main () = SpecValidatorCLI.run ();
