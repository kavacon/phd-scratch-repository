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

fun run () =
  (case CommandLine.arguments () of
     ["--compile-pre", srcPath] => runCompilePre srcPath
   | ["--certify", srcPath, prePath, postPath] => runCertify (srcPath, prePath, postPath)
   | ["--roundtrip-mlir", mlirPath] => runRoundtripMlir mlirPath
   | ["--roundtrip-src", srcPath] => runRoundtripSrc srcPath
   | _ => raise CliUsageError "usage: spec-validator (--compile-pre <src> | --certify <src> <pre> <post> | --roundtrip-mlir <mlir> | --roundtrip-src <src>)")
  handle CliUsageError msg => outAndExit ("CLI_ERROR: " ^ msg ^ "\n", 2)
       | IO.Io {name, ...} => outAndExit ("IO_ERROR: cannot read input: " ^ name ^ "\n", 2)
       | ex => outAndExit ("CLI_ERROR: " ^ exnMessage ex ^ "\n", 2)

end

fun main () = SpecValidatorCLI.run ();
