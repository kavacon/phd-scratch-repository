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

fun runCompilePre path =
  let val src = readFileOrStdin path
  in
    case SpecValidator.compile_pre_text src of
      SpecValidator.CliOk mlir => outAndExit (mlir, 0)
    | SpecValidator.CliErr err => outAndExit (err ^ "\n", 2)
  end

fun runCertify (srcPath, prePath, postPath) =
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
  let val mlir = readFileOrStdin path
  in
    case SpecValidator.roundtrip_mlir_text mlir of
      SpecValidator.CliOk text => outAndExit (text, 0)
    | SpecValidator.CliErr reason => outAndExit ("PARSE_ERROR: " ^ reason ^ "\n", 2)
  end

fun runRoundtripSrc path =
  let val src = readFileOrStdin path
  in
    case SpecValidator.roundtrip_src_text src of
      SpecValidator.CliOk text => outAndExit (text, 0)
    | SpecValidator.CliErr reason => outAndExit ("PARSE_ERROR: " ^ reason ^ "\n", 2)
  end

fun run () =
  (case CommandLine.arguments () of
     ["--compile-pre", srcPath] => runCompilePre srcPath
   | ["--certify", srcPath, prePath, postPath] => runCertify (srcPath, prePath, postPath)
   | ["--roundtrip-mlir", mlirPath] => runRoundtripMlir mlirPath
   | ["--roundtrip-src", srcPath] => runRoundtripSrc srcPath
   | _ => raise CliUsageError "usage: spec-validator (--compile-pre <src> | --certify <src> <pre> <post> | --roundtrip-mlir <mlir> | --roundtrip-src <src>)")
  handle CliUsageError msg => outAndExit ("PARSE_ERROR: " ^ msg ^ "\n", 2)
       | IO.Io {name, ...} => outAndExit ("PARSE_ERROR: cannot read input: " ^ name ^ "\n", 2)
       | ex => outAndExit ("PARSE_ERROR: " ^ exnMessage ex ^ "\n", 2)

end

fun main () = SpecValidatorCLI.run ();
