structure SpecValidatorCLI = struct

exception ParseError of string

datatype sexpr =
  Sym of string
| Str of string
| SList of sexpr list

fun failParse msg = raise ParseError msg

fun isSpace c =
  c = #" " orelse c = #"\n" orelse c = #"\r" orelse c = #"\t"

fun isDelim c =
  isSpace c orelse c = #"(" orelse c = #")" orelse c = #"\"" orelse c = #";"

fun skipComment s i n =
  if i >= n then i
  else if String.sub (s, i) = #"\n" then i + 1
  else skipComment s (i + 1) n

fun skipWs s i n =
  if i >= n then i
  else
    let val c = String.sub (s, i)
    in
      if isSpace c then skipWs s (i + 1) n
      else if c = #";" then skipWs s (skipComment s (i + 1) n) n
      else i
    end

fun parseString s i n acc =
  if i >= n then failParse "unterminated string literal"
  else
    let val c = String.sub (s, i)
    in
      if Char.ord c >= 128 then failParse "non-ASCII character in string literal"
      else if c = #"\"" then (String.implode (rev acc), i + 1)
      else if c = #"\\" then
        if i + 1 >= n then failParse "unterminated escape in string literal"
        else
          let val esc = String.sub (s, i + 1)
          in
            case esc of
              #"\"" => parseString s (i + 2) n (#"\"" :: acc)
            | #"\\" => parseString s (i + 2) n (#"\\" :: acc)
            | #"n"  => parseString s (i + 2) n (#"\n" :: acc)
            | #"t"  => parseString s (i + 2) n (#"\t" :: acc)
            | #"r"  => parseString s (i + 2) n (#"\r" :: acc)
            | _     => failParse ("unsupported escape sequence \\" ^ String.str esc)
          end
      else if Char.ord c < 32 then failParse "control character in string literal"
      else parseString s (i + 1) n (c :: acc)
    end

fun parseSymbol s i n acc =
  if i >= n then (String.implode (rev acc), i)
  else
    let val c = String.sub (s, i)
    in
      if isDelim c then (String.implode (rev acc), i)
      else if Char.ord c >= 128 orelse Char.ord c < 32 then failParse "invalid character in symbol"
      else parseSymbol s (i + 1) n (c :: acc)
    end

fun parseSexpr s i n =
  let val j = skipWs s i n
  in
    if j >= n then failParse "unexpected end of input"
    else
      let val c = String.sub (s, j)
      in
        if c = #"(" then parseList s (j + 1) n []
        else if c = #")" then failParse "unexpected ')'"
        else if c = #"\"" then
          let val (strVal, k) = parseString s (j + 1) n []
          in (Str strVal, k) end
        else
          let val (symVal, k) = parseSymbol s j n []
          in
            if symVal = "" then failParse "empty atom"
            else (Sym symVal, k)
          end
      end
  end

and parseList s i n acc =
  let val j = skipWs s i n
  in
    if j >= n then failParse "unterminated '('"
    else if String.sub (s, j) = #")" then (SList (rev acc), j + 1)
    else
      let val (elem, k) = parseSexpr s j n
      in parseList s k n (elem :: acc) end
  end

fun parseOneDocument input =
  let
    val n = String.size input
    val (sx, nextIdx) = parseSexpr input 0 n
    val endIdx = skipWs input nextIdx n
  in
    if endIdx < n then failParse "trailing tokens after S-expression"
    else sx
  end

fun parseUnsignedDigits [] _ = failParse "expected integer digits"
  | parseUnsignedDigits cs acc =
      let
        fun step [] v = v
          | step (c :: rest) v =
              if Char.isDigit c then
                let val d = IntInf.fromInt (Char.ord c - Char.ord #"0")
                in step rest (IntInf.+ (IntInf.* (v, 10), d)) end
              else failParse "invalid integer literal"
      in
        step cs acc
      end

fun parseSignedInt s =
  case String.explode s of
    [] => failParse "empty integer literal"
  | #"-" :: rest => IntInf.~ (parseUnsignedDigits rest 0)
  | cs => parseUnsignedDigits cs 0

fun parsePosInt s =
  let val v = parseSignedInt s
  in
    if IntInf.> (v, 0) then v
    else failParse ("expected positive integer, got " ^ s)
  end

fun parseNatInt s =
  case String.explode s of
    [] => failParse "empty natural number"
  | #"-" :: _ => failParse ("expected non-negative integer, got " ^ s)
  | cs => parseUnsignedDigits cs 0

fun expectStr (Str s) = s
  | expectStr _ = failParse "expected string atom"

fun expectSym (Sym s) = s
  | expectSym _ = failParse "expected symbol atom"

fun expectList (SList xs) = xs
  | expectList _ = failParse "expected list"

fun parseBinop (Sym "add") = SpecValidator.Add
  | parseBinop (Sym "sub") = SpecValidator.Sub
  | parseBinop (Sym "mul") = SpecValidator.Mul
  | parseBinop (Sym "div") = SpecValidator.Div
  | parseBinop _ = failParse "expected binop (add|sub|mul|div)"

fun parseRat (SList [Sym "rat", Sym nStr, Sym dStr]) =
      SpecValidator.mk_rat (parseSignedInt nStr) (parsePosInt dStr)
  | parseRat _ = failParse "expected (rat <signed-int> <pos-int>)"

fun parseScalarTy (Sym "real") = SpecValidator.TReal
  | parseScalarTy (Sym "dist") = SpecValidator.TDist
  | parseScalarTy _ = failParse "expected scalar type (real|dist)"

fun parseTy (Sym "real") = SpecValidator.TScalar SpecValidator.TReal
  | parseTy (Sym "dist") = SpecValidator.TScalar SpecValidator.TDist
  | parseTy (SList [Sym "vec", SList ts]) =
      (case ts of
         [] => failParse "vector type must be non-empty"
       | _  => SpecValidator.TVec (map parseScalarTy ts))
  | parseTy _ = failParse "expected type (real|dist|(vec (...)))"

fun parseAstExpr (SList [Sym "real", r]) =
      SpecValidator.mk_ae_real (parseRat r)
  | parseAstExpr (SList [Sym "var", Str v]) =
      SpecValidator.mk_ae_var v
  | parseAstExpr (SList [Sym "dist", Str k]) =
      SpecValidator.mk_ae_dist k
  | parseAstExpr (SList [Sym "indep", e]) =
      SpecValidator.mk_ae_dist_indep (parseAstExpr e)
  | parseAstExpr (SList [Sym "op", bop, e1, e2]) =
      SpecValidator.mk_ae_op (parseBinop bop) (parseAstExpr e1) (parseAstExpr e2)
  | parseAstExpr (SList [Sym "vec", SList es]) =
      SpecValidator.mk_ae_vec (map parseAstExpr es)
  | parseAstExpr _ = failParse "invalid AST expression"

fun parseAstStmt (SList [Sym "assign", Str v, e]) =
      SpecValidator.mk_as_assign v (parseAstExpr e)
  | parseAstStmt (SList [Sym "update", Str v, bop, e]) =
      SpecValidator.mk_as_update v (parseBinop bop) (parseAstExpr e)
  | parseAstStmt (SList [Sym "expr", e]) =
      SpecValidator.mk_as_expr (parseAstExpr e)
  | parseAstStmt _ = failParse "invalid AST statement"

fun parseAstProg (SList [Sym "prog", SList stmts, e]) =
      SpecValidator.mk_aprog (map parseAstStmt stmts) (parseAstExpr e)
  | parseAstProg _ = failParse "expected (prog (<stmt> ...) <expr>)"

fun parseIrOp (SList [Sym "alloca", Str dst, t]) =
      SpecValidator.mk_ir_alloca dst (parseTy t)
  | parseIrOp (SList [Sym "store", Str src, Str slot]) =
      SpecValidator.mk_ir_store src slot
  | parseIrOp (SList [Sym "load", Str dst, Str slot, t]) =
      SpecValidator.mk_ir_load dst slot (parseTy t)
  | parseIrOp (SList [Sym "const", Str dst, r]) =
      SpecValidator.mk_ir_const dst (parseRat r)
  | parseIrOp (SList [Sym "dist", Str dst, Str k]) =
      SpecValidator.mk_ir_dist dst k
  | parseIrOp (SList [Sym "op", Str dst, bop, Str l, Str r, t]) =
      SpecValidator.mk_ir_op dst (parseBinop bop) l r (parseTy t)
  | parseIrOp (SList [Sym "dot", Str dst, Str l, Str r, t]) =
      SpecValidator.mk_ir_dot dst l r (parseTy t)
  | parseIrOp (SList [Sym "vec", Str dst, SList elems, t]) =
      SpecValidator.mk_ir_vec dst (map expectStr elems) (parseTy t)
  | parseIrOp (SList [Sym "extract", Str dst, Str v, Sym idxStr, t]) =
      SpecValidator.mk_ir_extract dst v (parseNatInt idxStr) (parseTy t)
  | parseIrOp (SList [Sym "instance", Str dst, Str src]) =
      SpecValidator.mk_ir_instance dst src
  | parseIrOp _ = failParse "invalid IR op"

fun parseIrProg (SList [Sym "ir", SList ops, SList [Sym "return", Str retSsa, retTy]]) =
      SpecValidator.mk_ir_prog (map parseIrOp ops) retSsa (parseTy retTy)
  | parseIrProg _ = failParse "expected (ir (<ir-op> ...) (return \"<ssa>\" <ty>))"

fun parseCertify (SList [Sym "certify", astS, preS, postS]) =
      (parseAstProg astS, parseIrProg preS, parseIrProg postS)
  | parseCertify _ = failParse "expected (certify <ast-prog> <ir-pre> <ir-post>)"

fun readInput args =
  case args of
    [] => TextIO.inputAll TextIO.stdIn
  | [path] =>
      let
        val ins = TextIO.openIn path
        val content = TextIO.inputAll ins
            handle ex => (TextIO.closeIn ins; raise ex)
      in
        TextIO.closeIn ins;
        content
      end
  | _ => failParse "usage: spec-validator [file]"

fun run () =
  let
    val input = readInput (CommandLine.arguments ())
                handle IO.Io {name, ...} => failParse ("cannot read input: " ^ name)
    val sx = parseOneDocument input
    val (ast, irPre, irPost) = parseCertify sx
  in
    case SpecValidator.check_prog_eq_lit ast irPre irPost of
      NONE =>
        (TextIO.output (TextIO.stdOut, "CERTIFIED\n");
         TextIO.flushOut TextIO.stdOut;
         OS.Process.exit OS.Process.success)
    | SOME reason =>
        (TextIO.output (TextIO.stdOut, "REJECTED: " ^ reason ^ "\n");
         TextIO.flushOut TextIO.stdOut;
         OS.Process.exit OS.Process.failure)
  end
  handle ParseError msg =>
           (TextIO.output (TextIO.stdOut, "PARSE_ERROR: " ^ msg ^ "\n");
            TextIO.flushOut TextIO.stdOut;
            Posix.Process.exit (Word8.fromInt 2))
       | Fail msg =>
           (TextIO.output (TextIO.stdOut, "PARSE_ERROR: " ^ msg ^ "\n");
            TextIO.flushOut TextIO.stdOut;
            Posix.Process.exit (Word8.fromInt 2))
       | ex =>
           (TextIO.output (TextIO.stdOut, "PARSE_ERROR: " ^ exnMessage ex ^ "\n");
            TextIO.flushOut TextIO.stdOut;
            Posix.Process.exit (Word8.fromInt 2))

end

fun main () = SpecValidatorCLI.run ();
