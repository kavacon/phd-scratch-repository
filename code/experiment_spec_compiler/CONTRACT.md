# Experiment Contract: `experiment_spec_compiler` (Frozen Wave 0 Spec)

This document is the single frozen interface shared across all `/swarm` workers (`isabelle-adequacy`, `mlir-compiler`, `isabelle-validator`, `bridge-tester`, and `spec-reviewer`) on branch `con-spec-compiler-experiment`.

Any change to the surface syntax, `Value-dist` MLIR dialect, S-expression schema, or toolchain paths requires `@coordinator` sign-off before merging.

---

## 0. Scope & Non-Leakage Rules

- **In scope (Stages 0–3):** Surface grammar of `Syntax.thy`, `Value-dist` (`vdist`) MLIR dialect, zero-rewrite spine (`mem2reg`, `sccp`, `cse`, `canonicalize`, `resolve-vdist-instances`), compositional Isabelle validator (`export_code` + Poly/ML CLI + `xDSL` bridge), and Stage 3 proven algebraic rewrites (`x ± 0`, `(x ± c1) ± c2`).
- **Hard-stopped (Stretch Goals S1–S4 — DO NOT IMPLEMENT):**
  - `S1`: Small-step continuation machine (`M1–M5`).
  - `S2`: Booleans, comparisons, conditionals (`scf.if`), structured loops (`scf.for`/`scf.while`), or recursion.
  - `S3`: Linear register lowering, bitwidth narrowing (`i32`), `in-place-updates` consumption checks, ancilla `release`, or MQT `qc` circuit lowering.
  - `S4`: Universal (`∀p`) elaboration / replay compiler proofs (`2A+`/`2C`).
- **Zero bias leakage from `experiment_existing_ir`:**
  - Never import from `experiment_existing_ir` (`code/helper/tests/test_layering.py` enforces this).
  - Never introduce `i32` / fixed-width integer lock-in, rank-0 `memref<!dist>` reference cells, `dist.is_single`, `DROP` assertions, or `add_assign` consumption checks.

---

## 1. Surface Syntax (Shared Lark `grammar_v3.lark` for `Syntax.thy`)

The frontend reads source using a local Lark LALR(1) parser and transformer in `experiment_spec_compiler/elaborate.py` backed by `code/helper/resources/grammar_v3.lark`, matching the conventions of `grammar_v1.lark` and `grammar_v2.lark` narrowed to the formalised core in `code/formalisation/isabelle/big_step_rv_semantics/Syntax.thy`:

```text
start          ::= statement* return_stmt
statement      ::= NAME "=" expr ";"                               -> SAssign
                 | NAME ("+=" | "-=" | "*=" | "/=") expr ";"       -> SUpdate
                 | expr ";"                                        -> SExpr
return_stmt    ::= "return" expr ";"                               -> PReturn
expr           ::= sum
product        ::= atom | product ("*" | "/") atom
atom           ::= number
                 | DISTRIBUTION                                    -> EDist "<start>..<stop>"
                 | "dist" "(" expr ")"                             -> EDistIndep expr
                 | "[" expr ("," expr)* "]"                        -> EVec (non-empty)
                 | NAME                                            -> EVar
                 | "(" expr ")"
number         ::= NUMBER                                          -> EReal (exact Fraction)
                 | "-" NUMBER                                      -> EReal (negative exact Fraction)
```

- **Lexical & distribution rules:**
  - `NAME`: `CNAME` (`[a-zA-Z_][a-zA-Z0-9_]*`), excluding reserved keywords `dist` and `return`.
  - `number`: standard Lark `common.NUMBER` (`0`, `42`, `1.5`, `.5`, `1.`, `1e-6`, etc.) with optional leading literal `-`, parsed directly via `Fraction(str(text))` without IEEE-754 `float` conversion and emitted as reduced rational `(num, den)` with `den > 0`. General unary `-` on non-literals (`-a`, `-(a + 1)`, `-[1, 2]`) is excluded to match `Syntax.thy` directly (write `0 - a` or `(-1) * v` instead).
  - `DISTRIBUTION.2`: `SIGNED_INT WS? ".." WS? SIGNED_INT` (higher lexer priority than `NUMBER`/`-` so `0..4` does not lex as `0.` and `-2..3` lexes cleanly), representing the uniform discrete probability law over integers `[start, stop)` with `start < stop` (validated in `_ToSyntax.distribution`; invalid ranges such as `3..3`, `4..0`, or non-integer bounds `0..1.5` raise `ParseError`). Maps to `EDist("<start>..<stop>")` (`TScalar TDist`).
  - `dist(expr)`: unconditionally parses as `EDistIndep(expr)` (no lexical `bound_vars` overload), type-checked under `T_Dist_Indep` (`expr` must have type `TScalar TDist`, returning `TScalar TDist`).
  - Operator precedence: `*`, `/` (left-assoc) > `+`, `-` (left-assoc).
  - Whitespace and `//` line comments (`COMMENT: "//" /[^\n]*/`) are ignored.
  - **Reject anything outside `Syntax.thy` / `grammar_v3.lark`** (no unary `-expr`, `if`, `for`, `while`, `function`, `?=`, `~=`, comparisons, booleans, or empty vectors `[]`).
- **Symbolic distributions:** `start..stop` (`EDist("<start>..<stop>")`) names an abstract real probability law interpreted uniformly in any valid `law_env :: string => real measure` satisfying `∀k. is_real_law (law_env k)`.

### Elaboration Correlation & Explicit Re-preparation Semantics (`BigStep.thy` faithful)

- `x = e;` (`SAssign` — uniform correlation):
  - Evaluate `e` and bind `x` directly to its value **without** emitting `vdist.instance` (`S_Assign`), whether `e` is a bare variable, `0..4`, `dist(e')`, a computed expression, or a vector. Thus `b = a;` and `b = a + 0;` retain correlation identically, and extracting temporaries (`t = a + 1; return t + a;` vs. `return (a + 1) + a;`) is referentially transparent.
- `dist(e)` (`EDistIndep` — explicit re-preparation):
  - Evaluate `e` (type `!vdist.dist<!vdist.real>`) and emit `vdist.instance %val : !vdist.dist<!vdist.real> -> !vdist.dist<!vdist.real>` (`E_Dist_Indep`). Vector independent components are written explicitly with `dist(e_j)` inside `[e_1, ..., e_k]`.
- `x += e;` / `x -= e;` / `x *= e;` / `x /= e;` (`SUpdate`):
  - Load `x`, compute `op`, store back to `x` — **no `vdist.instance`** (matches `S_Update` in `BigStep.thy`).
- `e;` (`SExpr`):
  - Evaluate `e` without binding a variable (dead allocations/ops remain in `MLIR_pre` and may be removed by DCE in `MLIR_post` via `F2_ext_out_law`).
- `return e;` (`PReturn`):
  - Scalar expression `e` returned via `vdist.return` (no `vdist.instance`).

### Numeric Literal Representation & Native Parsing Trade-off

- **Decision:** Keep exact `Fraction(str(text))` conversion in Python (`elaborate.py`) emitting reduced integer pairs `#vdist.rat<num, den>` in MLIR and `(rat num den)` in S-expressions. Stock MLIR has no built-in exact rational or unbounded real attribute, and `#vdist.rat` also represents folded non-terminating rationals (e.g., `1 / 3 -> #vdist.rat<1, 3>`) without IEEE-754 rounding.
- **TCB note:** `Fraction(str(text))` sits in the thin frontend TCB alongside Lark and `xDSL` because both `MLIR_pre` emission and `<ast-prog>` serialisation share `parse()`. Removing it from the TCB would require passing raw numeric lexemes to Isabelle/SML (`(real_lit "<text>")`) and verifying decimal/scientific-to-`rat` conversion inside Isabelle (`DistIR.thy`).
- **What native MLIR literal parsing would require:** Passing numeric lexemes directly to MLIR's `AsmParser` without Python conversion requires committing the pre-circuit IR to stock fixed-width integer (`i32`/`i64` via `APInt`) or IEEE float (`f32`/`f64` via `APFloat`) attributes, plus:
  1. Minor syntax normalisation for `.5` / `1.` (MLIR `FloatAttr` expects digits on both sides of `.`),
  2. Scaling/quantisation (or a custom attribute) if **fixed-point** quantum arithmetic is used, since stock MLIR has no built-in fixed-point literal attribute, and
  3. Updating the formal Isabelle semantics (`SemanticDomains.thy`/`BigStep.thy`) and validator (`Validator.thy`/`cli_main.sml`) to model fixed-width wrapping/rounding directly (currently deferred to `S3` circuit lowering).

---

## 2. `Value-dist` MLIR Dialect (`vdist`)

- **Dialect name:** `vdist`
- **C++ namespace:** `::spec_compiler::vdist`
- **Module wrapper:**
  ```mlir
  module {
    func.func @main() -> <T_scalar> {
      ...
      vdist.return %res : <T_scalar>
    }
  }
  ```

### Types (all implement `MemRefElementTypeInterface`)
- `!vdist.real` — exact unbounded mathematical real with value-local failure `real_err` (`real option`).
- `!vdist.dist<!vdist.real>` — random variable over `real_err`.
- `!vdist.vec<T0, T1, ...>` — non-empty heterogeneous vector of scalar types (`!vdist.real` or `!vdist.dist<!vdist.real>`).

### Attributes
- `#vdist.rat<num, den>` — exact rational with `int64_t num`, `int64_t den > 0`, reduced (`gcd(|num|, den) == 1`; zero is `#vdist.rat<0, 1>`).

### Operations
1. `vdist.const #vdist.rat<num, den> : !vdist.real`
   - Traits: `[Pure, ConstantLike]`
2. `vdist.dist "law_name" : !vdist.dist<!vdist.real>`
   - Traits/Effects: `Res<..., [MemAlloc]>` (NOT `Pure`, so CSE never merges two independent distributions, while DCE can remove unused ones).
3. `vdist.add %lhs, %rhs : T1, T2 -> T3`
   - Traits: `[Pure]`. Scalar+scalar or vec+vec (same length).
   - Stage 1 folder: folds **only** two `vdist.const` operands. No algebraic rewrites in Stage 1.
4. `vdist.sub %lhs, %rhs : T1, T2 -> T3`
   - Traits: `[Pure]`. Scalar-scalar or vec-vec (same length).
   - Stage 1 folder: folds **only** two `vdist.const` operands.
5. `vdist.mul %lhs, %rhs : T1, T2 -> T3`
   - Traits: `[Pure]`. Scalar*scalar, vec*scalar, or scalar*vec.
   - Stage 1 folder: folds **only** two `vdist.const` operands.
6. `vdist.div %lhs, %rhs : T1, T2 -> T3`
   - Traits: `[Pure]`. Scalar/scalar or vec/scalar.
   - Stage 1 folder: folds **only** two `vdist.const` operands when `rhs != 0`. **Never** folds division by zero.
7. `vdist.dot %lhs, %rhs : !vdist.vec<...>, !vdist.vec<...> -> T_scalar`
   - Traits: `[Pure]`. Inner product of two equal-length vectors (`T_scalar` is `!vdist.real` if all elements of both vectors are `!vdist.real`, else `!vdist.dist<!vdist.real>`).
8. `vdist.vec (%e0, %e1, ...) : (T0, T1, ...) -> !vdist.vec<T0, T1, ...>`
   - Traits: `[Pure]`. Non-empty tuple of scalar values.
9. `vdist.extract %v[idx] : !vdist.vec<...> -> T_i`
   - Traits: `[Pure]`. `I64Attr:$index` (`0 <= idx < len`).
10. `vdist.instance %x : !vdist.dist<!vdist.real> -> !vdist.dist<!vdist.real>`
    - Traits/Effects: `Res<..., [MemAlloc]>`. Emitted iff elaborating `dist(e)` (`EDistIndep e`).
    - Resolved by `--resolve-vdist-instances` via history replay: clones the backward pure-op RV DAG of `%x` over **fresh** leaf `vdist.dist` allocations (processing in topological order so nested `vdist.instance` inputs are already resolved).
11. `vdist.return %x : T_scalar`
    - Traits: `[Pure, HasParent<"::mlir::func::FuncOp">, ReturnLike, Terminator]`.

### Memory Slots (`MLIR_pre`) & Pass Spine
- **Variable slots in `MLIR_pre`:** Elaboration emits plain `memref.alloca() : memref<T>` + `memref.store` + `memref.load` (promoted cleanly by stock `--mem2reg`). If a variable is rebound to a different MLIR type (e.g. `x = dist(u); x = 5;`), elaboration allocates a new `memref.alloca` slot for the new type and updates the variable's slot mapping.
- **Stage 1 Zero-Rewrite Spine** (all passes independently switchable):
  1. `--mem2reg` (stock)
  2. `--sccp` (stock)
  3. `--cse` (stock)
  4. `--canonicalize` (stock)
  5. `--resolve-vdist-instances` (custom `Value-dist`)
- **Stage 3 Proven Algebraic Rewrites** (switchable `--vdist-rewrites`):
  - Only Isabelle-proved `strict_op`-sound rules:
    1. `x + 0 -> x` and `0 + x -> x`
    2. `x - 0 -> x`
    3. `(x ± c1) ± c2 -> x ± (c1 ± c2)` for constant `#vdist.rat` `c1, c2`
  - Explicitly **forbidden**: `0 * x -> 0` and `x - x -> 0` (they erase `↯` / `None`).

---

## 3. Canonical S-Expression Schema (`validate.py` <-> `DistIR.thy` / `cli_main.sml`)

All string atoms (`<str>`) use double-quoted ASCII with `\"` and `\\` escapes. All keywords/tags/integers are unquoted atoms. Lists are parenthesised `(...)`.

### Top-Level Input
```sexpr
(certify <ast-prog> <ir-pre> <ir-post>)
```

### Exact Rational
```sexpr
(rat <signed-int> <pos-int>)
```
Examples: `5` -> `(rat 5 1)`, `-1.5` -> `(rat -3 2)`.

### `<ast-prog>`
```sexpr
(prog (<stmt> ...) <expr>)

<stmt>  ::= (assign "<vname>" <expr>)
          | (update "<vname>" <binop> <expr>)
          | (expr <expr>)

<binop> ::= add | sub | mul | div

<expr>  ::= (real (rat <signed-int> <pos-int>))
          | (var "<vname>")
          | (dist "<law_name>")
          | (indep <expr>)
          | (op <binop> <expr> <expr>)
          | (vec (<expr> ...))
```

### `<ir-prog>`
```sexpr
(ir (<ir-op> ...) (return "<ssa>" <ty>))

<ty>    ::= real
          | dist
          | (vec (<ty> ...))

<ir-op> ::= (alloca "<ssa>" <ty>)
          | (store "<ssa-val>" "<ssa-slot>")
          | (load "<ssa>" "<ssa-slot>" <ty>)
          | (const "<ssa>" (rat <signed-int> <pos-int>))
          | (dist "<ssa>" "<law_name>")
          | (op "<ssa>" <binop> "<ssa-lhs>" "<ssa-rhs>" <ty>)
          | (dot "<ssa>" "<ssa-lhs>" "<ssa-rhs>" <ty>)
          | (vec "<ssa>" ("<ssa-e0>" ...) <ty>)
          | (extract "<ssa>" "<ssa-v>" <nat-idx> <ty>)
          | (instance "<ssa>" "<ssa-in>")
```

### Certifier CLI Contract (`code/build/experiment_spec_compiler/spec-validator`)
- Reads one `(certify ...)` S-expression from `stdin` (or from file path `argv[1]`).
- Exit code `0` and stdout `CERTIFIED` when `check_prog_eq ast ir_pre ir_post` holds.
- Exit code `1` and stdout `REJECTED: <reason>` when certification fails.
- Exit code `2` and stderr/stdout `PARSE_ERROR: <reason>` on malformed S-expression input.

---

## 4. Exact Toolchain & Build Commands

- **Isabelle2026 binary:**
  - `${ISABELLE:-/home/student.unimelb.edu.au/ckavadias/opt/Isabelle2026/bin/isabelle}`
  - Baseline session build:
    `"$ISABELLE" build -D code/formalisation/isabelle/big_step_rv_semantics`
  - Validator session build:
    `"$ISABELLE" build -D code/formalisation/isabelle/spec_compiler_validator`
- **Bundled Poly/ML (`polyc`) build:**
  - Located under Isabelle2026 (`contrib/polyml-5.9.2-6/x86_64-linux/polyc` on Linux x86_64).
  - `code/formalisation/isabelle/spec_compiler_validator/build_validator.sh` compiles exported `spec_validator.sml` + `cli_main.sml` with `polyc` into `code/build/experiment_spec_compiler/spec-validator`.
- **C++ MLIR toolchain (`code/experiment_spec_compiler/cpp/build.sh`):**
  - Portable Linux/macOS prefix detection: uses `${LLVM_PREFIX:-}` if set; else `/usr/lib/llvm-19` (verified on this Ubuntu 22.04 host: `clang-19`, `clang++-19`, `cmake` 3.22.1, `ninja` 1.10.1, `MLIRConfig.cmake`, `mlir-tblgen`), else `/usr/lib/llvm-20`, else `/opt/homebrew/opt/llvm`.
  - Links **only** against LLVM/MLIR (`MLIRRegisterAllDialects`, `MLIRFuncDialect`, `MLIRMemRefDialect`, etc.) — **zero MQT Core dependency**.
  - Output binary: `code/build/experiment_spec_compiler/spec-compiler-opt`.
- **Python environment:**
  - `code/.venv/bin/python` (Python 3.12.16 managed by `uv`, containing `lark==1.3.1`, `qiskit==2.6.3`, `xdsl==0.78.0`).
  - Run tests from `code/`: `. ./env.sh && .venv/bin/python -m unittest discover -s experiment_spec_compiler/tests -t experiment_spec_compiler` and `./test.sh` (including `helper/tests/test_layering.py`).

---

## 5. Verification Corpus & Gate Fixtures

### Positive Corpus (9 fixtures — must certify `CERTIFIED` with rewrites OFF and ON)
1. Pure real arithmetic & constant folding: `x = 2 + 3; return x * 4;`
2. Independent distributions: `a = 0..4; b = 0..4; return a - b;`
3. Sharing via bare-name assignment: `a = 0..4; b = a; return a - b;`
4. Correlated assignment vs. explicit re-preparation: `a = 0..4; b = a + 1; return b - a;` (correlated, 1 `vdist.dist`, 0 `vdist.instance`) and `a = 0..4; b = dist(a + 1); return b - a;` (independent, `vdist.instance` resolved to 2 `vdist.dist`).
5. Explicit identity re-preparation vs. correlated `a + 0`: `a = 0..4; b = a + 0; return b - a;` (correlated, 1 `vdist.dist`) and `a = 0..4; b = dist(a + 0); return b - a;` (keeps `vdist.instance` in `MLIR_pre`, resolves to 2 independent `vdist.dist` in `MLIR_post` even when `x + 0 -> x` is enabled!).
6. Updates retaining correlation: `a = 0..4; b = a; a += 1; return a - b;` (plus coverage for `-=`, `*=`, `/=`)
7. Vectors: literal `[a, 2]`, elementwise `+`/`-`, scalar `*`/`/`, dot product `[a, 1] * [b, 2]`, explicit componentwise re-preparation `v = [dist(a + 1), a];` and correlated `w = v + [1, 2];`
8. Value-local failure `↯`: `return 1 / 0;`, `a = 0..4; return 1 / a;`, and unused failure dropped by DCE `z = 1 / 0; return 5;`
9. Dead code & variable shadowing/reassignment: `x = 0..4; x = 5; return x;`

### Adversarial Negative Corpus (Wave 2 — must all return `REJECTED`)
1. Broken independence (bogus CSE): merge two `vdist.dist` ops into one shared SSA value.
2. Dropped explicit re-preparation & spurious re-preparation:
   - `2a`: remove `vdist.instance` on `b = dist(a + 0)` (making independent `b` share `a`'s instance).
   - `2b`: insert spurious independent `vdist.dist` on correlated `b = a + 1` (breaking uniform `SAssign` correlation).
3. Wrong operand order: swap operands of `vdist.sub` or `vdist.div`.
4. Corrupted constant: change constant `1` to `2` in `MLIR_post`.
5. Wrong return value: return a different live SSA value.

### `↯`-Erasing Negative Corpus (Wave 3 — must all return `REJECTED`)
1. `0 * (1 / a) -> 0` seeded in `MLIR_post`.
2. `(1 / a) - (1 / a) -> 0` seeded in `MLIR_post`.

### Extension Hooks Documented (Not Implemented — Hard Stop Gate)
- `S1` (small-step `M1–M5`), `S2` (conditionals/loops), `S3` (circuit lowering), `S4` (universal `2A+` elaboration proof) are documented as extension hooks in `Validator.thy` and this contract, and remain **unimplemented**.
