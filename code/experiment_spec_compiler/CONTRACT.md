# Experiment Contract: `experiment_spec_compiler`

This document specifies the architecture, TCB, and interfaces for `experiment_spec_compiler` on branch `con-spec-compiler-experiment`.

---

## 0. Scope & Non-Leakage Rules

- **In scope (Stages 0–4 + Stretch Goals S2, S3 & S4):** Surface grammar of `Syntax.thy` (`SourceSyntax.thy`), `Value-dist` (`vdist`) generic MLIR dialect (`MLIRSyntax.thy`), Isabelle computational elaborator (`Elaborate.thy`), universal `∀p` compiler proofs (`ElaborateProofs.thy`, `ResolveInstances.thy`, `ResolveInstancesProofs.thy`), zero-rewrite and Stage 3/4 proven algebraic rewrite spines (`mem2reg`, `sccp`, `vdist-rewrites`, `cse`, `canonicalize`, `resolve-vdist-instances`), compositional `vdist` validator (`Validator.thy`), `S2` finite-width `Value-reg` (`vreg`) generic MLIR dialect and passes (`Scalarize.cpp`, `LowerToReg.cpp`, `ScheduleRelease.cpp`, `AssignQubits.cpp`), `S2` Isabelle formalisation and bidirectional codec (`RegIR.thy`, `RegSyntax.thy`, `RegSyntaxProofs.thy`, `SymEvalReg.thy`, `RegValidator.thy`), `S4` straight-line OpenQASM 2.0 circuit emission, Born-rule equivalence proofs, and bidirectional codec (`CircuitIR.thy`, `CircuitLowering.thy`, `CircuitLoweringProofs.thy`, `CircuitSyntax.thy`, `CircuitSyntaxProofs.thy`), pluggable Python Pass 1 circuit backend (`circuit_eval.py`: `PyZX` + `Qiskit`, `trusted_in_coq=False`, with Pass 2 `VOQCBackend` seam stub), and unified Poly/ML CLI (`Export.thy` + `cli_main.sml` -> `spec-validator`). See [AGENTS.md](AGENTS.md) for local coding and verification standards.
- **Deferred Stretch Goals (Not Implemented — DO NOT IMPLEMENT HERE):**
  - `S1`: Small-step continuation machine (`M1–M7`) over the straight-line Model B grammar (optional / decoupled).
  - Pass 2 `VOQC` backend (Coq-verified cross-framework comparison over the same OpenQASM 2.0 seam; stubbed in `circuit_eval.py` without `opam`/OCaml/Coq setup).
- **Out of scope (absent from formal Model B `Syntax.thy`; split to separate experiment):**
  - Booleans, comparisons, conditionals (`scf.if` / `vdist.select`), loops of any kind (`scf.for`, `scf.while`), or recursion.
- **Zero bias leakage from `experiment_existing_ir`:**
  - Never import from `experiment_existing_ir` (`code/helper/tests/test_layering.py` enforces this).
  - Never introduce `i32` / fixed-width integer lock-in, rank-0 `memref<!dist>` reference cells, `dist.is_single`, `DROP` assertions, or `add_assign` consumption checks.
- **Zero Lark / Python `Fraction` / `xDSL` / S-expressions:**
  - All surface parsing, exact rational literal parsing, elaboration, generic MLIR parsing/printing, and certification run directly in Isabelle/HOL (`Spec_Compiler_Validator`, compiled via Poly/ML `spec-validator`).
  - Python (`experiment_spec_compiler`) is a thin orchestration wrapper invoking `spec-validator` and `spec-compiler-opt --mlir-print-op-generic`.

---

## 1. Surface Syntax (`SourceSyntax.thy` & `Elaborate.thy`)

The frontend reads raw `v3` source directly in Isabelle/HOL (`SourceSyntax.parse_src` / `SourceSyntaxProofs.parse_print_src_roundtrip`):

```text
start          ::= stmt* return_stmt
stmt           ::= ident "=" expr ";"                               -> ASAssign
                 | ident ("+=" | "-=" | "*=" | "/=") expr ";"       -> ASUpdate
                 | expr ";"                                         -> ASExpr
return_stmt    ::= "return" expr ";"                                -> PReturn
expr           ::= sum
sum            ::= product (("+" | "-") product)*
product        ::= atom (("*" | "/") atom)*
atom           ::= number                                           -> AEReal
                 | range                                            -> AEDist "<start>..<stop>"
                 | "<" expr ">"                                     -> AEDistIndep expr
                 | "[" expr ("," expr)* "]"                         -> AEVec (non-empty)
                 | ident                                            -> AEVar
                 | "(" expr ")"
number         ::= ["-"] literal
```

- **Lexical & distribution rules (`SourceSyntax.thy`):**
  - `ident`: `[a-zA-Z_][a-zA-Z0-9_]*`, excluding reserved keyword `return` (`dist` is an ordinary identifier).
  - `number`: optional `-` immediately followed by standard decimal/scientific literal (`0`, `42`, `1.5`, `.5`, `1.`, `1e-3`, `2.5E+2`, `-3.25`, etc.), converted directly in Isabelle via `parse_num_lit` to exact `Rat.Fract` without IEEE-754 float conversion. General unary `-` on non-literals (`-a`, `-(1 + 2)`, `-[1, 2]`) is rejected to match `Syntax.thy` directly (write `0 - a` or `-1 * v` instead).
  - `range`: `<int> ".." <int>` with optional whitespace around `..` (higher lexer priority than numeric literals/`-` so `0..4` does not lex as `0.` and `-2..3` lexes cleanly), requiring `start < stop`; invalid ranges such as `3..3`, `4..0`, or non-integer bounds `0..1.5` fail parsing. Maps to `AEDist "<start>..<stop>"` (`TScalar TDist`).
  - `<expr>`: unconditionally parses as `AEDistIndep expr`, type-checked under `T_Dist_Indep` (`expr` must have type `TScalar TDist`, returning `TScalar TDist`). Wrapping arithmetic `sum` inside `<...>` keeps future extended-language `<`/`>` comparisons (`a < b`, `<a> > 2`, `a < <b>`) unambiguous LL(1) as long as `<<`/`>>` bitshifts are not introduced.
  - Operator precedence: `*`, `/` (left-assoc) > `+`, `-` (left-assoc).
  - Whitespace (` `, `\t`, `\n`, `\r`) and `//` line comments are ignored.
  - **Reject anything outside `Syntax.thy` / `SourceSyntax.thy`** (no unary `-expr`, `if`, `for`, `while`, `function`, `?=`, `~=`, comparisons, booleans, or empty vectors `[]`).
- **Symbolic distributions:** `start..stop` (`AEDist "<start>..<stop>"`) names an abstract real probability law interpreted uniformly in any valid `law_env :: string => real measure` satisfying `∀k. is_real_law (law_env k)`.

### Elaboration Correlation & Explicit Re-preparation Semantics (`Elaborate.thy`, `BigStep.thy` faithful)

- `x = e;` (`ASAssign` — uniform correlation):
  - Evaluate `e` and store to `x`'s `memref.alloca` slot **without** emitting `vdist.instance` (`S_Assign`), whether `e` is a bare variable, `0..4`, `<e'>`, a computed expression, or a vector. If `x` changes type on reassignment, a fresh `memref.alloca` slot is allocated.
- `<e>` (`AEDistIndep` — explicit re-preparation):
  - Evaluate `e` (type `!vdist.dist<!vdist.real>`) and emit `vdist.instance` (`E_Dist_Indep`).
- `x += e;` / `x -= e;` / `x *= e;` / `x /= e;` (`ASUpdate`):
  - Load `x`, compute `op` (`*=` and `/=` require scalar `rhs`), store back to `x` — **no `vdist.instance`** (`S_Update`).
- `e;` (`ASExpr`):
  - Evaluate `e` without binding a variable (`S_Expr`).
- `return e;` (`PReturn`):
  - Scalar expression `e` returned via `vdist.return` (no `vdist.instance`).
- **TCB boundary:** `Elaborate.thy` is untrusted/computational (`elaborate_ast`); every run's `(src, MLIR_pre, MLIR_post)` triple is independently certified by `Validator.check_prog_eq_result` via `spec-validator --certify`.

---

## 2. `Value-dist` Generic MLIR Dialect (`vdist` / `MLIRSyntax.thy`)

- **Dialect name:** `vdist`
- **C++ namespace:** `::spec_compiler::vdist`
- **Wire format:** Generic MLIR (`"builtin.module"() ({ "func.func"() <{function_type = () -> <T_scalar>, sym_name = "main"}> ({ ... "vdist.return"(%res) : (<T_scalar>) -> () }) : () -> () }) : () -> ()`), produced by `MLIRSyntax.print_mlir` (`spec-validator --compile-pre`) and `spec-compiler-opt --mlir-print-op-generic`, and parsed/printed round-trip cleanly by `MLIRSyntax.parse_mlir` (`MLIRSyntaxProofs.parse_print_mlir_roundtrip`).

### Types (all implement `MemRefElementTypeInterface`)
- `!vdist.real` — exact unbounded mathematical real with value-local failure `real_err` (`real option`).
- `!vdist.dist<!vdist.real>` — random variable over `real_err`.
- `!vdist.vec<T0, T1, ...>` — non-empty heterogeneous vector of scalar types (`!vdist.real` or `!vdist.dist<!vdist.real>`).

### Attributes
- `#vdist.rat<num, den>` — exact rational with `int64_t num`, `int64_t den > 0`, reduced (`gcd(|num|, den) == 1`; zero is `#vdist.rat<0, 1>`).

### Operations (Generic MLIR Form)
1. `"vdist.const"() <{value = #vdist.rat<num, den>}> : () -> !vdist.real` (`[Pure, ConstantLike]`)
2. `"vdist.dist"() <{law = "law_name"}> : () -> !vdist.dist<!vdist.real>` (`Res<..., [MemAlloc]>`)
3. `"vdist.add"(%lhs, %rhs) : (T1, T2) -> T3` (`[Pure, Commutative]`, folds only two `vdist.const` operands)
4. `"vdist.sub"(%lhs, %rhs) : (T1, T2) -> T3` (`[Pure]`, folds only two `vdist.const` operands)
5. `"vdist.mul"(%lhs, %rhs) : (T1, T2) -> T3` (`[Pure, Commutative]`, folds only two `vdist.const` operands)
6. `"vdist.div"(%lhs, %rhs) : (T1, T2) -> T3` (`[Pure]`, folds only two `vdist.const` operands when `rhs != 0`)
7. `"vdist.dot"(%lhs, %rhs) : (!vdist.vec<...>, !vdist.vec<...>) -> T_scalar` (`[Pure]`)
8. `"vdist.vec"(%e0, %e1, ...) : (T0, T1, ...) -> !vdist.vec<T0, T1, ...>` (`[Pure]`)
9. `"vdist.extract"(%v) <{index = idx : i64}> : (!vdist.vec<...>) -> T_i` (`[Pure]`)
10. `"vdist.instance"(%x) : (!vdist.dist<!vdist.real>) -> !vdist.dist<!vdist.real>` (`Res<..., [MemAlloc]>`, resolved by `--resolve-vdist-instances`)
11. `"vdist.return"(%x) : (T_scalar) -> ()` (`[Pure, HasParent<"::mlir::func::FuncOp">, ReturnLike, Terminator]`)
Plus `"memref.alloca"() <{operandSegmentSizes = array<i32: 0, 0>}> : () -> memref<T>`, `"memref.store"(%val, %slot) : (T, memref<T>) -> ()`, and `"memref.load"(%slot) : (memref<T>) -> T` in `MLIR_pre`.

### Pass Spine (`spec-compiler-opt --mlir-print-op-generic`)
- **Stage 1 Zero-Rewrite Spine** (all passes independently switchable):
  1. `--mem2reg` (stock + rank-0 vdist promotion)
  2. `--sccp` (stock)
  3. `--cse` (stock)
  4. `--canonicalize` (stock)
  5. `--resolve-vdist-instances` (custom `Value-dist`)
- **Stage 3/4 Proven Algebraic Rewrites & Traits** (switchable `--vdist-rewrites` + `Commutative` stock canonicalize/CSE):
  - Only Isabelle-proved `strict_op`-sound rules:
    1. Additive identities: `x + 0 -> x`, `0 + x -> x`, `x - 0 -> x`
    2. Additive combining: `(x ± c1) ± c2 -> x ± (c1 ± c2)` for constant `#vdist.rat` `c1, c2`
    3. Multiplicative identities: `x * 1 -> x`, `1 * x -> x`, `x / 1 -> x` (scalar & compatible vectors)
    4. Multiplicative combining: `(x * c1) * c2 -> x * (c1 * c2)` for `#vdist.rat` `c1, c2` (overflow-guarded, retaining strict `x * 0` if `c1 * c2 == 0`)
    5. `Commutative` trait on `vdist.add` and `vdist.mul` (stock `--canonicalize` / `--cse`, matched by commutative backtracking `SymMatch.match_pairs`)
  - Explicitly **forbidden**: `0 * x -> 0`, `x * 0 -> 0`, and `x - x -> 0` (they erase `↯` / `None`).

---

## 3. Raw-Text Validator CLI Contract (`spec-validator`)

`code/build/experiment_spec_compiler/spec-validator` is compiled from Isabelle/HOL (`Spec_Compiler_Validator.Export` + `cli_main.sml`) via `polyc` and accepts raw source / generic-MLIR files (`-` for stdin):

- `spec-validator --compile-pre <src-file>`:
  - Exit `0`, stdout: canonical generic `MLIR_pre` (`parse_src` -> `elaborate_ast` -> `print_mlir`).
  - Exit `2`, stdout: `PARSE_ERROR: <reason>` or `ELABORATE_ERROR: <reason>`.
- `spec-validator --certify <src-file> <pre-mlir-file> <post-mlir-file>`:
  - Exit `0`, stdout: `CERTIFIED` when `parse_src`, `parse_mlir` (on pre and post), and `check_prog_eq_result` all succeed.
  - Exit `1`, stdout: `REJECTED: <reason>` when certification fails.
  - Exit `2`, stdout: `PARSE_ERROR: <reason>` on malformed source, malformed generic MLIR, or bad arguments/files.
- `spec-validator --roundtrip-mlir <mlir-file>`:
  - Exit `0`, stdout: canonical generic MLIR (`parse_mlir` -> `print_mlir`).
  - Exit `2`, stdout: `PARSE_ERROR: <reason>`.
- `spec-validator --roundtrip-src <src-file>`:
  - Exit `0`, stdout: canonical `v3` source (`parse_src` -> `print_src`).
  - Exit `2`, stdout: `PARSE_ERROR: <reason>`.
- `spec-validator --certify-reg <src-file> <pre-mlir-file> <post-mlir-file> <reg-mlir-file>`:
  - Exit `0`, stdout: `CERTIFIED` when `parse_src`, `parse_mlir` (on pre and post), `parse_reg_mlir` (on reg), and `RegValidator.check_reg_prog_eq_result` all succeed (guaranteeing no signed `w`-bit wraparound, disjoint physical qubit pool indices, and reversibility-checked `vreg.release`).
  - Exit `1`, stdout: `REJECTED: <reason>` when certification fails.
  - Exit `2`, stdout: `PARSE_ERROR: <reason>` on malformed inputs or bad arguments/files.
- `spec-validator --roundtrip-reg <reg-file>`:
  - Exit `0`, stdout: canonical generic `vreg` MLIR (`parse_reg_mlir` -> `print_reg_mlir`).
  - Exit `2`, stdout: `PARSE_ERROR: <reason>`.
- `spec-validator --resolve-instances-verified <mlir-file>`:
  - Exit `0`, stdout: canonical generic `vdist` MLIR after universally verified `ResolveInstances.resolve_ir_instances`.
  - Exit `2`, stdout: `PARSE_ERROR: <reason>` or `ELABORATE_ERROR: <reason>`.
- `spec-validator --emit-circuit <reg-file>`:
  - Exit `0`, stdout: canonical OpenQASM 2.0 `Circuit_0` (`parse_reg_mlir` -> `lower_reg_to_circ` -> `print_circ`, power-of-two uniform ranges, zero `cp` gates).
  - Exit `2`, stdout: `PARSE_ERROR: <reason>` or `ELABORATE_ERROR: <reason>`.
- `spec-validator --roundtrip-circuit <qasm-file>`:
  - Exit `0`, stdout: canonical OpenQASM 2.0 (`parse_circ` -> `print_circ`, `CircuitSyntaxProofs.parse_print_circ_roundtrip`).
  - Exit `2`, stdout: `PARSE_ERROR: <reason>`.
- `spec-validator --certify-circuit <src-file> <pre-mlir-file> <post-mlir-file> <reg-mlir-file> <qasm-file>`:
  - Exit `0`, stdout: `CERTIFIED` when `certify_reg_raw_text` succeeds, `parse_circ` parses `<qasm-file>`, `lower_reg_to_circ` reproduces the exact circuit, and `wf_circ_prog` holds (`CLI.certify_circuit_raw_text_sound`: under `wf_uniform_pow2_law_env L`, `circ_out_law cp = mu` equals the source program's Born-rule marginal distribution).
  - Exit `1`, stdout: `REJECTED: <reason>` when certification fails.
  - Exit `2`, stdout: `PARSE_ERROR: <reason>` on malformed inputs or bad arguments/files.

---

## 2B. `Value-reg` Generic MLIR Dialect (`vreg` / `RegSyntax.thy`)

Implemented for Stretch Goal `S2` (strict ASCII alphabetical attribute dictionary order inside `"func.func"() <{function_type = () -> (), sym_name = "main"}> ({ ... }) : () -> ()`):
1. `"vreg.pool"() <{qubits = P : i64}> : () -> ()`
2. `"vreg.prep_const"() <{qubits = array<i64: ...>, reg = R : i64, value = V : i64, width = W : i64}> : () -> ()`
3. `"vreg.prep_dist"() <{qubits = array<i64: ...>, reg = R : i64, start = LO : i64, stop = HI : i64, width = W : i64}> : () -> ()`
4. `"vreg.add"` / `"vreg.sub"` / `"vreg.mul"` `() <{dst = D : i64, lhs = L : i64, qubits = array<i64: ...>, rhs = R : i64, width = W : i64}> : () -> ()`
5. `"vreg.add_inplace"` / `"vreg.sub_inplace"` `() <{amount = A : i64, target = T : i64, width = W : i64}> : () -> ()` (`target != amount`)
6. `"vreg.add_const_inplace"` / `"vreg.sub_const_inplace"` `() <{amount = C : i64, target = T : i64, width = W : i64}> : () -> ()`
7. `"vreg.release"() <{reg = R : i64}> : () -> ()`
8. `"vreg.return"() <{reg = R : i64}> : () -> ()`

Pass pipeline (`spec-compiler-opt --pass-pipeline=... --mlir-print-op-generic`): `--vdist-scalarize`, `--vdist-to-vreg`, `--vreg-schedule-release{strategy=lazy|eager budget=N}`, `--vreg-assign-qubits{budget=N}`.

---

## 2C. OpenQASM 2.0 Gate-Level Circuit Subset (`CircuitIR.thy` / `CircuitSyntax.thy`)

Implemented for Stretch Goal `S4` (exact `qelib1.inc`-native subset, zero `cp` gates, unconditional round-trip `parse_circ (print_circ cp) = Some cp`):
- Header: `OPENQASM 2.0;` + `include "qelib1.inc";`
- Declarations: `qreg q[<P>];` + `creg result[<W>];`
- Gates: `x`, `z`, `h`, `s`, `sdg`, `t`, `tdg`, `cx`, `ch`, `ccx`, `ry(num/den)`, `rz(num/den)` (exact positive-denominator rational angles).
- Measurements: strict sequential `measure q[m_i] -> result[i];` for `i = 0 .. W-1` (`cp_measured`).
- Lowering scope (`lower_reg_to_circ`): exact `HOL-Probability` equivalence for power-of-two uniform ranges (`stop - start = 2^k`), Cuccaro ripple-carry addition & shift-and-add multiplication over `{x, cx, ccx}`, and exact inverse `U_r†` on `vreg.release`. Non-power-of-two `vreg.prep_dist` returns `Inl` cleanly rather than approximating irrational angles.

---

## 4. Exact Toolchain & Build Commands

- **Isabelle2026 binary:**
  - `${ISABELLE:-/home/student.unimelb.edu.au/ckavadias/opt/Isabelle2026/bin/isabelle}`
  - Validator session build (`Spec_Compiler_Validator`, bounded):
    `ML_OPTIONS="--minheap 500 --maxheap 8192 --enablegcsharing" ISABELLE_TOOL_JAVA_OPTIONS="-Djava.awt.headless=true -Xms512m -Xmx2048m" "$ISABELLE" build -v -j 1 -o threads=4 -o timeout=240 -d code/formalisation/isabelle/big_step_rv_semantics -D code/experiment_spec_compiler/isabelle`
- **Bundled Poly/ML (`polyc`) build:**
  - `bash code/experiment_spec_compiler/isabelle/build_validator.sh` builds `code/build/experiment_spec_compiler/spec-validator`.
- **C++ MLIR toolchain (`code/experiment_spec_compiler/cpp/build.sh`):**
  - Portable Linux/macOS prefix detection (`/usr/lib/llvm-19`, `/usr/lib/llvm-20`, `/opt/homebrew/opt/llvm`), bounded Ninja (`-j "${NINJA_JOBS:-4}"`).
  - Output binary: `code/build/experiment_spec_compiler/spec-compiler-opt`.
- **Python thin runner (`code/experiment_spec_compiler/python/experiment_spec_compiler/`):**
  - Modules: `__init__.py`, `validator.py`, `pipeline.py`, `cli.py`.
  - Zero `lark`, `xdsl`, `Fraction`, or S-expression dependencies.
  - Run tests from `code/`: `. ./env.sh && .venv/bin/python -m unittest discover -v -s experiment_spec_compiler/tests -t experiment_spec_compiler`.

---

## 5. Verification Corpus & Gate Fixtures

### Positive Corpus (9 categories (23 fixtures) — must certify `CERTIFIED` with rewrites OFF and ON)
1. Pure real arithmetic & constant folding: `x = 2 + 3; return x * 4;`
2. Independent distributions: `a = 0..4; b = 0..4; return a - b;`
3. Sharing via bare-name assignment: `a = 0..4; b = a; return a - b;`
4. Correlated assignment vs. explicit re-preparation: `a = 0..4; b = a + 1; return b - a;` and `a = 0..4; b = <a + 1>; return b - a;`
5. Explicit identity re-preparation vs. correlated `a + 0`: `a = 0..4; b = a + 0; return b - a;` and `a = 0..4; b = <a + 0>; return b - a;`
6. Updates retaining correlation: `a = 0..4; b = a; a += 1; return a - b;` (plus coverage for `-=`, `*=`, `/=`)
7. Vectors: literal `[a, 2]`, elementwise `+`/`-`, scalar `*`/`/`, dot product `[a, 1] * [b, 2]`, explicit componentwise re-preparation `v = [<a + 1>, a];` and correlated `w = v + [1, 2];`
8. Value-local failure `↯`: `return 1 / 0;`, `a = 0..4; return 1 / a;`, and unused failure dropped by DCE `z = 1 / 0; return 5;`
9. Dead code & variable shadowing/reassignment: `x = 0..4; x = 5; return x;`

### Adversarial Negative Corpus (must all return `REJECTED`)
1. Broken independence (bogus CSE): merge two `vdist.dist` ops into one shared SSA value.
2. Dropped explicit re-preparation (`b = <a + 0>`) & spurious re-preparation (`b = a + 1`).
3. Wrong operand order: swap operands of `vdist.sub` or `vdist.div`.
4. Corrupted constant: change `#vdist.rat<1, 1>` to `#vdist.rat<2, 1>` in `MLIR_post`.
5. Wrong return value: return a different live SSA value.

### `↯`-Erasing Negative Corpus (must all return `REJECTED`)
1. `0 * (1 / a) -> 0` seeded in `MLIR_post`.
2. `(1 / a) - (1 / a) -> 0` seeded in `MLIR_post`.

### Remaining Extension Hooks Documented (Not Implemented)
- `S1` (optional small-step `M1–M7` on straight-line spec) and Pass 2 `VOQC` cross-framework backend comparison remain **unimplemented**. Booleans, comparisons, conditionals, and loops of any kind are outside the formal Model B spec and split out to a separate extended-language experiment.
