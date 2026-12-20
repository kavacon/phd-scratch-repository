# Working in `code/experiment_spec_compiler/`

Experiment-local coding, architecture, and verification standards for `experiment_spec_compiler`. Complements [code/AGENTS.md](../AGENTS.md) and [CONTRACT.md](CONTRACT.md). Read all three before modifying code or proofs here.

## Scope & Layering Boundaries

- **Layering:** Respect `compiler < checking < demo < experiment_*` (`helper/tests/test_layering.py` enforces this). Never import from another experiment.
- **Protected areas:** Do not modify `code/helper/`, `code/experiment_existing_ir/`, or core Model B theories (`code/formalisation/isabelle/big_step_rv_semantics/{Syntax,Types,SemanticDomains,BigStep,Foundations,Evaluation,Preservation,Progress,TypeSafety}.thy`) unless explicitly approved.
- **No leakage or premature lowering:** Never introduce `lark`, `xdsl`, `i32` / fixed-width integer lock-in on `vdist`, rank-0 `memref<!dist>` cells, `dist.is_single`, `DROP`, `add_assign` consumption checks, MQT `qc` gate lowering, or booleans/comparisons/conditionals/loops into `experiment_spec_compiler`.
- **Deferrals stay deferred:** Stretch Goals `S2` (`vreg` finite-width linear register lowering, reversibility-checked `release`, physical qubit pool) and `S3` (universal `∀p` proofs & Level 3 bidirectional codecs) are in scope; keep `S1` (small-step `M1–M7`), `S4` (`Circuit_0` emission & verified circuit rewrites), and extended-language control flow out of `experiment_spec_compiler`.

## Architecture & Standard MLIR First

- **Certifying boundary:** C++ MLIR passes (`cpp/`) and the Python runner (`python/`) are outside the Trusted Computing Base (TCB). Every compilation run is certified from raw source and raw generic MLIR by the Isabelle-extracted validator (`spec-validator --certify`).
- **Use standard MLIR infrastructure first:** Use upstream MLIR traits (`Pure`, `ConstantLike`, `Commutative`) and standard MLIR mechanisms (`fold`, `ConstantLike` + `materializeConstant`, `OpRewritePattern` + `applyPatternsAndFoldGreedily`, stock `--mem2reg`, `--sccp`, `--cse`, `--canonicalize`) rather than reimplementing stock behaviour.
- **Generic op wire format:** Keep custom `vdist` ops in generic MLIR syntax only (no per-op `assemblyFormat` and no custom `ConstOp::parse`/`ConstOp::print` in `ValueDist.td`/`ValueDist.cpp`; keep `assemblyFormat` on types and `#vdist.rat` attributes only). All tools communicate via `--mlir-print-op-generic`.
- **Switchable algebraic rewrites:** Keep dialect algebraic patterns in `cpp/Rewrites.cpp` gated behind `--vdist-rewrites` so baseline (`--vdist-rewrites` off) and optimised pipelines remain directly comparable. Never bypass `--vdist-rewrites` with always-on `fold` hooks for algebraic identities or combining rules.
- **Exact rationals & failure preservation:** Perform rational arithmetic in `__int128` via `makeReducedRat` with explicit `int64_t` overflow guards (leave the IR unchanged on overflow). Never implement `↯`-erasing rewrites such as `0 * x -> 0`, `x * 0 -> 0`, or `x - x -> 0`, and never fold or merge distinct `vdist.dist` / `vdist.instance` allocations.

## Isabelle/HOL Proof & Modularity Standards

- **Proof-before-enable:** Prove semantic/normalisation soundness in Isabelle (`SymTerm.thy`, `SymMatch.thy`) *before* relying on a new C++ transformation or stock pass behaviour in compilation pipelines.
- **Zero proof gaps:** Never introduce `sorry`, `oops`, `axiomatization`, `oracle`, or `code_printing` in any `.thy` file.
- **Small modular theories:** Keep theories focused and separable (`SyntaxCommon.thy` for shared helpers; `DecimalRatProofs.thy`, `SourceLexerProofs.thy`, `SourceParserProofs.thy`, `MLIRLexerProofs.thy`, `MLIRParserProofs.thy`, `RegSyntax.thy`, `RegSyntaxProofs.thy`; symbolic/register validators `SymTerm.thy`, `SymEvalAST.thy`, `SymEvalIR.thy`, `SymMatch.thy`, `Validator.thy`, `RegIR.thy`, `SymEvalReg.thy`, `RegValidator.thy`; universal `S3` theories `ElaborateProofs.thy`, `ResolveInstances.thy`, `ResolveInstancesProofs.thy`; thin `CLI.thy` and `Export.thy`).
- **Naming & definitions:** Use descriptive lemma, definition, and function names (avoid cryptic acronyms or numbered shorthands). Prefer well-founded `function` definitions with explicit `measure` termination proofs over fuel parameters. Avoid Poly/ML code-generation warnings (`equal_bool_code`/`nth_code` conventions in `Export.thy`).

## Python & Testing Standards

- **Thin Python orchestrator:** Keep `python/experiment_spec_compiler/` limited to subprocess invocation and error translation across `__init__.py`, `validator.py`, `pipeline.py`, and `cli.py`. Do not reintroduce parsing, decimal arithmetic, or IR construction in Python.
- **Generated test fixtures:** Construct positive and negative MLIR test inputs via `compile_program(...)` or helpers in `tests/fixtures.py` rather than hand-written generic MLIR strings or brittle substring patching.
- **Rewrite & regression coverage:** Test every rewrite rule with `--vdist-rewrites` both `False` and `True`, covering scalar and compatible vector forms, failure-sensitive terms (`1 / a`, `1 / 0`), zero/one/rational boundary and `int64_t` overflow cases, correlated (`b = e`) vs. independent (`b = <e>`) assignments, and seeded adversarial rejections (`test_adversarial.py`, `test_rewrites.py`). All tests must pass with zero skips.

## Verification Commands & Notion Records

Run builds and tests sequentially from repository root (`NINJA_JOBS=4` avoids OOM on parallel LLVM/MLIR compiles, and Isabelle bounds keep memory safe):

```bash
NINJA_JOBS=4 bash code/experiment_spec_compiler/cpp/build.sh

ML_OPTIONS="--minheap 500 --maxheap 8192 --enablegcsharing" \
ISABELLE_TOOL_JAVA_OPTIONS="-Djava.awt.headless=true -Xms512m -Xmx2048m" \
  ~/opt/Isabelle2026/bin/isabelle build -v -j 1 -o threads=4 -o timeout=240 \
  -d code/formalisation/isabelle/big_step_rv_semantics \
  -D code/experiment_spec_compiler/isabelle \
  Big_Step_RV_Semantics Spec_Compiler_Validator

bash code/experiment_spec_compiler/isabelle/build_validator.sh

cd code && source ./env.sh && .venv/bin/python -m unittest discover -v -s experiment_spec_compiler/tests -t experiment_spec_compiler
cd code && source ./env.sh && .venv/bin/python -m unittest discover -v -s helper/tests -t helper
cd code && source ./env.sh && .venv/bin/python -m unittest discover -v -s experiment_allocation_poc/tests/compiler -t experiment_allocation_poc -p test_distribution_syntax.py
```

Record architectural decisions, grammar choices, and verified outcomes on the Notion experiment page (`Spec-driven pre-circuit compiler on MLIR`) and its Verification Architecture subpage.
