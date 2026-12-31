# S4 Evaluation Benchmarks (E1–E4)

- Generated: `2026-12-26T14:51:45Z`
- PyZX opt/equiv cap: `20` qubits; statevector cap: `14` qubits; per-op timeout: `30s`

## E1: Bitwidth & Depth Scaling

Width sweep uses a = 0..2^(w-2); b = 0..2^(w-2); return a + b; so signed sums fit cleanly in w bits (verified via emitted vreg widths [w, w-1, w]). spec-validator --certify-reg checks symbolic interval bounds over vreg ASTs in O(|IR|) time independent of bitwidth w (no basis-state enumeration), whereas Circuit_0 gate/depth counts grow linearly with w and PyZX full_reduce scales super-linearly and is capped at 20 qubits.

### E1a. Width Sweep (`a = 0..2^(w-2); b = 0..2^(w-2); return a + b;`)

| w | vreg widths | opt (ms) | certify-reg (ms) | reg RSS (MiB) | certify-circ (ms) | C0 q | C0 g | C0 2Q | C0 T | C0 d | PyZX opt | PyZX equiv |
|---:|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---|:---|
| 3 | `[3, 2, 3]` | 45.9 | 11.0 | 5.9 | 10.8 | 9 | 22 | 20 | 28 | 15 | 217.9 ms (g=76, 2q=49, T=16, d=46) | PASS (116.7 ms, `pyzx_full_reduce+qiskit_statevector`) |
| 6 | `[6, 5, 6]` | 46.3 | 10.3 | 5.9 | 9.8 | 18 | 52 | 44 | 70 | 30 | 224.8 ms (g=214, 2q=135, T=40, d=118) | PASS (423.6 ms, `pyzx_full_reduce`) |
| 12 | `[12, 11, 12]` | 48.0 | 10.0 | 5.8 | 13.3 | 36 | 112 | 92 | 154 | 60 | `skipped_cap` (qubits (36) exceeds PyZX opt cap (20)) | `skipped_cap` |
| 24 | `[24, 23, 24]` | 51.0 | 10.6 | 5.8 | 14.0 | 72 | 232 | 188 | 322 | 120 | `skipped_cap` (qubits (72) exceeds PyZX opt cap (20)) | `skipped_cap` |
| 32 | `[32, 31, 32]` | 46.8 | 11.1 | 6.0 | 13.2 | 96 | 312 | 252 | 434 | 160 | `skipped_cap` (qubits (96) exceeds PyZX opt cap (20)) | `skipped_cap` |
| 48 | `[48, 47, 48]` | 49.1 | 11.7 | 5.9 | 14.7 | 144 | 472 | 380 | 658 | 240 | `skipped_cap` (qubits (144) exceeds PyZX opt cap (20)) | `skipped_cap` |
| 60 | `[60, 59, 60]` | 50.7 | 11.5 | 5.9 | 16.3 | 180 | 592 | 476 | 826 | 300 | `skipped_cap` (qubits (180) exceeds PyZX opt cap (20)) | `skipped_cap` |

### E1b. Depth Sweep (`d` chained `0..2` additions)

| d | max w | opt (ms) | certify-reg (ms) | reg RSS (MiB) | certify-circ (ms) | C0 q | C0 g | C0 2Q | C0 T | C0 d | PyZX opt | PyZX equiv |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---|:---|
| 1 | 3 | 51.0 | 11.5 | 6.0 | 11.0 | 9 | 22 | 20 | 28 | 15 | 62.3 ms (g=76, 2q=49, T=16, d=46) | PASS (117.8 ms, `pyzx_full_reduce+qiskit_statevector`) |
| 2 | 3 | 49.8 | 12.1 | 6.0 | 11.4 | 11 | 43 | 40 | 56 | 28 | 192.0 ms (g=136, 2q=88, T=24, d=81) | PASS (353.1 ms, `pyzx_full_reduce+qiskit_statevector`) |
| 4 | 4 | 47.4 | 12.2 | 6.7 | 13.0 | 17 | 117 | 112 | 168 | 74 | 1406.4 ms (g=431, 2q=306, T=70, d=249) | PASS (3932.1 ms, `pyzx_full_reduce`) |
| 8 | 5 | 49.8 | 14.1 | 7.7 | 17.6 | 27 | 297 | 288 | 448 | 186 | `skipped_cap` (qubits (27) exceeds PyZX opt cap (20)) | `skipped_cap` |

## E2: 2x2 Pre-Circuit vs Post-Circuit Rewrite Ablation

mem2reg and resolve-vdist-instances remain enabled in pre_off because they are structurally required to lower memref slots and vdist.instance before vdist-to-vreg. pre_on adds sccp, vdist-rewrites, cse, canonicalize, and eager vreg.release scheduling.

| Benchmark | Cell | pool | rels | q | gates | 2Q | T | depth | total (ms) | cert | equiv |
|:---|:---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---|
| `release_temp_chain_active` | `pre_off_pyzx_off` | 15 | 0 | 21 | 272 | 266 | 658 | 184 | 81.6 | True | exact |
| `release_temp_chain_active` | `pre_off_pyzx_on` | 15 | 0 | 21 | - | - | - | - | - | True | `skipped_cap` |
| `release_temp_chain_active` | `pre_on_pyzx_off` | 13 | 2 | 19 | 270 | 266 | 658 | 185 | 77.9 | True | exact |
| `release_temp_chain_active` | `pre_on_pyzx_on` | 13 | 2 | 19 | 1372 | 926 | 274 | 825 | 105806.1 | True | PASS (`pyzx_full_reduce`) |
| `release_temp_chain_inplace_fusion` | `pre_off_pyzx_off` | 8 | 0 | 13 | 87 | 84 | 126 | 56 | 76.0 | True | exact |
| `release_temp_chain_inplace_fusion` | `pre_off_pyzx_on` | 8 | 0 | 13 | 263 | 167 | 56 | 178 | 2638.2 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |
| `release_temp_chain_inplace_fusion` | `pre_on_pyzx_off` | 8 | 0 | 13 | 87 | 84 | 126 | 56 | 79.7 | True | exact |
| `release_temp_chain_inplace_fusion` | `pre_on_pyzx_on` | 8 | 0 | 13 | 263 | 167 | 56 | 178 | 2633.2 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |
| `indep_draw` | `pre_off_pyzx_off` | 7 | 0 | 12 | 32 | 28 | 42 | 20 | 77.6 | True | exact |
| `indep_draw` | `pre_off_pyzx_on` | 7 | 0 | 12 | 127 | 81 | 24 | 75 | 397.6 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |
| `indep_draw` | `pre_on_pyzx_off` | 7 | 0 | 12 | 32 | 28 | 42 | 20 | 75.1 | True | exact |
| `indep_draw` | `pre_on_pyzx_on` | 7 | 0 | 12 | 127 | 81 | 24 | 75 | 394.2 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |
| `shared_correlation` | `pre_off_pyzx_off` | 7 | 0 | 12 | 34 | 32 | 42 | 21 | 75.4 | True | exact |
| `shared_correlation` | `pre_off_pyzx_on` | 7 | 0 | 12 | 130 | 79 | 24 | 77 | 418.0 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |
| `shared_correlation` | `pre_on_pyzx_off` | 7 | 0 | 12 | 34 | 32 | 42 | 21 | 73.9 | True | exact |
| `shared_correlation` | `pre_on_pyzx_on` | 7 | 0 | 12 | 130 | 79 | 24 | 77 | 418.8 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |
| `alg_identity_comm_cse` | `pre_off_pyzx_off` | 21 | 0 | 27 | 303 | 298 | 714 | 204 | 80.0 | True | exact |
| `alg_identity_comm_cse` | `pre_off_pyzx_on` | 21 | 0 | 27 | - | - | - | - | - | True | `skipped_cap` |
| `alg_identity_comm_cse` | `pre_on_pyzx_off` | 9 | 0 | 15 | 104 | 100 | 154 | 65 | 76.2 | True | exact |
| `alg_identity_comm_cse` | `pre_on_pyzx_on` | 9 | 0 | 15 | 125 | 81 | 24 | 71 | 1393.7 | True | PASS (`pyzx_full_reduce`) |
| `interval_narrowing` | `pre_off_pyzx_off` | 5 | 0 | 9 | 22 | 20 | 28 | 15 | 75.3 | True | exact |
| `interval_narrowing` | `pre_off_pyzx_on` | 5 | 0 | 9 | 76 | 49 | 16 | 46 | 254.5 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |
| `interval_narrowing` | `pre_on_pyzx_off` | 5 | 0 | 9 | 22 | 20 | 28 | 15 | 71.1 | True | exact |
| `interval_narrowing` | `pre_on_pyzx_on` | 5 | 0 | 9 | 76 | 49 | 16 | 46 | 251.1 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |
| `inplace_update` | `pre_off_pyzx_off` | 6 | 0 | 11 | 53 | 48 | 84 | 38 | 71.2 | True | exact |
| `inplace_update` | `pre_off_pyzx_on` | 6 | 0 | 11 | 198 | 120 | 38 | 120 | 922.4 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |
| `inplace_update` | `pre_on_pyzx_off` | 6 | 0 | 11 | 53 | 48 | 84 | 38 | 72.8 | True | exact |
| `inplace_update` | `pre_on_pyzx_on` | 6 | 0 | 11 | 198 | 120 | 38 | 120 | 927.6 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |
| `outplace_binary` | `pre_off_pyzx_off` | 6 | 0 | 11 | 53 | 48 | 84 | 38 | 78.2 | True | exact |
| `outplace_binary` | `pre_off_pyzx_on` | 6 | 0 | 11 | 198 | 120 | 38 | 120 | 930.2 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |
| `outplace_binary` | `pre_on_pyzx_off` | 6 | 0 | 11 | 53 | 48 | 84 | 38 | 74.7 | True | exact |
| `outplace_binary` | `pre_on_pyzx_on` | 6 | 0 | 11 | 198 | 120 | 38 | 120 | 927.8 | True | PASS (`pyzx_full_reduce+qiskit_statevector`) |

### E2 Interval Narrowing: Minimal `in_sbits` vs Certified Synthetic Wider `vreg` IR

Program: `a = 0..2; b = 0..2; return a + b;` (synthetic wide `widths=[8, 7, 8]`, `certify-reg=True`, `certify-circuit=True`).

| Variant | widths | pool | q | gates | 2Q | T | depth |
|:---|:---|---:|---:|---:|---:|---:|---:|
| Compiler minimal | `[3, 2, 3]` | 5 | 9 | 22 | 20 | 28 | 15 |
| Synthetic wide | `[8, 7, 8]` | 15 | 24 | 62 | 60 | 98 | 40 |
| Delta (min - wide) | - | -10 | -15 | -40 | -40 | -70 | -25 |

### E2b. Multi-Framework Post-Circuit Compiler Comparison (`Qiskit -O3` vs. `PyZX`)

| Benchmark | Pre-Opts | Compiler / Basis | q | gates | 2Q | T | depth | time (ms) |
|:---|:---:|:---|---:|---:|---:|---:|---:|---:|
| `alg_identity_comm_cse` | False | `qiskit_o3_native` | 27 | 303 | 298 | 714 | 204 | 24.9 |
| `alg_identity_comm_cse` | False | `qiskit_o3_clifford_t` | 27 | 1649 | 808 | 612 | 905 | 33.5 |
| `alg_identity_comm_cse` | True | `qiskit_o3_native` | 15 | 86 | 82 | 154 | 61 | 7.7 |
| `alg_identity_comm_cse` | True | `qiskit_o3_clifford_t` | 15 | 380 | 192 | 132 | 269 | 7.2 |
| `release_temp_chain_active` | False | `qiskit_o3_native` | 21 | 272 | 266 | 658 | 183 | 6.9 |
| `release_temp_chain_active` | False | `qiskit_o3_clifford_t` | 21 | 1514 | 736 | 564 | 812 | 29.9 |
| `release_temp_chain_active` | True | `qiskit_o3_native` | 19 | 270 | 266 | 658 | 184 | 7.5 |
| `release_temp_chain_active` | True | `qiskit_o3_clifford_t` | 19 | 1508 | 734 | 564 | 809 | 11.7 |
| `interval_narrowing` | False | `qiskit_o3_native` | 9 | 22 | 20 | 28 | 14 | 5.9 |
| `interval_narrowing` | False | `qiskit_o3_clifford_t` | 9 | 76 | 40 | 24 | 52 | 5.5 |
| `interval_narrowing` | True | `qiskit_o3_native` | 9 | 22 | 20 | 28 | 14 | 6.4 |
| `interval_narrowing` | True | `qiskit_o3_clifford_t` | 9 | 76 | 40 | 24 | 52 | 5.8 |

### E1c. Multi-Verifier Scaling (`Isabelle` vs. `PyZX` vs. `Qiskit Statevector` vs. `Qiskit Operator`)

| Sweep | Label | q | Isabelle `--certify-reg` | Isabelle `--certify-circuit` | PyZX Miter | Qiskit Statevector ($2^n$) | Qiskit Operator ($4^n$) |
|:---|:---|---:|---:|---:|:---|:---|:---|
| `operator_baseline` | `a+1 (2b, 7q)` | 7 | 9.0 ms | 9.3 ms | 288.1 ms | 1.7 ms | 18.0 ms |
| `width` | `w=3` | 9 | 11.0 ms | 10.8 ms | 116.7 ms | 1.6 ms | `skipped_cap` (>8q cap (4^9 matrix entries)) |
| `width` | `w=6` | 18 | 10.3 ms | 9.8 ms | 423.6 ms | `skipped_cap` (>14q cap (2^18 amplitudes)) | `skipped_cap` (>8q cap (4^18 matrix entries)) |
| `width` | `w=12` | 36 | 10.0 ms | 13.3 ms | `skipped_cap` (qubits (36) exceeds PyZX opt cap (20)) | `skipped_cap` (>14q cap (2^36 amplitudes)) | `skipped_cap` (>8q cap (4^36 matrix entries)) |
| `width` | `w=24` | 72 | 10.6 ms | 14.0 ms | `skipped_cap` (qubits (72) exceeds PyZX opt cap (20)) | `skipped_cap` (>14q cap (2^72 amplitudes)) | `skipped_cap` (>8q cap (4^72 matrix entries)) |
| `width` | `w=32` | 96 | 11.1 ms | 13.2 ms | `skipped_cap` (qubits (96) exceeds PyZX opt cap (20)) | `skipped_cap` (>14q cap (2^96 amplitudes)) | `skipped_cap` (>8q cap (4^96 matrix entries)) |
| `width` | `w=48` | 144 | 11.7 ms | 14.7 ms | `skipped_cap` (qubits (144) exceeds PyZX opt cap (20)) | `skipped_cap` (>14q cap (2^144 amplitudes)) | `skipped_cap` (>8q cap (4^144 matrix entries)) |
| `width` | `w=60` | 180 | 11.5 ms | 16.3 ms | `skipped_cap` (qubits (180) exceeds PyZX opt cap (20)) | `skipped_cap` (>14q cap (2^180 amplitudes)) | `skipped_cap` (>8q cap (4^180 matrix entries)) |
| `depth` | `d=1` | 9 | 11.5 ms | 11.0 ms | 117.8 ms | 1.6 ms | `skipped_cap` (>8q cap (4^9 matrix entries)) |
| `depth` | `d=2` | 11 | 12.1 ms | 11.4 ms | 353.1 ms | 3.4 ms | `skipped_cap` (>8q cap (4^11 matrix entries)) |
| `depth` | `d=4` | 17 | 12.2 ms | 13.0 ms | 3932.1 ms | `skipped_cap` (>14q cap (2^17 amplitudes)) | `skipped_cap` (>8q cap (4^17 matrix entries)) |
| `depth` | `d=8` | 27 | 14.1 ms | 17.6 ms | `skipped_cap` (qubits (27) exceeds PyZX opt cap (20)) | `skipped_cap` (>14q cap (2^27 amplitudes)) | `skipped_cap` (>8q cap (4^27 matrix entries)) |

## E3: Quantum-Implicitness Uncomputation Regimes

Executed with SPINE_PASSES (rewrites=False) so all intermediate temporaries remain materialized and vreg.release actively uncomputes them. rv_input_qubits lists initial Hadamard wires holding random input distributions (entangled with output by Born's rule); garbage_leaked_qubits counts non-input ancilla/temporary wires left non-zero.

| Benchmark | Regime | cert | pool | rels | q | garbage leaked | gates | 2Q | T | depth | cert (ms) |
|:---|:---|:---:|---:|---:|---:|:---|---:|---:|---:|---:|---:|
| `rel1_small_11q` | `regime_0_no_release` | True | 7 | 0 | 11 | `[0]` | 77 | 71 | 112 | 54 | 9.4 |
| `rel1_small_11q` | `regime_1_bennett` | False | - | - | 14 | `[]` | 156 | 145 | 224 | 107 | - |
| `rel1_small_11q` | `regime_2_eager_pyzx_off` | True | 7 | 1 | 11 | `[]` | 78 | 71 | 112 | 54 | 10.5 |
| `rel1_small_11q` | `regime_2_eager_pyzx_on` | True | 7 | 1 | 11 | (post-PyZX) | 141 | 94 | 24 | 90 | 10.5 |
| `rel1_small_11q` | `regime_2_lazy_pyzx_off` | True | 7 | 0 | 11 | `[0]` | 77 | 71 | 112 | 54 | 9.7 |
| `rel1_small_11q` | `regime_2_lazy_pyzx_on` | True | 7 | 0 | 11 | (post-PyZX) | 130 | 87 | 24 | 77 | 9.7 |
| `rel1_small_11q` | `regime_2_lazy_budget_pyzx_off` | True | 7 | 0 | 11 | `[0]` | 77 | 71 | 112 | 54 | 9.8 |
| `rel1_small_11q` | `regime_2_lazy_budget_pyzx_on` | True | 7 | 0 | 11 | (post-PyZX) | 130 | 87 | 24 | 77 | 9.8 |
| `rel2_temp_chain_02` | `regime_0_no_release` | True | 14 | 0 | 19 | skipped (>14q) | 180 | 176 | 420 | 119 | 10.1 |
| `rel2_temp_chain_02` | `regime_1_bennett` | False | - | - | 23 | skipped (>14q) | 362 | 356 | 840 | 236 | - |
| `rel2_temp_chain_02` | `regime_2_eager_pyzx_off` | True | 12 | 2 | 17 | skipped (>14q) | 202 | 196 | 448 | 133 | 9.8 |
| `rel2_temp_chain_02` | `regime_2_eager_pyzx_on` | True | 12 | 2 | 17 | (post-PyZX) | 880 | 579 | 188 | 522 | 9.8 |
| `rel2_temp_chain_02` | `regime_2_lazy_pyzx_off` | True | 14 | 0 | 19 | skipped (>14q) | 180 | 176 | 420 | 119 | 10.4 |
| `rel2_temp_chain_02` | `regime_2_lazy_pyzx_on` | True | 14 | 0 | 19 | (post-PyZX) | 792 | 532 | 166 | 466 | 10.4 |
| `rel2_temp_chain_02` | `regime_2_lazy_budget_pyzx_off` | True | 12 | 1 | 17 | skipped (>14q) | 181 | 176 | 420 | 119 | 9.9 |
| `rel2_temp_chain_02` | `regime_2_lazy_budget_pyzx_on` | True | 12 | 1 | 17 | (post-PyZX) | 777 | 522 | 166 | 447 | 9.9 |
| `rel3_temp_chain_04` | `regime_0_no_release` | True | 20 | 0 | 26 | skipped (>14q) | 298 | 290 | 700 | 199 | 12.2 |
| `rel3_temp_chain_04` | `regime_1_bennett` | False | - | - | 31 | skipped (>14q) | 597 | 585 | 1400 | 397 | - |
| `rel3_temp_chain_04` | `regime_2_eager_pyzx_off` | True | 17 | 3 | 23 | skipped (>14q) | 332 | 322 | 742 | 218 | 13.9 |
| `rel3_temp_chain_04` | `regime_2_eager_pyzx_on` | True | 17 | 3 | - | `skipped_cap` | - | - | - | - | 13.9 |
| `rel3_temp_chain_04` | `regime_2_lazy_pyzx_off` | True | 20 | 0 | 26 | skipped (>14q) | 298 | 290 | 700 | 199 | 10.6 |
| `rel3_temp_chain_04` | `regime_2_lazy_pyzx_on` | True | 20 | 0 | - | `skipped_cap` | - | - | - | - | 10.6 |
| `rel3_temp_chain_04` | `regime_2_lazy_budget_pyzx_off` | True | 17 | 1 | 23 | skipped (>14q) | 330 | 322 | 742 | 218 | 13.4 |
| `rel3_temp_chain_04` | `regime_2_lazy_budget_pyzx_on` | True | 17 | 1 | - | `skipped_cap` | - | - | - | - | 13.4 |

## E4: Static Formal Proof & TCB Audit

Isabelle: excludes blank lines, (* ... *) comments, and section/text \<open>...\<close> prose; proof_loc sums lemma/theorem/corollary/proposition/instance/proof/apply/by blocks, spec_loc sums definitions/datatypes/functions/syntax/other declarations. C++/TD: excludes blank, //, and /* ... */. SML: excludes blank and (* ... *). Python: excludes blank, #, and leading triple-quoted docstrings.

### Isabelle/HOL Theories

| Group | Files | Raw LOC | Code LOC | Spec LOC | Proof LOC | Proof:Spec | Role |
|:---|---:|---:|---:|---:|---:|---:|:---|
| Model B core (big_step_rv_semantics) | 15 | 5952 | 5481 | 413 | 5008 | 12.13 | Isabelle/HOL foundation |
| Stage 1-4 codecs/elaboration/validator | 16 | 9590 | 8878 | 2192 | 6613 | 3.02 | Isabelle/HOL verified |
| S2 (vreg IR, codec, evaluator, validator) | 5 | 3197 | 2964 | 714 | 2229 | 3.12 | Isabelle/HOL verified |
| S3 (universal Elaborate/ResolveInstances proofs) | 2 | 5312 | 5176 | 113 | 5055 | 44.73 | Isabelle/HOL verified |
| S4 (Circuit_0 IR, lowering, proofs, OpenQASM codec) | 5 | 10376 | 9916 | 825 | 9069 | 10.99 | Isabelle/HOL verified |
| Integration (CLI, Export) | 2 | 583 | 530 | 294 | 228 | 0.78 | Isabelle/HOL verified + code export |
| **Total Isabelle/HOL** | **45** | **35010** | **32945** | **4551** | **28202** | **6.20** | - |

### Untrusted Passes, CLI Glue & Python Runtime

| Group | Files | Raw LOC | Code LOC | Role |
|:---|---:|---:|---:|:---|
| Untrusted C++ MLIR passes & dialect defs | 14 | 2304 | 1939 | Untrusted (certified per-run by spec-validator) |
| Poly/ML CLI glue (cli_main.sml) | 1 | 126 | 100 | Thin I/O shim in TCB |
| Python runtime orchestration (excl. tests/demos/benchmarks.py) | 5 | 1452 | 1176 | Untrusted wrapper + Pass 1 PyZX/Qiskit backend (trusted_in_coq=False) |
| Python benchmark runner (benchmarks.py) | 1 | 2211 | 1952 | Evaluation harness (outside TCB) |

### Build Time & OpenQASM 2.0 Cross-Tool Seam

- `Spec_Compiler_Validator` build at `3744e70`: **`0:02:36`** elapsed, **`267.556s`** CPU.
- Seam format: OpenQASM 2.0 (qelib1.inc-native subset, zero cp gates, parse_circ/print_circ round-trip proved)
- Pass 1: `PyZXQiskitBackend` (`status=active`, `trusted_in_coq=False`) — Unverified Python ZX-calculus full_reduce + extract_circuit + Qiskit equivalence baseline
- Pass 2: `VOQCBackend` (`status=stub`, `trusted_in_coq=True`) — Reserved seam for future Coq-extracted mlvoqc/pyvoqc cross-framework comparison
