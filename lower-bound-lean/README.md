# `lower-bound-lean`: `Init`-Only Flag-Algebra Certificate for $C_{89b} \ge 152415 / 100000000$

This directory contains a Lean 4.36.0 (`Init`-only, zero Mathlib) formalization of an independent exact integer flag-algebra certificate proving `C89bRamseyK5.ramsey_k5_lower_bound`.

## Proof Architecture

- **8-Vertex Flag-Algebra Certificate**: Uses 87 PSD matrix blocks with root sizes $t \in \{0, 2, 4, 6\}$, distributed as 1 ($11 \times 11$), 1 ($120 \times 120$), 7 ($272 \times 272$), and 78 ($64 \times 64$) blocks respectively (`RamseyK5/Cert/Psd*`, `RamseyK5/Cert/Aut6Disj*`, `RamseyK5/Cert/SymQ*`).
- **Exact Integer PSD Certification**: Exact integer Gram factorizations $Q = L L^{\mathsf{T}}$ verified via Kronecker-packed base-$2^B$ integer arithmetic (`RamseyK5/KroneckerPsd.lean`, `RamseyK5/PackedQ.lean`), with the seven $272 \times 272$ blocks partitioned across row-slice modules (`RamseyK5/Cert/PsdT4_0..6_S0..7.lean`, recombined by `PsdT4_0..6_Chk.lean`) and automorphism-disjointness checks partitioned across `Aut6Disj0..3_S0..3.lean` to keep per-module verification memory bounded.
- **Exhaustive 8-Vertex Coverage via Checked Extension Tree**: Starting from the unique 1-vertex graph, a separate checked canonical extension-tree certificate (`RamseyK5/CanonicalTree.lean`, `RamseyK5/CertBridge.lean`, `RamseyK5/Cert/TreeBase.lean`, `RamseyK5/Cert/Tree6Shard0..3.lean`, `RamseyK5/Cert/Tree6All.lean`, `RamseyK5/Cert/Tree7Shard0..15*.lean`, `RamseyK5/Cert/Canon8.lean`, assembled in `Solution.lean:canon8_cov`) verifies every one-vertex extension at sizes $k = 1, \dots, 7$ using explicit vertex-relabeling and optional global colour-swap witnesses (`GraphIso`). By induction on $k$, this establishes inside Lean that every $8$-vertex 2-edge-colouring is equivalent (up to permutation and colour swap) to one of the 6,178 canonical representatives covering all 12,346 unlabelled 8-vertex graphs.
- **Representative Evaluation & Finite-$n$ Averaging**: All 6,178 canonical representatives are evaluated across 32 graph shards (`RamseyK5/Cert/GraphShard0..31.lean`, combined in `Solution.lean:hcanon_all`) using a fused bit-packed 64-bit adjacency evaluator (`RamseyK5/UltraFast.lean`, `RamseyK5/Cert/FastTables.lean`) proved sound against the reference evaluators (`RamseyK5/UltraFastSound.lean`, `RamseyK5/UltraEval.lean`, `RamseyK5/UltraT6.lean`, `RamseyK5/SymQ6Helper.lean`). Transferring `hcanon_all` across `canon8_cov` by graph-isomorphism and colour-swap invariance and averaging over injective 8-tuples (`RamseyK5/Master.lean`, `RamseyK5/FlagEval.lean`, `RamseyK5/CliqueAveraging.lean`) yields both the finite-$n$ inequality with an $O(1/n)$ error term (`∃ C_err`) and the eventual rational asymptotic lower bound $C_{89b} \ge 152415 / 100000000 = 0.00152415$.

## Prior Literature

Razborov (*Flag algebras*, J. Symbolic Logic 72 (2007), no. 4, 1239–1282, [`doi:10.2178/jsl/1203350785`](https://doi.org/10.2178/jsl/1203350785)) introduced the flag-algebra framework used here. Parczyk, Pokutta, Spiegel, and Szabó (*New Ramsey multiplicity bounds and search heuristics*, Found. Comput. Math. 2024, [`doi:10.1007/s10208-024-09675-6`](https://doi.org/10.1007/s10208-024-09675-6), Theorem 1.2) proved $0.001524 < c_5 < 0.001708$ using flag algebras for the lower bound. This package independently formalizes an exact integer 8-vertex flag-algebra certificate in `Init`-only Lean 4.36.0 establishing $C_{89b} \ge 0.00152415$. While $0.00152415$ exceeds the 6-decimal printed endpoint $0.001524$ in Theorem 1.2 of Parczyk et al. (2024), priority for the exact numerical bound relative to the earlier unrounded PPSS companion certificate `c_5.json` is unresolved here because no exact comparison against `c_5.json` is performed. The problem definition and previously recorded bounds are available in the [Optimization Problems entry for constant 89b](https://teorth.github.io/optimizationproblems/constants/89b.html).

## Scope & Limitations

- Main theorem: `C89bRamseyK5.ramsey_k5_lower_bound` in `Solution.lean` (`Solution.lean` does not import `Challenge.lean` and contains no `sorry` or `native_decide`; `Challenge.lean` retains one placeholder `sorry` for Comparator checking).
- The formalization uses Lean's `Init` library only (`propext` and `Quot.sound`, with `Classical.choice` also listed in `comparator.json`'s permitted set).
- The finite-$n$ inequality proves existence of an error constant `∃ C_err : Nat` (whose concrete value follows from the proof construction, not exported in the statement); the asymptotic bound is stated via eventual rational inequalities rather than real-valued `liminf`.
- Offline SDP optimization and integer Gram factorization search scripts are not included in this repository.

## Build and Verification

```bash
lake build Challenge Solution
printf '%s\n' 'import Solution' '#print axioms C89bRamseyK5.ramsey_k5_lower_bound' | lake env lean --stdin
```

Prepared with AI assistance (see `formalization.yaml`).

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
