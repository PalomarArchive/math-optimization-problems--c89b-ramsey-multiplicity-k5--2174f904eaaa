# `lower-bound-lean`: `Init`-Only Flag-Algebra Certificate for $C_{89b} \ge 152415 / 100000000$

This directory contains a Lean 4.36.0 (`Init`-only, zero Mathlib) formalization proving `C89bRamseyK5.ramsey_k5_lower_bound`.

## Proof Architecture

- **8-Vertex Flag-Algebra Certificate**: Uses 87 PSD matrix blocks with root sizes $t \in \{0, 2, 4, 6\}$, distributed as 1 ($11 \times 11$), 1 ($120 \times 120$), 7 ($272 \times 272$), and 78 ($64 \times 64$) blocks respectively (`RamseyK5/Cert/Psd*`, `RamseyK5/Cert/SymQ*`).
- **Exact Integer PSD Certification**: Exact integer Gram factorizations $Q = L L^{\mathsf{T}}$ verified via Kronecker-packed base-$2^B$ integer arithmetic (`RamseyK5/KroneckerPsd.lean`, `RamseyK5/PackedQ.lean`).
- **Representative Evaluation & Finite-$n$ Averaging**: Covers all 12,346 unlabelled 8-vertex graphs by evaluating 6,178 representatives up to isomorphism and global colour swap across 32 graph shards (`RamseyK5/Cert/GraphShard0..31.lean`). Each shard is checked by a fused bit-packed 64-bit adjacency evaluator (`RamseyK5/UltraFast.lean`, `RamseyK5/Cert/FastTables.lean`) proved sound against the reference evaluators (`RamseyK5/UltraFastSound.lean`, `RamseyK5/UltraEval.lean`, `RamseyK5/UltraT6.lean`, `RamseyK5/SymQ6Helper.lean`), then averaged over injective 8-tuples (`RamseyK5/Master.lean`, `RamseyK5/FlagEval.lean`) to establish both a finite-$n$ inequality with an $O(1/n)$ error term (`∃ C_err`) and the eventual rational asymptotic lower bound $C_{89b} \ge 152415 / 100000000 = 0.00152415$.

## Prior Literature

Parczyk, Pokutta, Spiegel, and Szabó (*New Ramsey multiplicity bounds and search heuristics*, Found. Comput. Math. 2024, [`doi:10.1007/s10208-024-09675-6`](https://doi.org/10.1007/s10208-024-09675-6), Theorem 1.2) proved $0.001524 < c_5 < 0.001708$ using flag algebras for the lower bound. This package independently formalizes an exact integer 8-vertex flag-algebra certificate establishing $C_{89b} \ge 0.00152415$ (consistent with and refining the 6-decimal printed bound $0.001524$ in Theorem 1.2 of Parczyk et al. 2024; exact unrounded comparison against the original PPSS `c_5.json` certificate is not performed here). The problem definition and previously recorded bounds are available in the [Optimization Problems entry for constant 89b](https://teorth.github.io/optimizationproblems/constants/89b.html).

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
