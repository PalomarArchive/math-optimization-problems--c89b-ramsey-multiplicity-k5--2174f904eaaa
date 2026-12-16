# `lower-bound-lean`: `Init`-Only Flag-Algebra Certificate for $C_{89b} \ge 152415 / 100000000$

Lean 4.36.0 formalization using only `Init` proving `C89bRamseyK5.ramsey_k5_lower_bound` (`Solution.lean`) via a separately computed 8-vertex flag-algebra integer certificate.

## Proof Architecture

- **8-Vertex Flag-Algebra Certificate**: Uses 87 PSD blocks across root sizes $t \in \{0, 2, 4, 6\}$: 1 ($11 \times 11$), 1 ($120 \times 120$), 7 ($272 \times 272$), and 78 ($64 \times 64$) blocks (`RamseyK5/Cert/Psd*`, `RamseyK5/Cert/Aut6Disj*`, `RamseyK5/Cert/SymQ*`). In `RamseyK5/Cert/PsdAll.lean`, `SCALE = 144000000000000000` and `TARGET = 12290745600000000`, giving $\mathrm{TARGET} / (56 \cdot \mathrm{SCALE}) = 152415 / 100000000 = 0.00152415$, where $56 = \binom{8}{5}$.
- **PSD Gram Certification**: Integer Gram factorizations $Q = L L^{\mathsf{T}}$ are checked via Kronecker-packed base-$2^B$ integer arithmetic (`RamseyK5/KroneckerPsd.lean`, `RamseyK5/PackedQ.lean`). The seven $272 \times 272$ blocks are split across row-slice modules (`RamseyK5/Cert/PsdT4_0..6_S0..7.lean`, recombined by `PsdT4_0..6_Chk.lean`), and automorphism-disjointness checks are split across `Aut6Disj0..3_S0..3.lean`, to reduce peak verification memory.
- **8-Vertex Coverage via Extension Tree**: Starting from the unique 1-vertex graph, an inductive one-vertex extension tree (`RamseyK5/CanonicalTree.lean`, `RamseyK5/CertBridge.lean`, `RamseyK5/Cert/TreeBase.lean`, `RamseyK5/Cert/Tree6Shard0..3.lean`, `RamseyK5/Cert/Tree6All.lean`, `RamseyK5/Cert/Tree7Shard0..15*.lean`, `RamseyK5/Cert/Canon8.lean`, assembled in `Solution.lean:canon8_cov`) supplies explicit vertex-relabeling and optional global colour-swap witnesses (`GraphIso`) at sizes $k = 1, \dots, 7$. By induction on $k$, every 8-vertex 2-edge-colouring is equivalent (up to permutation and colour swap) to one of the 6,178 representatives in `canon8List` (this proves coverage of all 8-vertex graphs without requiring an independent enumeration theorem for the 12,346 unlabelled 8-vertex graphs inside Lean).
- **Representative Evaluation**: All 6,178 representatives are evaluated across 32 shards (`RamseyK5/Cert/GraphShard0..31.lean`, combined in `Solution.lean:hcanon_all`) using an adjacency pattern packed into 64 bits of a `Nat` (`RamseyK5/UltraFast.lean`, `RamseyK5/Cert/FastTables.lean`) proved sound against the reference evaluators (`RamseyK5/UltraFastSound.lean`, `RamseyK5/UltraEval.lean`, `RamseyK5/UltraT6.lean`, `RamseyK5/SymQ6Helper.lean`).
- **Finite-$n$ Averaging**: Transferring `hcanon_all` across `canon8_cov` by isomorphism and colour-swap invariance and averaging over injective 8-tuples (`RamseyK5/Master.lean`, `RamseyK5/FlagEval.lean`, `RamseyK5/CliqueAveraging.lean`) yields both the finite-$n$ inequality with an $O(1/n)$ error term (`∃ C_err`) and the eventual rational asymptotic lower bound $C_{89b} \ge 152415 / 100000000 = 0.00152415$.

## Prior Literature

Razborov (*Flag algebras*, J. Symbolic Logic 72 (2007), no. 4, 1239–1282, [`doi:10.2178/jsl/1203350785`](https://doi.org/10.2178/jsl/1203350785)) introduced the flag-algebra framework used here. Parczyk, Pokutta, Spiegel, and Szabó (*New Ramsey multiplicity bounds and search heuristics*, Found. Comput. Math. 2024, [`doi:10.1007/s10208-024-09675-6`](https://doi.org/10.1007/s10208-024-09675-6), [arXiv:2206.04036](https://arxiv.org/abs/2206.04036), Theorem 1.2) proved $0.001524 < c_5 < 0.001708$ using flag algebras for the lower bound, with companion data archived at [Zenodo (`doi:10.5281/zenodo.6364588`)](https://doi.org/10.5281/zenodo.6364588).

The [Optimization Problems entry for constant 89b](https://teorth.github.io/optimizationproblems/constants/89b.html) records the PPSS lower bound $0.001524$ (and upper bound $0.001708$). This package establishes a verified rational lower bound of $152415 / 100000000 = 0.00152415$; exact comparison against the unrounded archived PPSS certificate (`doi:10.5281/zenodo.6364588`) has not been performed here, so numerical priority relative to the archived PPSS certificate is unresolved.

## Scope & Limitations

- Main theorem: `C89bRamseyK5.ramsey_k5_lower_bound` in `Solution.lean`. The sole `sorry` placeholder is in `Challenge.lean`, outside the `Solution.lean` import closure; no file uses `native_decide`.
- Dependencies: Lean's `Init` library only (`propext` and `Quot.sound`, with `Classical.choice` also listed in `comparator.json`'s permitted set).
- The finite-$n$ inequality proves existence of an error constant `∃ C_err : Nat` (not exported as a concrete number in the statement); the asymptotic bound is stated via eventual rational inequalities rather than real-valued `liminf`.
- Offline SDP optimization and integer Gram factorization scripts are not included in this repository.

## Build and Verification

```bash
sha256sum -c SHA256SUMS.txt
lake build Challenge Solution
printf '%s\n' 'import Solution' '#print axioms C89bRamseyK5.ramsey_k5_lower_bound' | lake env lean --stdin
```

Prepared with AI assistance (see `formalization.yaml`).

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
