# Lower Bound `152415 / 100000000 = 0.00152415` on the Ramsey Multiplicity Constant of $K_5$ (`C_89b`)

Standalone `Init`-only (zero Mathlib) Lean 4.36.0 formalization of an independent exact integer 8-vertex flag-algebra certificate establishing:

- **Finite-$n$ Lower Bound**: There exists $C_{\mathrm{err}} \in \mathbb{N}$ such that for all $n \ge 8$ and every symmetric 2-edge-colouring $c : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathrm{Bool}$,
  $$152415 \cdot n \cdot \binom{n}{5} \le 100000000 \cdot n \cdot k_5(c) + C_{\mathrm{err}} \cdot \binom{n}{5}.$$
- **Asymptotic Lower Bound**: For every rational $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and all symmetric 2-edge-colourings $c$ of $K_n$, $k_5(c) / \binom{n}{5} \ge \frac{152415}{100000000} - \varepsilon$.

The proof pairs an 87-block exact integer Gram-factorized flag-algebra certificate with a checked inductive one-vertex extension tree (using vertex-relabeling and optional global colour-swap witnesses) that establishes exhaustive coverage of all 8-vertex graphs by 6,178 canonical representatives, together with fused bit-packed evaluation on all 6,178 representatives. While $0.00152415$ exceeds the 6-decimal printed endpoint $0.001524$ in Theorem 1.2 of Parczyk, Pokutta, Spiegel, and Szabó (*Found. Comput. Math.* 2024, [`doi:10.1007/s10208-024-09675-6`](https://doi.org/10.1007/s10208-024-09675-6)), priority for the exact numerical bound relative to the earlier unrounded PPSS companion certificate `c_5.json` is unresolved here because no exact comparison against `c_5.json` is performed.

The Lean 4.36.0 project lives in [`lower-bound-lean/`](lower-bound-lean/) with main theorem `C89bRamseyK5.ramsey_k5_lower_bound`.

Prepared with AI assistance (see `lower-bound-lean/formalization.yaml`).

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
