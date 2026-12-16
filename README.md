# Lower Bound `152415 / 100000000 = 0.00152415` on the Ramsey Multiplicity Constant of $K_5$ (`C_89b`)

Standalone `Init`-only (zero Mathlib) Lean 4.36.0 formalization establishing:

- **Finite-$n$ Lower Bound**: There exists $C_{\mathrm{err}} \in \mathbb{N}$ such that for all $n \ge 8$ and every symmetric 2-edge-colouring $c : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathrm{Bool}$,
  $$152415 \cdot n \cdot \binom{n}{5} \le 100000000 \cdot n \cdot k_5(c) + C_{\mathrm{err}} \cdot \binom{n}{5}.$$
- **Asymptotic Lower Bound**: For every rational $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and all symmetric 2-edge-colourings $c$ of $K_n$, $k_5(c) / \binom{n}{5} \ge \frac{152415}{100000000} - \varepsilon$, independently formalizing and verifying $C_{89b} \ge 0.00152415$ in `Init`-only Lean 4.36.0 (consistent with and refining the 6-decimal printed bound $0.001524$ in Theorem 1.2 of Parczyk, Pokutta, Spiegel, and Szabó, *Found. Comput. Math.* 2024, [`doi:10.1007/s10208-024-09675-6`](https://doi.org/10.1007/s10208-024-09675-6); exact unrounded comparison against the original PPSS `c_5.json` certificate is not performed here).

The Lean 4.36.0 project lives in [`lower-bound-lean/`](lower-bound-lean/) with main theorem `C89bRamseyK5.ramsey_k5_lower_bound`.

Prepared with AI assistance (see `lower-bound-lean/formalization.yaml`).

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
