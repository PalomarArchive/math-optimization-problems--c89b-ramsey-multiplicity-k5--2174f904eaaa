# Lower Bound `152415 / 100000000 = 0.00152415` on the Ramsey Multiplicity Constant of $K_5$ (`C_89b`)

Lean 4.36.0 formalization using only `Init` (no Mathlib) of an 8-vertex flag-algebra integer certificate proving:

- **Finite-$n$ Lower Bound**: There exists $C_{\mathrm{err}} \in \mathbb{N}$ such that for all $n \ge 8$ and every symmetric 2-edge-colouring $c : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathrm{Bool}$,
  $$152415 \cdot n \cdot \binom{n}{5} \le 100000000 \cdot n \cdot k_5(c) + C_{\mathrm{err}} \cdot \binom{n}{5}.$$
- **Asymptotic Lower Bound**: For every rational $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and all symmetric 2-edge-colourings $c$ of $K_n$, $k_5(c) / \binom{n}{5} \ge \frac{152415}{100000000} - \varepsilon$.

The proof combines an 87-block integer Gram-factorized flag-algebra certificate, an inductive one-vertex extension tree covering all 8-vertex graphs by 6,178 canonical representatives (up to vertex relabeling and global colour swap), and bit-packed evaluation on all 6,178 representatives. See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for architecture, literature comparison (including Parczyk–Pokutta–Spiegel–Szabó 2024 and its Zenodo archive), and build instructions.

Main theorem: `C89bRamseyK5.ramsey_k5_lower_bound` in [`lower-bound-lean/Solution.lean`](lower-bound-lean/Solution.lean).

Prepared with AI assistance (see [`lower-bound-lean/formalization.yaml`](lower-bound-lean/formalization.yaml)).

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
