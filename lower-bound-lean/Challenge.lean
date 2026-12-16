module

/-!
# Ramsey Multiplicity Lower Bound for `K₅` (`C₈₉b`)

For a symmetric 2-colouring `c : Fin n → Fin n → Bool` of the edges of `Kₙ`, let
`monoCliques5 n c` be the number of 5-element subsets of `Fin n` whose ten edges all
have the same colour. The Ramsey multiplicity constant of `K₅` is
`C₈₉b = liminf_{n → ∞} (min_c monoCliques5 n c) / choose n 5`.

This target states a finite-`n` lower bound with an `O(1 / n)` error term
and the resulting asymptotic lower bound `C₈₉b ≥ 152415 / 100000000 = 0.00152415`.
-/

@[expose] public section

namespace C89bRamseyK5

/-- A 2-edge-colouring of `Kₙ` is symmetric when `c u v = c v u` for all vertices. -/
def IsSymmetric {n : Nat} (c : Fin n → Fin n → Bool) : Prop :=
  ∀ u v : Fin n, c u v = c v u

/-- Whether five vertices form a monochromatic `K₅` under colouring `c`. -/
def isMono5 {n : Nat} (c : Fin n → Fin n → Bool)
    (v0 v1 v2 v3 v4 : Fin n) : Bool :=
  let b := c v0 v1
  c v0 v2 == b && c v0 v3 == b && c v0 v4 == b &&
  c v1 v2 == b && c v1 v3 == b && c v1 v4 == b &&
  c v2 v3 == b && c v2 v4 == b && c v3 v4 == b

/-- Sum a natural-valued function over a list. -/
def sumListNatC {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => f a + sumListNatC t f

/-- Elementary finite sum over `Fin n`. -/
def sumFinNatC (n : Nat) (f : Fin n → Nat) : Nat :=
  sumListNatC (List.finRange n) f

/-- Exact number of monochromatic 5-cliques `k₅(c)` in a 2-colouring of `Kₙ`,
counted over strictly increasing 5-tuples `v0 < v1 < v2 < v3 < v4`. -/
def monoCliques5 (n : Nat) (c : Fin n → Fin n → Bool) : Nat :=
  sumFinNatC n fun v0 =>
  sumFinNatC n fun v1 => if v0.val < v1.val then
  sumFinNatC n fun v2 => if v1.val < v2.val then
  sumFinNatC n fun v3 => if v2.val < v3.val then
  sumFinNatC n fun v4 => if v3.val < v4.val && isMono5 c v0 v1 v2 v3 v4 then 1 else 0
  else 0 else 0 else 0

/-- Exact binomial coefficient `choose n 5 = n(n-1)(n-2)(n-3)(n-4) / 120`. -/
def choose5 (n : Nat) : Nat :=
  n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120

/-- Principal statement:
1. Finite-`n` lower bound with an `O(1 / n)` error term valid for all `n ≥ 8`;
2. The resulting asymptotic lower bound, expressed through eventual rational inequalities. -/
abbrev TargetStatement : Prop :=
  (∃ C_err : Nat, ∀ (n : Nat), 8 ≤ n →
    ∀ (c : Fin n → Fin n → Bool), IsSymmetric c →
      152415 * n * choose5 n ≤ 100000000 * n * monoCliques5 n c + C_err * choose5 n) ∧
  (∀ (a b : Nat), a * 100000000 < b * 152415 →
    ∃ N0 : Nat, ∀ (n : Nat), N0 ≤ n →
      ∀ (c : Fin n → Fin n → Bool), IsSymmetric c →
        a * choose5 n ≤ b * monoCliques5 n c)

/-- Main theorem: `C₈₉b ≥ 152415 / 100000000 = 0.00152415` with an `O(1 / n)` error term. -/
theorem ramsey_k5_lower_bound : TargetStatement := by
  sorry

end C89bRamseyK5
