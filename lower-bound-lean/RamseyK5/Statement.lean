module


@[expose] public section

namespace C89bRamseyK5

def IsSymmetric {n : Nat} (c : Fin n → Fin n → Bool) : Prop :=
  ∀ u v : Fin n, c u v = c v u

def isMono5 {n : Nat} (c : Fin n → Fin n → Bool)
    (v0 v1 v2 v3 v4 : Fin n) : Bool :=
  let b := c v0 v1
  c v0 v2 == b && c v0 v3 == b && c v0 v4 == b &&
  c v1 v2 == b && c v1 v3 == b && c v1 v4 == b &&
  c v2 v3 == b && c v2 v4 == b && c v3 v4 == b

def sumListNatC {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => f a + sumListNatC t f

def sumFinNatC (n : Nat) (f : Fin n → Nat) : Nat :=
  sumListNatC (List.finRange n) f

def monoCliques5 (n : Nat) (c : Fin n → Fin n → Bool) : Nat :=
  sumFinNatC n fun v0 =>
  sumFinNatC n fun v1 => if v0.val < v1.val then
  sumFinNatC n fun v2 => if v1.val < v2.val then
  sumFinNatC n fun v3 => if v2.val < v3.val then
  sumFinNatC n fun v4 => if v3.val < v4.val && isMono5 c v0 v1 v2 v3 v4 then 1 else 0
  else 0 else 0 else 0

def choose5 (n : Nat) : Nat :=
  n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120

abbrev TargetStatement : Prop :=
  (∃ C_err : Nat, ∀ (n : Nat), 8 ≤ n →
    ∀ (c : Fin n → Fin n → Bool), IsSymmetric c →
      152415 * n * choose5 n ≤ 100000000 * n * monoCliques5 n c + C_err * choose5 n) ∧
  (∀ (a b : Nat), a * 100000000 < b * 152415 →
    ∃ N0 : Nat, ∀ (n : Nat), N0 ≤ n →
      ∀ (c : Fin n → Fin n → Bool), IsSymmetric c →
        a * choose5 n ≤ b * monoCliques5 n c)

end C89bRamseyK5
