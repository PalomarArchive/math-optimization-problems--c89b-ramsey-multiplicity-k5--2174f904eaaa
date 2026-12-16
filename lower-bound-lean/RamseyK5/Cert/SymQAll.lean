module

public import RamseyK5.Cert.PsdAll
public import RamseyK5.Cert.SymQ2
public import RamseyK5.Cert.SymQ4_0
public import RamseyK5.Cert.SymQ4_1
public import RamseyK5.Cert.SymQ4_2
public import RamseyK5.Cert.SymQ4_3
public import RamseyK5.Cert.SymQ4_4
public import RamseyK5.Cert.SymQ4_5
public import RamseyK5.Cert.SymQ4_6

@[expose] public section

namespace C89bRamseyK5.Cert

def q4SymRowFn (τ i : Nat) : Nat :=
  match τ with
  | 0 => q4Sym_0_qRow i
  | 1 => q4Sym_1_qRow i
  | 2 => q4Sym_2_qRow i
  | 3 => q4Sym_3_qRow i
  | 4 => q4Sym_4_qRow i
  | 5 => q4Sym_5_qRow i
  | 6 => q4Sym_6_qRow i
  | _ => 0

theorem hq4_sym : ∀ τ, τ < 7 → ∀ i, i < 272 → ∀ j, j < 272 → fastRowCell QBITS QSHIFT (q4RowFn τ i) j = fastRowCell QBITS QSHIFT (q4RowFn τ j) i := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact hq4_0_sym
  | 1, _ => exact hq4_1_sym
  | 2, _ => exact hq4_2_sym
  | 3, _ => exact hq4_3_sym
  | 4, _ => exact hq4_4_sym
  | 5, _ => exact hq4_5_sym
  | 6, _ => exact hq4_6_sym
  | _ + 7, hτ => omega

theorem hq4Sym_eq : ∀ τ, τ < 7 → ∀ i, i < 272 → ∀ j, j < 272 → fastRowCell QBITS_SYM QSHIFT_SYM (q4SymRowFn τ i) j = sumListInt (aut4Fn τ) (fun ρ => fastRowCell QBITS QSHIFT (q4RowFn τ (act42Fn ρ i)) (act42Fn ρ j)) := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact q4Sym_0_eq
  | 1, _ => exact q4Sym_1_eq
  | 2, _ => exact q4Sym_2_eq
  | 3, _ => exact q4Sym_3_eq
  | 4, _ => exact q4Sym_4_eq
  | 5, _ => exact q4Sym_5_eq
  | 6, _ => exact q4Sym_6_eq
  | _ + 7, hτ => omega

end C89bRamseyK5.Cert
end
