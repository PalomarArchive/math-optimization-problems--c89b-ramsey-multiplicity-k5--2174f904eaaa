module

public import RamseyK5.Cert.Tables

@[expose] public section

namespace C89bRamseyK5.Cert

def checkAut6DisjRange_3 (lo hi : Nat) : Bool :=
  ((List.range (hi - lo)).map (· + lo)).all fun τ =>
    let rm := rootMask6Fn τ
    allPerms6.all fun ρ =>
      let idx := activeIdx6 (relabel6 rm ρ)
      if idx < 78 then (idx == τ) && (aut6Fn τ).contains ρ else true

theorem aut6_disj_chk_3 : checkAut6DisjRange_3 117 156 = true := by decide +kernel

theorem haut6_disj_3 (τ : Nat) (hlo : 117 ≤ τ) (hhi : τ < 156)
    (ρ : List Nat) (hρ : ρ ∈ allPerms6) (τ' : Nat) (hτ' : τ' < 78)
    (heq : relabel6 (rootMask6Fn τ) ρ = rootMask6Fn τ') : τ' = τ ∧ ρ ∈ aut6Fn τ := by
  have h1 := List.all_eq_true.mp aut6_disj_chk_3 τ (by
    rw [List.mem_map]; exact ⟨τ - 117, List.mem_range.mpr (by omega), by omega⟩)
  have h2 := List.all_eq_true.mp h1 ρ hρ
  dsimp only at h2
  rw [heq, activeIdx6_ok τ' hτ'] at h2
  simp only [hτ', ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h2
  exact h2

end C89bRamseyK5.Cert
end
