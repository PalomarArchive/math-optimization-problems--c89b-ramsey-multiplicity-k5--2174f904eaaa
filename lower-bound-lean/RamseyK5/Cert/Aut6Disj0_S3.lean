module

public import RamseyK5.Cert.Tables
public import RamseyK5.Cert.Aut6Disj0_S1

@[expose] public section

namespace C89bRamseyK5.Cert

def checkAut6DisjRange_0_3 (lo hi : Nat) : Bool :=
  let ps := allPerms6
  ((List.range (hi - lo)).map (· + lo)).all fun τ =>
    checkAut6DisjList activeIdx6 (rootMask6Fn τ) τ ps (aut6Fn τ)

theorem aut6_disj_chk_0_3 : checkAut6DisjRange_0_3 30 39 = true := by decide +kernel

theorem haut6_disj_0_3 (τ : Nat) (hlo : 30 ≤ τ) (hhi : τ < 39)
    (ρ : List Nat) (hρ : ρ ∈ allPerms6) (τ' : Nat) (hτ' : τ' < 78)
    (heq : relabel6 (rootMask6Fn τ) ρ = rootMask6Fn τ') : τ' = τ ∧ ρ ∈ aut6Fn τ := by
  have h1 := List.all_eq_true.mp aut6_disj_chk_0_3 τ (by
    rw [List.mem_map]; exact ⟨τ - 30, List.mem_range.mpr (by omega), by omega⟩)
  have h2 := checkAut6DisjList_sound activeIdx6 (rootMask6Fn τ) τ allPerms6 (aut6Fn τ) h1 ρ hρ (by
    rw [heq, activeIdx6_ok τ' hτ']; exact hτ')
  rw [heq, activeIdx6_ok τ' hτ'] at h2
  exact h2

end C89bRamseyK5.Cert
end
