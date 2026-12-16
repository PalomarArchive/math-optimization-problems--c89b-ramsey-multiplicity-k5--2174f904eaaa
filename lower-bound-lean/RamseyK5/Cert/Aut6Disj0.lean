module

public import RamseyK5.Cert.Aut6Disj0_S0
public import RamseyK5.Cert.Aut6Disj0_S1
public import RamseyK5.Cert.Aut6Disj0_S2
public import RamseyK5.Cert.Aut6Disj0_S3

@[expose] public section

namespace C89bRamseyK5.Cert

theorem haut6_disj_0 (τ : Nat) (hlo : 0 ≤ τ) (hhi : τ < 39)
    (ρ : List Nat) (hρ : ρ ∈ allPerms6) (τ' : Nat) (hτ' : τ' < 78)
    (heq : relabel6 (rootMask6Fn τ) ρ = rootMask6Fn τ') : τ' = τ ∧ ρ ∈ aut6Fn τ := by
  by_cases h1 : τ < 10
  · exact haut6_disj_0_0 τ hlo h1 ρ hρ τ' hτ' heq
  · by_cases h2 : τ < 20
    · exact haut6_disj_0_1 τ (by omega) h2 ρ hρ τ' hτ' heq
    · by_cases h3 : τ < 30
      · exact haut6_disj_0_2 τ (by omega) h3 ρ hρ τ' hτ' heq
      · exact haut6_disj_0_3 τ (by omega) hhi ρ hρ τ' hτ' heq

end C89bRamseyK5.Cert
end
