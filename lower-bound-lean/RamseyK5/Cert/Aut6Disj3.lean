module

public import RamseyK5.Cert.Aut6Disj3_S0
public import RamseyK5.Cert.Aut6Disj3_S1
public import RamseyK5.Cert.Aut6Disj3_S2
public import RamseyK5.Cert.Aut6Disj3_S3

@[expose] public section

namespace C89bRamseyK5.Cert

theorem haut6_disj_3 (τ : Nat) (hlo : 117 ≤ τ) (hhi : τ < 156)
    (ρ : List Nat) (hρ : ρ ∈ allPerms6) (τ' : Nat) (hτ' : τ' < 78)
    (heq : relabel6 (rootMask6Fn τ) ρ = rootMask6Fn τ') : τ' = τ ∧ ρ ∈ aut6Fn τ := by
  by_cases h1 : τ < 127
  · exact haut6_disj_3_0 τ hlo h1 ρ hρ τ' hτ' heq
  · by_cases h2 : τ < 137
    · exact haut6_disj_3_1 τ (by omega) h2 ρ hρ τ' hτ' heq
    · by_cases h3 : τ < 147
      · exact haut6_disj_3_2 τ (by omega) h3 ρ hρ τ' hτ' heq
      · exact haut6_disj_3_3 τ (by omega) hhi ρ hρ τ' hτ' heq

end C89bRamseyK5.Cert
end
