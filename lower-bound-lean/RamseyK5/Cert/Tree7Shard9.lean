module

public import RamseyK5.Cert.Tree7Shard9_S0
public import RamseyK5.Cert.Tree7Shard9_S1
public import RamseyK5.Cert.Tree7Shard9_S2

@[expose] public section

namespace C89bRamseyK5.Cert

def tree7Shard9 : List (Nat × List Nat) := tree7Shard9_s0 ++ tree7Shard9_s1 ++ tree7Shard9_s2
theorem tree7Shard9_sound : ∀ g_c ∈ tree7Shard9.map Prod.fst, ∀ mask, mask < 2 ^ 7 → ∃ g_n ∈ canon8List, GraphIso 8 (extendGraph 7 g_c mask) g_n := by
  intro g_c hgc mask hmask
  unfold tree7Shard9 at hgc
  simp only [List.map_append, List.mem_append] at hgc
  rcases hgc with (h0 | h1) | h2
  · exact tree7Shard9_s0_sound g_c h0 mask hmask
  · exact tree7Shard9_s1_sound g_c h1 mask hmask
  · exact tree7Shard9_s2_sound g_c h2 mask hmask

end C89bRamseyK5.Cert
end
