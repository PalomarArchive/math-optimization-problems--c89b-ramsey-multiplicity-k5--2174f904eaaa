module

public import RamseyK5.Cert.Tree6Shard0
public import RamseyK5.Cert.Tree6Shard1
public import RamseyK5.Cert.Tree6Shard2
public import RamseyK5.Cert.Tree6Shard3

@[expose] public section

namespace C89bRamseyK5.Cert

theorem canon6_split : canon6List = tree6Shard0.map Prod.fst ++ tree6Shard1.map Prod.fst ++ tree6Shard2.map Prod.fst ++ tree6Shard3.map Prod.fst := by decide +kernel

theorem treeStep6 : ∀ g_c ∈ canon6List, ∀ mask, mask < 2 ^ 6 → ∃ g_n ∈ canon7List, GraphIso 7 (extendGraph 6 g_c mask) g_n := by
  intro g_c hgc mask hmask
  rw [canon6_split] at hgc
  simp only [List.mem_append] at hgc
  rcases hgc with ((h0 | h1) | h2) | h3
  · exact tree6Shard0_sound g_c h0 mask hmask
  · exact tree6Shard1_sound g_c h1 mask hmask
  · exact tree6Shard2_sound g_c h2 mask hmask
  · exact tree6Shard3_sound g_c h3 mask hmask

theorem canon7_cov : ∀ g, g < 2 ^ 21 → ∃ g_c ∈ canon7List, GraphIso 7 g g_c :=
  canonical_level_step (k := 6) canon6_lt canon6_cov treeStep6

end C89bRamseyK5.Cert
end
