module

public import RamseyK5.Cert.TreeBase
public import RamseyK5.Cert.Tree7Shard0
public import RamseyK5.Cert.Tree7Shard1
public import RamseyK5.Cert.Tree7Shard2
public import RamseyK5.Cert.Tree7Shard3
public import RamseyK5.Cert.Tree7Shard4
public import RamseyK5.Cert.Tree7Shard5
public import RamseyK5.Cert.Tree7Shard6
public import RamseyK5.Cert.Tree7Shard7
public import RamseyK5.Cert.Tree7Shard8
public import RamseyK5.Cert.Tree7Shard9
public import RamseyK5.Cert.Tree7Shard10
public import RamseyK5.Cert.Tree7Shard11
public import RamseyK5.Cert.Tree7Shard12
public import RamseyK5.Cert.Tree7Shard13
public import RamseyK5.Cert.Tree7Shard14
public import RamseyK5.Cert.Tree7Shard15
public import RamseyK5.Cert.GraphShard0
public import RamseyK5.Cert.GraphShard1
public import RamseyK5.Cert.GraphShard2
public import RamseyK5.Cert.GraphShard3
public import RamseyK5.Cert.GraphShard4
public import RamseyK5.Cert.GraphShard5
public import RamseyK5.Cert.GraphShard6
public import RamseyK5.Cert.GraphShard7
public import RamseyK5.Cert.GraphShard8
public import RamseyK5.Cert.GraphShard9
public import RamseyK5.Cert.GraphShard10
public import RamseyK5.Cert.GraphShard11
public import RamseyK5.Cert.GraphShard12
public import RamseyK5.Cert.GraphShard13
public import RamseyK5.Cert.GraphShard14
public import RamseyK5.Cert.GraphShard15
public import RamseyK5.Cert.GraphShard16
public import RamseyK5.Cert.GraphShard17
public import RamseyK5.Cert.GraphShard18
public import RamseyK5.Cert.GraphShard19
public import RamseyK5.Cert.GraphShard20
public import RamseyK5.Cert.GraphShard21
public import RamseyK5.Cert.GraphShard22
public import RamseyK5.Cert.GraphShard23
public import RamseyK5.Cert.GraphShard24
public import RamseyK5.Cert.GraphShard25
public import RamseyK5.Cert.GraphShard26
public import RamseyK5.Cert.GraphShard27
public import RamseyK5.Cert.GraphShard28
public import RamseyK5.Cert.GraphShard29
public import RamseyK5.Cert.GraphShard30
public import RamseyK5.Cert.GraphShard31

@[expose] public section

namespace C89bRamseyK5

open C89bRamseyK5.Cert

private theorem canon7_split : canon7List = tree7Shard0.map Prod.fst ++ tree7Shard1.map Prod.fst ++ tree7Shard2.map Prod.fst ++ tree7Shard3.map Prod.fst ++ tree7Shard4.map Prod.fst ++ tree7Shard5.map Prod.fst ++ tree7Shard6.map Prod.fst ++ tree7Shard7.map Prod.fst ++ tree7Shard8.map Prod.fst ++ tree7Shard9.map Prod.fst ++ tree7Shard10.map Prod.fst ++ tree7Shard11.map Prod.fst ++ tree7Shard12.map Prod.fst ++ tree7Shard13.map Prod.fst ++ tree7Shard14.map Prod.fst ++ tree7Shard15.map Prod.fst := by decide +kernel

private theorem treeStep7 : ∀ g_c ∈ canon7List, ∀ mask, mask < 2 ^ 7 → ∃ g_n ∈ canon8List, GraphIso 8 (extendGraph 7 g_c mask) g_n := by
  intro g_c hgc mask hmask
  rw [canon7_split] at hgc
  simp only [List.mem_append] at hgc
  rcases hgc with (((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15)
  · exact tree7Shard0_sound g_c h0 mask hmask
  · exact tree7Shard1_sound g_c h1 mask hmask
  · exact tree7Shard2_sound g_c h2 mask hmask
  · exact tree7Shard3_sound g_c h3 mask hmask
  · exact tree7Shard4_sound g_c h4 mask hmask
  · exact tree7Shard5_sound g_c h5 mask hmask
  · exact tree7Shard6_sound g_c h6 mask hmask
  · exact tree7Shard7_sound g_c h7 mask hmask
  · exact tree7Shard8_sound g_c h8 mask hmask
  · exact tree7Shard9_sound g_c h9 mask hmask
  · exact tree7Shard10_sound g_c h10 mask hmask
  · exact tree7Shard11_sound g_c h11 mask hmask
  · exact tree7Shard12_sound g_c h12 mask hmask
  · exact tree7Shard13_sound g_c h13 mask hmask
  · exact tree7Shard14_sound g_c h14 mask hmask
  · exact tree7Shard15_sound g_c h15 mask hmask

private theorem canon8_cov : ∀ g, g < 2 ^ 28 → ∃ g_c ∈ canon8List, GraphIso 8 g g_c :=
  canonical_level_step (k := 7) canon7_lt canon7_cov treeStep7

private theorem hcanon_all : ∀ g_c ∈ canon8List, (TARGET : Int) + sym8 certF g_c ≤ (SCALE : Int) * (monoCliques5Mask8 g_c : Int) := by
  intro g_c hgc
  unfold canon8List at hgc
  simp only [List.mem_append] at hgc
  rcases hgc with (((((((((((((((((((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15) | h16) | h17) | h18) | h19) | h20) | h21) | h22) | h23) | h24) | h25) | h26) | h27) | h28) | h29) | h30) | h31)
  · exact graphShard0_sound g_c h0
  · exact graphShard1_sound g_c h1
  · exact graphShard2_sound g_c h2
  · exact graphShard3_sound g_c h3
  · exact graphShard4_sound g_c h4
  · exact graphShard5_sound g_c h5
  · exact graphShard6_sound g_c h6
  · exact graphShard7_sound g_c h7
  · exact graphShard8_sound g_c h8
  · exact graphShard9_sound g_c h9
  · exact graphShard10_sound g_c h10
  · exact graphShard11_sound g_c h11
  · exact graphShard12_sound g_c h12
  · exact graphShard13_sound g_c h13
  · exact graphShard14_sound g_c h14
  · exact graphShard15_sound g_c h15
  · exact graphShard16_sound g_c h16
  · exact graphShard17_sound g_c h17
  · exact graphShard18_sound g_c h18
  · exact graphShard19_sound g_c h19
  · exact graphShard20_sound g_c h20
  · exact graphShard21_sound g_c h21
  · exact graphShard22_sound g_c h22
  · exact graphShard23_sound g_c h23
  · exact graphShard24_sound g_c h24
  · exact graphShard25_sound g_c h25
  · exact graphShard26_sound g_c h26
  · exact graphShard27_sound g_c h27
  · exact graphShard28_sound g_c h28
  · exact graphShard29_sound g_c h29
  · exact graphShard30_sound g_c h30
  · exact graphShard31_sound g_c h31

theorem ramsey_k5_lower_bound : TargetStatement :=
  ramsey_k5_of_canon8_cert canon8List certF SCALE TARGET errTotal
    (by decide) (by decide) canon8_cov hpsd_cert hcanon_all

end C89bRamseyK5
end
