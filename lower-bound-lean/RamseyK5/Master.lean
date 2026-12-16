module

public import RamseyK5.Core
public import RamseyK5.CliqueAveraging
public import RamseyK5.CanonicalTree


@[expose] public section

namespace C89bRamseyK5


theorem dvd_120_falling5 (n : Nat) : 120 * choose5 n = falling n 5 := by
  have hdef : falling n 5 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
    simp only [falling, Nat.mul_one]
    have h1 : n - 1 - 1 = n - 2 := by omega
    have h2 : n - 2 - 1 = n - 3 := by omega
    have h3 : n - 3 - 1 = n - 4 := by omega
    rw [h1, h2, h3]; grind
  rw [hdef, choose5]
  suffices hdvd : (n * (n - 1) * (n - 2) * (n - 3) * (n - 4)) % 120 = 0 by
    have := Nat.div_add_mod (n * (n - 1) * (n - 2) * (n - 3) * (n - 4)) 120
    omega
  by_cases hn : n < 4
  · have hzero : n * (n - 1) * (n - 2) * (n - 3) * (n - 4) = 0 := by
      have : n - 4 = 0 := by omega
      rw [this, Nat.mul_zero]
    rw [hzero]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have hsub : k + 4 - 1 = k + 3 ∧ k + 4 - 2 = k + 2 ∧ k + 4 - 3 = k + 1 ∧ k + 4 - 4 = k := by omega
    rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2]
    have hmul_congr : ∀ a b c d : Nat, a % 120 = c % 120 → b % 120 = d % 120 →
        (a * b) % 120 = (c * d) % 120 := fun a b c d h1 h2 => by
      rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]
    have hm (a : Nat) : (k + a) % 120 = (k % 120 + a) % 120 := by omega
    have hmod_eq : ((k + 4) * (k + 3) * (k + 2) * (k + 1) * k) % 120 =
        (((k % 120) + 4) * ((k % 120) + 3) * ((k % 120) + 2) * ((k % 120) + 1) * (k % 120)) % 120 := by
      apply hmul_congr _ _ _ _ _ (by omega)
      apply hmul_congr _ _ _ _ _ (hm 1)
      apply hmul_congr _ _ _ _ _ (hm 2)
      exact hmul_congr _ _ _ _ (hm 4) (hm 3)
    rw [hmod_eq]
    have hlt : k % 120 < 120 := Nat.mod_lt k (by omega)
    have hchk : ∀ r : Fin 120, ((r.val + 4) * (r.val + 3) * (r.val + 2) * (r.val + 1) * r.val) % 120 = 0 := by
      decide
    exact hchk ⟨k % 120, hlt⟩

theorem falling8_eq_choose5 (n : Nat) :
    falling n 8 = 120 * choose5 n * falling (n - 5) 3 := by
  have h8 : 8 = 5 + 3 := rfl
  rw [h8, falling_split n 5 3, dvd_120_falling5 n]


theorem isMono5_iff_all_pairs {n : Nat} (c : Fin n → Fin n → Bool) (hsym : IsSymmetric c)
    {v0 v1 v2 v3 v4 : Fin n} (hnd : [v0, v1, v2, v3, v4].Nodup) :
    isMono5 c v0 v1 v2 v3 v4 = true ↔
      ∃ b : Bool, ∀ u ∈ [v0, v1, v2, v3, v4], ∀ w ∈ [v0, v1, v2, v3, v4], u ≠ w → c u w = b := by
  have hne : v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧
             v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧
             v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2,
           hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2,
           hnd.2.2.1.1, hnd.2.2.1.2, hnd.2.2.2.1⟩
  unfold isMono5
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h02, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
    refine ⟨c v0 v1, fun u hu w hw huw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hw
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl huw
    · rfl
    · exact h02
    · exact h03
    · exact h04
    · rw [hsym]
    · exact absurd rfl huw
    · exact h12
    · exact h13
    · exact h14
    · rw [hsym]; exact h02
    · rw [hsym]; exact h12
    · exact absurd rfl huw
    · exact h23
    · exact h24
    · rw [hsym]; exact h03
    · rw [hsym]; exact h13
    · rw [hsym]; exact h23
    · exact absurd rfl huw
    · exact h34
    · rw [hsym]; exact h04
    · rw [hsym]; exact h14
    · rw [hsym]; exact h24
    · rw [hsym]; exact h34
    · exact absurd rfl huw
  · rintro ⟨b, hb⟩
    have h01 : c v0 v1 = b := hb v0 (by simp) v1 (by simp) hne.1
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [h01]; exact hb v0 (by simp) v2 (by simp) hne.2.1
    · rw [h01]; exact hb v0 (by simp) v3 (by simp) hne.2.2.1
    · rw [h01]; exact hb v0 (by simp) v4 (by simp) hne.2.2.2.1
    · rw [h01]; exact hb v1 (by simp) v2 (by simp) hne.2.2.2.2.1
    · rw [h01]; exact hb v1 (by simp) v3 (by simp) hne.2.2.2.2.2.1
    · rw [h01]; exact hb v1 (by simp) v4 (by simp) hne.2.2.2.2.2.2.1
    · rw [h01]; exact hb v2 (by simp) v3 (by simp) hne.2.2.2.2.2.2.2.1
    · rw [h01]; exact hb v2 (by simp) v4 (by simp) hne.2.2.2.2.2.2.2.2.1
    · rw [h01]; exact hb v3 (by simp) v4 (by simp) hne.2.2.2.2.2.2.2.2.2

theorem isMono5_perm_eq {n : Nat} (c : Fin n → Fin n → Bool) (hsym : IsSymmetric c)
    {u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : Fin n}
    (hndu : [u0, u1, u2, u3, u4].Nodup) (hndv : [v0, v1, v2, v3, v4].Nodup)
    (heq : ∀ x, x ∈ [u0, u1, u2, u3, u4] ↔ x ∈ [v0, v1, v2, v3, v4]) :
    isMono5 c u0 u1 u2 u3 u4 = isMono5 c v0 v1 v2 v3 v4 := by
  apply Bool.eq_iff_iff.mpr
  rw [isMono5_iff_all_pairs c hsym hndu, isMono5_iff_all_pairs c hsym hndv]
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, fun x hx y hy hxy => hb x ((heq x).mpr hx) y ((heq y).mpr hy) hxy⟩
  · rintro ⟨b, hb⟩; exact ⟨b, fun x hx y hy hxy => hb x ((heq x).mp hx) y ((heq y).mp hy) hxy⟩


def isMono5Mask (g i0 i1 i2 i3 i4 : Nat) : Bool :=
  let b := hasEdge g i0 i1
  hasEdge g i0 i2 == b && hasEdge g i0 i3 == b && hasEdge g i0 i4 == b &&
  hasEdge g i1 i2 == b && hasEdge g i1 i3 == b && hasEdge g i1 i4 == b &&
  hasEdge g i2 i3 == b && hasEdge g i2 i4 == b && hasEdge g i3 i4 == b

def tuples5of8 : List (Nat × Nat × Nat × Nat × Nat) :=
  (List.range 8).flatMap fun i0 =>
  (List.range 8).flatMap fun i1 => if i0 < i1 then
  (List.range 8).flatMap fun i2 => if i1 < i2 then
  (List.range 8).flatMap fun i3 => if i2 < i3 then
  (List.range 8).flatMap fun i4 => if i3 < i4 then [(i0, i1, i2, i3, i4)] else []
  else [] else [] else []

theorem tuples5of8_length : tuples5of8.length = 56 := by decide

def monoCliques5Mask8 (g : Nat) : Nat :=
  sumListNat tuples5of8 fun t =>
    if isMono5Mask g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 then 1 else 0

def inducedMask8 {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool) (φ : List (Fin n)) : Nat :=
  let v : Nat → Fin n := fun i => φ.getD i ⟨0, hn⟩
  buildBits (fun b =>
    match b with
    | 0 => c (v 0) (v 1)
    | 1 => c (v 0) (v 2) | 2 => c (v 1) (v 2)
    | 3 => c (v 0) (v 3) | 4 => c (v 1) (v 3) | 5 => c (v 2) (v 3)
    | 6 => c (v 0) (v 4) | 7 => c (v 1) (v 4) | 8 => c (v 2) (v 4) | 9 => c (v 3) (v 4)
    | 10 => c (v 0) (v 5) | 11 => c (v 1) (v 5) | 12 => c (v 2) (v 5) | 13 => c (v 3) (v 5) | 14 => c (v 4) (v 5)
    | 15 => c (v 0) (v 6) | 16 => c (v 1) (v 6) | 17 => c (v 2) (v 6) | 18 => c (v 3) (v 6) | 19 => c (v 4) (v 6) | 20 => c (v 5) (v 6)
    | 21 => c (v 0) (v 7) | 22 => c (v 1) (v 7) | 23 => c (v 2) (v 7) | 24 => c (v 3) (v 7) | 25 => c (v 4) (v 7) | 26 => c (v 5) (v 7) | 27 => c (v 6) (v 7)
    | _ => false) 28

theorem inducedMask8_lt {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool) (φ : List (Fin n)) :
    inducedMask8 hn c φ < 2 ^ 28 :=
  buildBits_lt _ 28

theorem hasEdge_inducedMask8 {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool) (hsym : IsSymmetric c)
    (φ : List (Fin n)) {i j : Nat} (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
    hasEdge (inducedMask8 hn c φ) i j = c (φ.getD i ⟨0, hn⟩) (φ.getD j ⟨0, hn⟩) := by
  unfold hasEdge inducedMask8
  have hlt : edgeBit i j < 28 := edgeBit_lt_tri hi hj hij
  rw [testBit_buildBits _ 28 (edgeBit i j) hlt]
  match i, j, hi, hj, hij with
  | 0, 1, _, _, _ => rfl | 1, 0, _, _, _ => exact (hsym _ _).symm
  | 0, 2, _, _, _ => rfl | 2, 0, _, _, _ => exact (hsym _ _).symm
  | 1, 2, _, _, _ => rfl | 2, 1, _, _, _ => exact (hsym _ _).symm
  | 0, 3, _, _, _ => rfl | 3, 0, _, _, _ => exact (hsym _ _).symm
  | 1, 3, _, _, _ => rfl | 3, 1, _, _, _ => exact (hsym _ _).symm
  | 2, 3, _, _, _ => rfl | 3, 2, _, _, _ => exact (hsym _ _).symm
  | 0, 4, _, _, _ => rfl | 4, 0, _, _, _ => exact (hsym _ _).symm
  | 1, 4, _, _, _ => rfl | 4, 1, _, _, _ => exact (hsym _ _).symm
  | 2, 4, _, _, _ => rfl | 4, 2, _, _, _ => exact (hsym _ _).symm
  | 3, 4, _, _, _ => rfl | 4, 3, _, _, _ => exact (hsym _ _).symm
  | 0, 5, _, _, _ => rfl | 5, 0, _, _, _ => exact (hsym _ _).symm
  | 1, 5, _, _, _ => rfl | 5, 1, _, _, _ => exact (hsym _ _).symm
  | 2, 5, _, _, _ => rfl | 5, 2, _, _, _ => exact (hsym _ _).symm
  | 3, 5, _, _, _ => rfl | 5, 3, _, _, _ => exact (hsym _ _).symm
  | 4, 5, _, _, _ => rfl | 5, 4, _, _, _ => exact (hsym _ _).symm
  | 0, 6, _, _, _ => rfl | 6, 0, _, _, _ => exact (hsym _ _).symm
  | 1, 6, _, _, _ => rfl | 6, 1, _, _, _ => exact (hsym _ _).symm
  | 2, 6, _, _, _ => rfl | 6, 2, _, _, _ => exact (hsym _ _).symm
  | 3, 6, _, _, _ => rfl | 6, 3, _, _, _ => exact (hsym _ _).symm
  | 4, 6, _, _, _ => rfl | 6, 4, _, _, _ => exact (hsym _ _).symm
  | 5, 6, _, _, _ => rfl | 6, 5, _, _, _ => exact (hsym _ _).symm
  | 0, 7, _, _, _ => rfl | 7, 0, _, _, _ => exact (hsym _ _).symm
  | 1, 7, _, _, _ => rfl | 7, 1, _, _, _ => exact (hsym _ _).symm
  | 2, 7, _, _, _ => rfl | 7, 2, _, _, _ => exact (hsym _ _).symm
  | 3, 7, _, _, _ => rfl | 7, 3, _, _, _ => exact (hsym _ _).symm
  | 4, 7, _, _, _ => rfl | 7, 4, _, _, _ => exact (hsym _ _).symm
  | 5, 7, _, _, _ => rfl | 7, 5, _, _, _ => exact (hsym _ _).symm
  | 6, 7, _, _, _ => rfl | 7, 6, _, _, _ => exact (hsym _ _).symm
  | 0, 0, _, _, h => exact absurd rfl h | 1, 1, _, _, h => exact absurd rfl h
  | 2, 2, _, _, h => exact absurd rfl h | 3, 3, _, _, h => exact absurd rfl h
  | 4, 4, _, _, h => exact absurd rfl h | 5, 5, _, _, h => exact absurd rfl h
  | 6, 6, _, _, h => exact absurd rfl h | 7, 7, _, _, h => exact absurd rfl h
  | _ + 8, _, hi, _, _ => omega
  | _, _ + 8, _, hj, _ => omega

theorem isMono5Mask_inducedMask8 {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool) (hsym : IsSymmetric c)
    (φ : List (Fin n)) {i0 i1 i2 i3 i4 : Nat}
    (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (h34 : i3 < i4) (h48 : i4 < 8) :
    isMono5Mask (inducedMask8 hn c φ) i0 i1 i2 i3 i4 =
      isMono5 c (φ.getD i0 ⟨0, hn⟩) (φ.getD i1 ⟨0, hn⟩) (φ.getD i2 ⟨0, hn⟩)
                (φ.getD i3 ⟨0, hn⟩) (φ.getD i4 ⟨0, hn⟩) := by
  unfold isMono5Mask isMono5
  repeat rw [hasEdge_inducedMask8 hn c hsym φ (by omega) (by omega) (by omega)]

def permTuple5 (i0 i1 i2 i3 i4 : Nat) : List Nat :=
  let chosen := [i0, i1, i2, i3, i4]
  let rest := (List.range 8).filter (fun x => !(chosen.contains x))
  chosen ++ rest

def permList8 {α : Type} (v0 : α) (p : List Nat) (φ : List α) : List α :=
  p.map fun idx => φ.getD idx v0

def IsPerm8 (p pInv : List Nat) : Prop :=
  p.length = 8 ∧ pInv.length = 8 ∧
  (∀ i < 8, p.getD i 0 < 8) ∧
  (∀ i < 8, pInv.getD i 0 < 8) ∧
  (∀ i < 8, pInv.getD (p.getD i 0) 0 = i) ∧
  (∀ i < 8, p.getD (pInv.getD i 0) 0 = i)

theorem list_getD_eq_getElem {α : Type} (l : List α) (i : Nat) (h : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD, h]

theorem permList8_mem_injTuples {n : Nat} (hn : 0 < n) {p pInv : List Nat} (hp : IsPerm8 p pInv)
    {φ : List (Fin n)} (hφ : φ ∈ injTuples n 8) :
    permList8 ⟨0, hn⟩ p φ ∈ injTuples n 8 := by
  rcases hp with ⟨hpl, hpil, hpb, hpib, hpL, hpR⟩
  have hmem := (injFrom_mem_iff 8 (List.nodup_finRange n) φ).mp hφ
  apply (injFrom_mem_iff 8 (List.nodup_finRange n) _).mpr
  refine ⟨by simp [permList8, hpl], ?_, fun x _ => List.mem_finRange x⟩
  have hget : ∀ (i : Nat) (hi : i < 8), φ.getD i ⟨0, hn⟩ = φ[i]'(by omega) :=
    fun i hi => list_getD_eq_getElem φ i (by omega) ⟨0, hn⟩
  have hp_nd : p.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    have hi8 : i < 8 := by omega
    have hj8 : j < 8 := by omega
    have hv : p.getD i 0 = p.getD j 0 := by
      rw [list_getD_eq_getElem p i hi 0, list_getD_eq_getElem p j hj 0, heq]
    have := congrArg (fun x => pInv.getD x 0) hv
    rw [hpL i hi8, hpL j hj8] at this
    omega
  apply nodup_map_of_inj_on hp_nd
  intro a ha b hb hab
  have ha8 : a < 8 := by
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
    rw [← list_getD_eq_getElem p ia hia 0]; exact hpb ia (by omega)
  have hb8 : b < 8 := by
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
    rw [← list_getD_eq_getElem p ib hib 0]; exact hpb ib (by omega)
  rw [hget a ha8, hget b hb8] at hab
  by_cases hne : a = b
  · exact hne
  · exfalso
    have hpw := List.pairwise_iff_getElem.mp hmem.2.1
    by_cases hlt : a < b
    · exact hpw a b (by omega) (by omega) hlt hab
    · have hgt : b < a := by omega
      exact hpw b a (by omega) (by omega) hgt hab.symm

theorem permList8_inv {n : Nat} (hn : 0 < n) {p pInv : List Nat} (hp : IsPerm8 p pInv)
    {φ : List (Fin n)} (hφ : φ.length = 8) :
    permList8 ⟨0, hn⟩ pInv (permList8 ⟨0, hn⟩ p φ) = φ := by
  rcases hp with ⟨hpl, hpil, hpb, hpib, hpL, hpR⟩
  apply List.ext_getElem
  · simp [permList8, hpil, hφ]
  · intro i hi1 hi2
    have hi8 : i < 8 := by omega
    have hi_inv : i < pInv.length := by omega
    simp only [permList8, List.getElem_map]
    have hidx_eq : pInv[i]'hi_inv = pInv.getD i 0 := (list_getD_eq_getElem pInv i hi_inv 0).symm
    have hidx_lt : pInv[i]'hi_inv < 8 := by rw [hidx_eq]; exact hpib i hi8
    have hidx_lt_p : pInv[i]'hi_inv < (p.map fun idx => φ.getD idx ⟨0, hn⟩).length := by
      simp [hpl, hidx_lt]
    rw [list_getD_eq_getElem _ _ hidx_lt_p ⟨0, hn⟩, List.getElem_map]
    have hp_get : p[pInv[i]'hi_inv]'(by omega) = p.getD (pInv.getD i 0) 0 := by
      rw [← list_getD_eq_getElem p (pInv[i]'hi_inv) (by omega) 0, hidx_eq]
    rw [hp_get, hpR i hi8, list_getD_eq_getElem φ i hi2 ⟨0, hn⟩]

theorem sum_injTuples8_perm {n : Nat} (hn : 0 < n) {p pInv : List Nat} (hp : IsPerm8 p pInv)
    (f : List (Fin n) → Nat) :
    sumListNat (injTuples n 8) (fun φ => f (permList8 ⟨0, hn⟩ p φ)) =
    sumListNat (injTuples n 8) f := by
  have hp_sym : IsPerm8 pInv p := ⟨hp.2.1, hp.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.2, hp.2.2.2.2.1⟩
  have hnd : (injTuples n 8).Nodup := injFrom_nodup 8 (List.nodup_finRange n)
  exact sumListNat_bij hnd hnd
    (permList8 ⟨0, hn⟩ p) (permList8 ⟨0, hn⟩ pInv)
    (fun φ hφ => permList8_mem_injTuples hn hp hφ)
    (fun φ hφ => permList8_mem_injTuples hn hp_sym hφ)
    (fun φ hφ => permList8_inv hn hp ((injFrom_mem_iff 8 (List.nodup_finRange n) φ).mp hφ).1)
    (fun φ hφ => permList8_inv hn hp_sym ((injFrom_mem_iff 8 (List.nodup_finRange n) φ).mp hφ).1)
    f


def isMono5List {n : Nat} (c : Fin n → Fin n → Bool) : List (Fin n) → Nat
  | [v0, v1, v2, v3, v4] => if isMono5 c v0 v1 v2 v3 v4 then 1 else 0
  | _ => 0

def orderedMono5 (n : Nat) (c : Fin n → Fin n → Bool) : Nat :=
  sumListNat (injTuples n 5) (isMono5List c)

def invPerm8 (p : List Nat) : List Nat :=
  (List.range 8).map fun v =>
    match p.findIdx? (fun x => x == v) with
    | some idx => idx
    | none => 0

theorem all_tuples5of8_valid :
    tuples5of8.all (fun t =>
      let p := permTuple5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
      let q := invPerm8 p
      t.1 < t.2.1 && t.2.1 < t.2.2.1 && t.2.2.1 < t.2.2.2.1 && t.2.2.2.1 < t.2.2.2.2 && t.2.2.2.2 < 8 &&
      p.length == 8 && q.length == 8 &&
      (List.range 8).all (fun i =>
        p.getD i 0 < 8 && q.getD i 0 < 8 &&
        q.getD (p.getD i 0) 0 == i && p.getD (q.getD i 0) 0 == i) &&
      p.getD 0 0 == t.1 && p.getD 1 0 == t.2.1 && p.getD 2 0 == t.2.2.1 &&
      p.getD 3 0 == t.2.2.2.1 && p.getD 4 0 == t.2.2.2.2) = true := by
  decide

theorem sum_injTuples8_prefix5 {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool) :
    sumListNat (injTuples n 8) (fun φ =>
      if isMono5 c (φ.getD 0 ⟨0, hn⟩) (φ.getD 1 ⟨0, hn⟩) (φ.getD 2 ⟨0, hn⟩)
                   (φ.getD 3 ⟨0, hn⟩) (φ.getD 4 ⟨0, hn⟩) then 1 else 0) =
    orderedMono5 n c * falling (n - 5) 3 := by
  have h8 : 8 = 5 + 3 := rfl
  unfold injTuples orderedMono5
  rw [h8, injFrom_add 5 3 (List.finRange n)]
  have hflat : ∀ {α β : Type} (l : List α) (g : α → List β) (f : β → Nat),
      sumListNat (l.flatMap g) f = sumListNat l (fun a => sumListNat (g a) f) := by
    intro α β l g f; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, sumListNat]
      have happ : ∀ (xs ys : List β), sumListNat (xs ++ ys) f = sumListNat xs f + sumListNat ys f := by
        intro xs ys; induction xs with
        | nil => simp [sumListNat]
        | cons x tx ihx => simp only [List.cons_append, sumListNat, ihx]; omega
      rw [happ, ih]
  rw [hflat, ← sumListNat_mul_right]
  apply sumListNat_congr
  intro u hu
  obtain ⟨hul, _, _⟩ := (injFrom_mem_iff 5 (List.nodup_finRange n) u).mp hu
  rw [sumListNat_map_nat]
  have hconst : ∀ v ∈ injFrom 3 (eraseList (List.finRange n) u),
      (if isMono5 c ((u ++ v).getD 0 ⟨0, hn⟩) ((u ++ v).getD 1 ⟨0, hn⟩) ((u ++ v).getD 2 ⟨0, hn⟩)
                    ((u ++ v).getD 3 ⟨0, hn⟩) ((u ++ v).getD 4 ⟨0, hn⟩) then 1 else 0) =
      isMono5List c u := by
    intro v _
    match u, hul with
    | [v0, v1, v2, v3, v4], _ => rfl
  rw [sumListNat_congr _ _ _ hconst, sumListNat_const, injFrom_length]
  have hlen_er : ∀ {k : Nat} {ls : List (Fin n)} {xs : List (Fin n)},
      xs ∈ injFrom k ls → (eraseList ls xs).length = ls.length - k := by
    intro k; induction k with
    | zero => intro ls xs hxs; simp [injFrom] at hxs; subst hxs; simp [eraseList]
    | succ k ih =>
      intro ls xs hxs
      simp only [injFrom, List.mem_flatMap, List.mem_map] at hxs
      rcases hxs with ⟨x, hx, ys, hys, rfl⟩
      simp only [eraseList]; rw [ih hys, length_erase_of_mem hx]; omega
  rw [hlen_er hu, List.length_finRange, Nat.mul_comm]

theorem sum_injTuples8_monoCliques5Mask8 {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) :
    sumListNat (injTuples n 8) (fun φ => monoCliques5Mask8 (inducedMask8 hn c φ)) =
    56 * (orderedMono5 n c * falling (n - 5) 3) := by
  unfold monoCliques5Mask8
  rw [sumListNat_comm]
  have hterm : ∀ t ∈ tuples5of8,
      sumListNat (injTuples n 8) (fun φ =>
        if isMono5Mask (inducedMask8 hn c φ) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 then 1 else 0) =
      orderedMono5 n c * falling (n - 5) 3 := by
    intro t ht
    have hval := List.all_eq_true.mp all_tuples5of8_valid t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, h48⟩, hpl⟩, hql⟩, hall⟩, hp0⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩ := hval
    let p := permTuple5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
    let q := invPerm8 p
    have hp : IsPerm8 p q := by
      refine ⟨hpl, hql, ?_, ?_, ?_, ?_⟩
      · intro i hi; have h := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact h.1.1.1
      · intro i hi; have h := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact h.1.1.2
      · intro i hi; have h := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact h.1.2
      · intro i hi; have h := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact h.2
    have hrew : ∀ φ ∈ injTuples n 8,
        (if isMono5Mask (inducedMask8 hn c φ) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 then 1 else 0) =
        (if isMono5 c ((permList8 ⟨0, hn⟩ p φ).getD 0 ⟨0, hn⟩)
                      ((permList8 ⟨0, hn⟩ p φ).getD 1 ⟨0, hn⟩)
                      ((permList8 ⟨0, hn⟩ p φ).getD 2 ⟨0, hn⟩)
                      ((permList8 ⟨0, hn⟩ p φ).getD 3 ⟨0, hn⟩)
                      ((permList8 ⟨0, hn⟩ p φ).getD 4 ⟨0, hn⟩) then 1 else 0) := by
      intro φ _
      rw [isMono5Mask_inducedMask8 hn c hsym φ h01 h12 h23 h34 h48]
      have hget (k : Nat) (hk : k < 8) :
          (permList8 ⟨0, hn⟩ p φ).getD k ⟨0, hn⟩ = φ.getD (p.getD k 0) ⟨0, hn⟩ := by
        have hkp : k < p.length := by dsimp only [p]; omega
        have hk' : k < (permList8 ⟨0, hn⟩ p φ).length := by simp [permList8, hkp]
        rw [list_getD_eq_getElem _ k hk']
        simp only [permList8, List.getElem_map]
        rw [← list_getD_eq_getElem p k hkp 0]
      rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega), hget 4 (by omega),
          hp0, hp1, hp2, hp3, hp4]
    rw [sumListNat_congr _ _ _ hrew]
    exact (sum_injTuples8_perm hn hp (fun ψ =>
      if isMono5 c (ψ.getD 0 ⟨0, hn⟩) (ψ.getD 1 ⟨0, hn⟩) (ψ.getD 2 ⟨0, hn⟩)
                   (ψ.getD 3 ⟨0, hn⟩) (ψ.getD 4 ⟨0, hn⟩) then 1 else 0)).trans
      (sum_injTuples8_prefix5 hn c)
  rw [sumListNat_congr _ _ _ hterm, sumListNat_const, tuples5of8_length]


def strict5 (n : Nat) : List (List (Fin n)) :=
  (List.finRange n).flatMap fun v0 =>
  (List.finRange n).flatMap fun v1 => if v0.val < v1.val then
  (List.finRange n).flatMap fun v2 => if v1.val < v2.val then
  (List.finRange n).flatMap fun v3 => if v2.val < v3.val then
  (List.finRange n).flatMap fun v4 => if v3.val < v4.val then [[v0, v1, v2, v3, v4]] else []
  else [] else [] else []

def insertFin {n : Nat} (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | a :: t => if x.val < a.val then x :: a :: t else a :: insertFin x t

def sortFin {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | x :: t => insertFin x (sortFin t)

def IsStrictInc {n : Nat} : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a.val < b.val ∧ IsStrictInc (b :: t)

theorem insertFin_mem {n : Nat} (x : Fin n) (l : List (Fin n)) (y : Fin n) :
    y ∈ insertFin x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertFin]
  | cons a t ih =>
    unfold insertFin
    by_cases h : x.val < a.val
    · simp [h]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun | .inl ha => .inr (.inl ha) | .inr (.inl hx) => .inl hx | .inr (.inr ht) => .inr (.inr ht),
             fun | .inl hx => .inr (.inl hx) | .inr (.inl ha) => .inl ha | .inr (.inr ht) => .inr (.inr ht)⟩

theorem sortFin_mem {n : Nat} (l : List (Fin n)) (y : Fin n) :
    y ∈ sortFin l ↔ y ∈ l := by
  induction l with
  | nil => simp [sortFin]
  | cons a t ih =>
    simp only [sortFin, insertFin_mem, List.mem_cons, ih]

theorem insertFin_length {n : Nat} (x : Fin n) (l : List (Fin n)) :
    (insertFin x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold insertFin
    by_cases h : x.val < a.val <;> simp [h, ih]

theorem sortFin_length {n : Nat} (l : List (Fin n)) :
    (sortFin l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sortFin, insertFin_length, ih]

theorem insertFin_strictInc {n : Nat} {x : Fin n} {l : List (Fin n)}
    (hl : IsStrictInc l) (hnot : x ∉ l) : IsStrictInc (insertFin x l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    unfold insertFin
    have hxa : x ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hxt : x ∉ t := fun h => hnot (List.mem_cons_of_mem a h)
    by_cases h : x.val < a.val
    · simp only [h, ↓reduceIte]
      exact ⟨h, hl⟩
    · simp only [h, ↓reduceIte]
      have hax : a.val < x.val := by
        have hne : x.val ≠ a.val := fun hv => hxa (Fin.ext hv)
        omega
      cases t with
      | nil => exact ⟨hax, trivial⟩
      | cons b t' =>
        unfold insertFin
        by_cases hxb : x.val < b.val
        · simp only [hxb, ↓reduceIte]
          exact ⟨hax, hxb, hl.2⟩
        · simp only [hxb, ↓reduceIte]
          refine ⟨hl.1, ?_⟩
          have hsub := ih hl.2 hxt
          unfold insertFin at hsub
          simp only [hxb, ↓reduceIte] at hsub
          exact hsub

theorem sortFin_strictInc {n : Nat} {l : List (Fin n)} (hnd : l.Nodup) :
    IsStrictInc (sortFin l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    apply insertFin_strictInc (ih hnd.2)
    intro hmem
    exact hnd.1 ((sortFin_mem t a).mp hmem)

theorem strictInc_head_lt_mem {n : Nat} {a : Fin n} {t : List (Fin n)}
    (hs : IsStrictInc (a :: t)) {x : Fin n} (hx : x ∈ t) : a.val < x.val := by
  induction t generalizing a with
  | nil => cases hx
  | cons b t' ih =>
    cases hx with
    | head => exact hs.1
    | tail _ h' => exact Nat.lt_trans hs.1 (ih hs.2 h')

theorem strictInc_eq_of_mem_iff {n : Nat} {l1 l2 : List (Fin n)}
    (h1 : IsStrictInc l1) (h2 : IsStrictInc l2) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b t2 => cases (heq b).mpr (List.mem_cons_self ..)
  | cons a t1 ih =>
    cases l2 with
    | nil => cases (heq a).mp (List.mem_cons_self ..)
    | cons b t2 =>
      have hab : a = b := by
        have ha2 := (heq a).mp (List.mem_cons_self ..)
        have hb1 := (heq b).mpr (List.mem_cons_self ..)
        cases ha2 with
        | head => rfl
        | tail _ ha_t2 =>
          cases hb1 with
          | head => rfl
          | tail _ hb_t1 =>
            have hlt1 := strictInc_head_lt_mem h1 hb_t1
            have hlt2 := strictInc_head_lt_mem h2 ha_t2
            omega
      subst hab
      congr 1
      have ht1 : IsStrictInc t1 := by cases t1 with | nil => trivial | cons _ _ => exact h1.2
      have ht2 : IsStrictInc t2 := by cases t2 with | nil => trivial | cons _ _ => exact h2.2
      apply ih ht1 ht2
      intro x
      constructor
      · intro hxt1
        have hxa : x ≠ a := fun h => by subst h; have := strictInc_head_lt_mem h1 hxt1; omega
        cases (heq x).mp (List.mem_cons_of_mem a hxt1) with
        | head => exact absurd rfl hxa
        | tail _ h' => exact h'
      · intro hxt2
        have hxa : x ≠ a := fun h => by subst h; have := strictInc_head_lt_mem h2 hxt2; omega
        cases (heq x).mpr (List.mem_cons_of_mem a hxt2) with
        | head => exact absurd rfl hxa
        | tail _ h' => exact h'

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun heq => h1.1 (by rw [← heq]; exact hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih h1.2 (h2.erase a) hsub'
    have her := length_erase_of_mem ha2
    have hpos : 0 < l2.length := List.length_pos_of_mem ha2
    simp only [List.length_cons]
    omega

theorem strictInc_nodup {n : Nat} {l : List (Fin n)} (hs : IsStrictInc l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hat
      have hlt := strictInc_head_lt_mem hs hat
      omega
    · cases t with
      | nil => simp
      | cons b t' => exact ih hs.2

theorem sumListNat_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    sumListNat (l.flatMap g) f = sumListNat l (fun a => sumListNat (g a) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, sumListNat]
    have happ : ∀ (xs ys : List β), sumListNat (xs ++ ys) f = sumListNat xs f + sumListNat ys f := by
      intro xs ys; induction xs with
      | nil => simp [sumListNat]
      | cons x tx ihx => simp only [List.cons_append, sumListNat, ihx]; omega
    rw [happ, ih]

theorem sumListNatC_eq_sumListNat {α : Type} (l : List α) (f : α → Nat) :
    sumListNatC l f = sumListNat l f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumListNatC, sumListNat, ih]

theorem strict5_nodup (n : Nat) : (strict5 n).Nodup := by
  unfold strict5
  have hnd := List.nodup_finRange n
  apply nodup_flatMap_of hnd
  · intro v0 _
    apply nodup_flatMap_of hnd
    · intro v1 _; split
      · apply nodup_flatMap_of hnd
        · intro v2 _; split
          · apply nodup_flatMap_of hnd
            · intro v3 _; split
              · apply nodup_flatMap_of hnd
                · intro v4 _; split <;> simp
                · intro a _ b _ hab xs ha hb
                  split at ha <;> split at hb <;> simp_all
              · simp
            · intro a _ b _ hab xs ha hb
              split at ha <;> split at hb <;> simp only [List.not_mem_nil, List.mem_flatMap] at ha hb
              rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
              split at ha <;> split at hb <;> simp_all
          · simp
        · intro a _ b _ hab xs ha hb
          split at ha <;> split at hb <;> simp only [List.not_mem_nil, List.mem_flatMap] at ha hb
          rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
          split at ha <;> split at hb <;> simp only [List.not_mem_nil, List.mem_flatMap] at ha hb
          rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
          split at ha <;> split at hb <;> simp_all
      · simp
    · intro a _ b _ hab xs ha hb
      split at ha <;> split at hb <;> simp only [List.not_mem_nil, List.mem_flatMap] at ha hb
      rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
      split at ha <;> split at hb <;> simp only [List.not_mem_nil, List.mem_flatMap] at ha hb
      rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
      split at ha <;> split at hb <;> simp only [List.not_mem_nil, List.mem_flatMap] at ha hb
      rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
      split at ha <;> split at hb <;> simp_all
  · intro a _ b _ hab xs ha hb
    simp only [List.mem_flatMap] at ha hb
    rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
    split at ha <;> split at hb <;> simp only [List.not_mem_nil, List.mem_flatMap] at ha hb
    rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
    split at ha <;> split at hb <;> simp only [List.not_mem_nil, List.mem_flatMap] at ha hb
    rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
    split at ha <;> split at hb <;> simp only [List.not_mem_nil, List.mem_flatMap] at ha hb
    rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
    split at ha <;> split at hb <;> simp_all

theorem strict5_mem_iff (n : Nat) (l : List (Fin n)) :
    l ∈ strict5 n ↔ l.length = 5 ∧ IsStrictInc l := by
  unfold strict5
  constructor
  · intro hl
    simp only [List.mem_flatMap] at hl
    rcases hl with ⟨v0, _, v1, _, h1⟩
    split at h1
    · simp only [List.mem_flatMap] at h1
      rcases h1 with ⟨v2, _, h2⟩
      split at h2
      · simp only [List.mem_flatMap] at h2
        rcases h2 with ⟨v3, _, h3⟩
        split at h3
        · simp only [List.mem_flatMap] at h3
          rcases h3 with ⟨v4, _, h4⟩
          split at h4
          · simp only [List.mem_singleton] at h4
            subst h4
            exact ⟨rfl, ‹_›, ‹_›, ‹_›, ‹_›, trivial⟩
          · cases h4
        · cases h3
      · cases h2
    · cases h1
  · rintro ⟨hlen, hinc⟩
    match l, hlen with
    | [v0, v1, v2, v3, v4], _ =>
      obtain ⟨h01, h12, h23, h34, _⟩ := hinc
      simp only [List.mem_flatMap]
      refine ⟨v0, List.mem_finRange v0, v1, List.mem_finRange v1, ?_⟩
      simp only [h01, ↓reduceIte, List.mem_flatMap]
      refine ⟨v2, List.mem_finRange v2, ?_⟩
      simp only [h12, ↓reduceIte, List.mem_flatMap]
      refine ⟨v3, List.mem_finRange v3, ?_⟩
      simp only [h23, ↓reduceIte, List.mem_flatMap]
      refine ⟨v4, List.mem_finRange v4, ?_⟩
      simp [h34]

theorem sum_strict5_eq_monoCliques5 (n : Nat) (c : Fin n → Fin n → Bool) :
    sumListNat (strict5 n) (isMono5List c) = monoCliques5 n c := by
  unfold strict5 monoCliques5 sumFinNatC
  repeat rw [sumListNatC_eq_sumListNat]
  rw [sumListNat_flatMap]
  apply sumListNat_congr; intro v0 _
  rw [sumListNatC_eq_sumListNat, sumListNat_flatMap]
  apply sumListNat_congr; intro v1 _
  by_cases h01 : v0.val < v1.val
  · simp only [h01, ↓reduceIte, sumListNatC_eq_sumListNat, sumListNat_flatMap]
    apply sumListNat_congr; intro v2 _
    by_cases h12 : v1.val < v2.val
    · simp only [h12, ↓reduceIte, sumListNat_flatMap]
      apply sumListNat_congr; intro v3 _
      by_cases h23 : v2.val < v3.val
      · simp only [h23, ↓reduceIte, sumListNat_flatMap]
        apply sumListNat_congr; intro v4 _
        by_cases h34 : v3.val < v4.val
        · simp [h34, sumListNat, isMono5List]
        · simp [h34, sumListNat]
      · simp [h23, sumListNat]
    · simp [h12, sumListNat]
  · simp [h01, sumListNat]

theorem orderedMono5_eq_120_mul_monoCliques5 {n : Nat} (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) :
    orderedMono5 n c = 120 * monoCliques5 n c := by
  unfold orderedMono5
  let L2 : List (List (Fin n)) := (strict5 n).flatMap fun s => injFrom 5 s
  have hL2_nd : L2.Nodup := by
    apply nodup_flatMap_of (strict5_nodup n)
    · intro s hs
      exact injFrom_nodup 5 (strictInc_nodup ((strict5_mem_iff n s).mp hs).2)
    · intro s1 hs1 s2 hs2 hne xs h1 h2
      obtain ⟨hl1, hi1⟩ := (strict5_mem_iff n s1).mp hs1
      obtain ⟨hl2, hi2⟩ := (strict5_mem_iff n s2).mp hs2
      obtain ⟨hxl, hxnd, hxsub1⟩ := (injFrom_mem_iff 5 (strictInc_nodup hi1) xs).mp h1
      obtain ⟨_, _, hxsub2⟩ := (injFrom_mem_iff 5 (strictInc_nodup hi2) xs).mp h2
      have hsort1 : sortFin xs = s1 := by
        apply strictInc_eq_of_mem_iff (sortFin_strictInc hxnd) hi1
        intro x
        rw [sortFin_mem]
        constructor
        · exact hxsub1 x
        · intro hxs1
          by_cases hxmem : x ∈ xs
          · exact hxmem
          · have hsub' : ∀ y ∈ xs, y ∈ s1.erase x := fun y hy =>
              (List.mem_erase_of_ne (fun h => hxmem (by rw [← h]; exact hy))).mpr (hxsub1 y hy)
            have hle := nodup_length_le_of_subset hxnd ((strictInc_nodup hi1).erase x) hsub'
            have her := length_erase_of_mem hxs1
            omega
      have hsort2 : sortFin xs = s2 := by
        apply strictInc_eq_of_mem_iff (sortFin_strictInc hxnd) hi2
        intro x
        rw [sortFin_mem]
        constructor
        · exact hxsub2 x
        · intro hxs2
          by_cases hxmem : x ∈ xs
          · exact hxmem
          · have hsub' : ∀ y ∈ xs, y ∈ s2.erase x := fun y hy =>
              (List.mem_erase_of_ne (fun h => hxmem (by rw [← h]; exact hy))).mpr (hxsub2 y hy)
            have hle := nodup_length_le_of_subset hxnd ((strictInc_nodup hi2).erase x) hsub'
            have her := length_erase_of_mem hxs2
            omega
      exact hne (hsort1.symm.trans hsort2)
  have heq_mem : ∀ xs, xs ∈ injTuples n 5 ↔ xs ∈ L2 := by
    intro xs
    unfold injTuples
    rw [injFrom_mem_iff 5 (List.nodup_finRange n) xs]
    simp only [L2, List.mem_flatMap]
    constructor
    · rintro ⟨hxl, hxnd, _⟩
      refine ⟨sortFin xs, (strict5_mem_iff n (sortFin xs)).mpr ⟨by rw [sortFin_length, hxl], sortFin_strictInc hxnd⟩, ?_⟩
      exact (injFrom_mem_iff 5 (strictInc_nodup (sortFin_strictInc hxnd)) xs).mpr
        ⟨hxl, hxnd, fun x hx => (sortFin_mem xs x).mpr hx⟩
    · rintro ⟨s, hs, hxs⟩
      obtain ⟨_, hi⟩ := (strict5_mem_iff n s).mp hs
      obtain ⟨hxl, hxnd, _⟩ := (injFrom_mem_iff 5 (strictInc_nodup hi) xs).mp hxs
      exact ⟨hxl, hxnd, fun x _ => List.mem_finRange x⟩
  have hinj5_nd : (injTuples n 5).Nodup := injFrom_nodup 5 (List.nodup_finRange n)
  rw [sumListNat_eq_of_nodup_equiv hinj5_nd hL2_nd heq_mem]
  simp only [L2]
  rw [sumListNat_flatMap]
  have hfiber : ∀ s ∈ strict5 n,
      sumListNat (injFrom 5 s) (isMono5List c) = 120 * isMono5List c s := by
    intro s hs
    obtain ⟨hsl, hsi⟩ := (strict5_mem_iff n s).mp hs
    have hsnd := strictInc_nodup hsi
    have hconst : ∀ xs ∈ injFrom 5 s, isMono5List c xs = isMono5List c s := by
      intro xs hxs
      obtain ⟨hxl, hxnd, hxsub⟩ := (injFrom_mem_iff 5 hsnd xs).mp hxs
      have hmem_iff : ∀ x, x ∈ xs ↔ x ∈ s := by
        intro x; constructor
        · exact hxsub x
        · intro hxs'
          by_cases hxmem : x ∈ xs
          · exact hxmem
          · have hsub' : ∀ y ∈ xs, y ∈ s.erase x := fun y hy =>
              (List.mem_erase_of_ne (fun h => hxmem (by rw [← h]; exact hy))).mpr (hxsub y hy)
            have hle := nodup_length_le_of_subset hxnd (hsnd.erase x) hsub'
            have her := length_erase_of_mem hxs'
            omega
      match xs, hxl, s, hsl with
      | [a0, a1, a2, a3, a4], _, [b0, b1, b2, b3, b4], _ =>
        simp only [isMono5List]
        have hiff : isMono5 c a0 a1 a2 a3 a4 = true ↔ isMono5 c b0 b1 b2 b3 b4 = true := by
          rw [isMono5_iff_all_pairs c hsym hxnd, isMono5_iff_all_pairs c hsym hsnd]
          constructor <;> rintro ⟨col, hcol⟩ <;> refine ⟨col, fun u hu w hw huw => ?_⟩
          · exact hcol u ((hmem_iff u).mpr hu) w ((hmem_iff w).mpr hw) huw
          · exact hcol u ((hmem_iff u).mp hu) w ((hmem_iff w).mp hw) huw
        cases ha : isMono5 c a0 a1 a2 a3 a4 <;> cases hb : isMono5 c b0 b1 b2 b3 b4
        · rfl
        · exact absurd (hiff.mpr hb) (by simp [ha])
        · exact absurd (hiff.mp ha) (by simp [hb])
        · rfl
    rw [sumListNat_congr _ _ _ hconst, sumListNat_const, injFrom_length, hsl]
    rfl
  rw [sumListNat_congr _ _ _ hfiber, sumListNat_mul_left, sum_strict5_eq_monoCliques5]

theorem sum_injTuples8_monoCliques5_exact {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) :
    sumListNat (injTuples n 8) (fun φ => monoCliques5Mask8 (inducedMask8 hn c φ)) =
    6720 * monoCliques5 n c * falling (n - 5) 3 := by
  rw [sum_injTuples8_monoCliques5Mask8 hn c hsym, orderedMono5_eq_120_mul_monoCliques5 c hsym]
  grind


theorem falling8_eq_falling7_mul (n : Nat) :
    falling n 8 = falling n 7 * (n - 7) := by
  have h : 8 = 7 + 1 := rfl
  rw [h, falling_split n 7 1]
  simp [falling]

theorem ramsey_k5_of_int_lower_bound (scale target err : Nat)
    (hscale : 0 < scale)
    (hratio : 152415 * (56 * scale) ≤ 100000000 * target)
    (hbound : ∀ (n : Nat) (hn : 8 ≤ n) (c : Fin n → Fin n → Bool), IsSymmetric c →
      (target : Int) * (falling n 8 : Int) - (err : Int) * (falling n 7 : Int) ≤
        (scale : Int) * sumListInt (injTuples n 8)
          (fun φ => (monoCliques5Mask8 (inducedMask8 (by omega) c φ) : Int))) :
    TargetStatement := by
  have hfin : ∀ (n : Nat), 8 ≤ n → ∀ (c : Fin n → Fin n → Bool), IsSymmetric c →
      152415 * n * choose5 n ≤ 100000000 * n * monoCliques5 n c + (8 * 100000000 * err) * choose5 n := by
    intro n hn c hsym
    have h0 : 0 < n := by omega
    have hb := hbound n hn c hsym
    rw [sumListInt_ofNat, sum_injTuples8_monoCliques5_exact h0 c hsym] at hb
    have hb_nat : target * falling n 8 ≤
        scale * (6720 * monoCliques5 n c * falling (n - 5) 3) + err * falling n 7 := by
      have : ((target * falling n 8 : Nat) : Int) ≤
          ((scale * (6720 * monoCliques5 n c * falling (n - 5) 3) + err * falling n 7 : Nat) : Int) := by
        rw [Int.natCast_mul target, Int.natCast_add, Int.natCast_mul scale, Int.natCast_mul err]
        omega
      exact Int.ofNat_le.mp this
    have hmul_n := Nat.mul_le_mul_left n hb_nat
    have hn78 : n * falling n 7 ≤ 8 * falling n 8 := by
      rw [falling8_eq_falling7_mul n]
      have hlin : n ≤ 8 * (n - 7) := by omega
      calc n * falling n 7 ≤ (8 * (n - 7)) * falling n 7 := Nat.mul_le_mul_right _ hlin
        _ = 8 * (falling n 7 * (n - 7)) := by grind
    have hstep1 : target * n * falling n 8 ≤
        (56 * scale) * n * (120 * monoCliques5 n c * falling (n - 5) 3) + (8 * err) * falling n 8 := by
      have h1 : n * (err * falling n 7) ≤ (8 * err) * falling n 8 := by
        calc n * (err * falling n 7) = err * (n * falling n 7) := by grind
          _ ≤ err * (8 * falling n 8) := Nat.mul_le_mul_left err hn78
          _ = (8 * err) * falling n 8 := by grind
      have h2 : n * (target * falling n 8) = target * n * falling n 8 := by grind
      have h3 : n * (scale * (6720 * monoCliques5 n c * falling (n - 5) 3)) =
          (56 * scale) * n * (120 * monoCliques5 n c * falling (n - 5) 3) := by grind
      rw [Nat.mul_add, h2, h3] at hmul_n
      exact Nat.le_trans hmul_n (Nat.add_le_add_left h1 _)
    rw [falling8_eq_choose5 n] at hstep1
    have hfac_pos : 0 < 120 * falling (n - 5) 3 := by
      have hf3 : falling (n - 5) 3 = (n - 5) * (n - 6) * (n - 7) := by
        simp only [falling, Nat.mul_one]
        have ha : n - 5 - 1 = n - 6 := by omega
        have hb' : n - 6 - 1 = n - 7 := by omega
        rw [ha, hb']; grind
      rw [hf3]
      have h5 : 0 < n - 5 := by omega
      have h6 : 0 < n - 6 := by omega
      have h7 : 0 < n - 7 := by omega
      have h56 : 0 < (n - 5) * (n - 6) := Nat.mul_pos h5 h6
      have h567 : 0 < (n - 5) * (n - 6) * (n - 7) := Nat.mul_pos h56 h7
      exact Nat.mul_pos (by omega) h567
    have hfac_eq :
        (target * n * choose5 n) * (120 * falling (n - 5) 3) ≤
        ((56 * scale) * n * monoCliques5 n c + (8 * err) * choose5 n) * (120 * falling (n - 5) 3) := by
      have hl : (target * n * choose5 n) * (120 * falling (n - 5) 3) =
          target * n * (120 * choose5 n * falling (n - 5) 3) := by grind
      have hr : ((56 * scale) * n * monoCliques5 n c + (8 * err) * choose5 n) * (120 * falling (n - 5) 3) =
          (56 * scale) * n * (120 * monoCliques5 n c * falling (n - 5) 3) +
          (8 * err) * (120 * choose5 n * falling (n - 5) 3) := by grind
      rw [hl, hr]
      exact hstep1
    have hcore : target * n * choose5 n ≤ (56 * scale) * n * monoCliques5 n c + (8 * err) * choose5 n :=
      Nat.le_of_mul_le_mul_right hfac_eq hfac_pos
    have h56_pos : 0 < 56 * scale := Nat.mul_pos (by omega) hscale
    have hscaled : (152415 * n * choose5 n) * (56 * scale) ≤
        (100000000 * n * monoCliques5 n c + (8 * 100000000 * err) * choose5 n) * (56 * scale) := by
      calc (152415 * n * choose5 n) * (56 * scale)
          = (152415 * (56 * scale)) * (n * choose5 n) := by grind
        _ ≤ (100000000 * target) * (n * choose5 n) := Nat.mul_le_mul_right _ hratio
        _ = 100000000 * (target * n * choose5 n) := by grind
        _ ≤ 100000000 * ((56 * scale) * n * monoCliques5 n c + (8 * err) * choose5 n) :=
            Nat.mul_le_mul_left _ hcore
        _ = (100000000 * n * monoCliques5 n c) * (56 * scale) + (8 * 100000000 * err) * choose5 n := by grind
        _ ≤ (100000000 * n * monoCliques5 n c) * (56 * scale) +
            ((8 * 100000000 * err) * choose5 n) * (56 * scale) :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h56_pos) _
        _ = (100000000 * n * monoCliques5 n c + (8 * 100000000 * err) * choose5 n) * (56 * scale) := by grind
    exact Nat.le_of_mul_le_mul_right hscaled h56_pos
  exact ⟨⟨8 * 100000000 * err, hfin⟩,
    liminf_of_finite_bound (by omega : 0 < 100000000) hfin⟩

end C89bRamseyK5
