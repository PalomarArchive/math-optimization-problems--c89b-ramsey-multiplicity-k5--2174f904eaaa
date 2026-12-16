module

public import RamseyK5.Master


@[expose] public section

namespace C89bRamseyK5


def relabel8 (g : Nat) (p : List Nat) (sw : Bool) : Nat :=
  let v (k : Nat) : Nat := p.getD k 0
  let e (i j : Nat) : Bool := Bool.xor sw (hasEdge g (v i) (v j))
  buildBits (fun idx =>
    match idx with
    | 0  => e 0 1
    | 1  => e 0 2 | 2  => e 1 2
    | 3  => e 0 3 | 4  => e 1 3 | 5  => e 2 3
    | 6  => e 0 4 | 7  => e 1 4 | 8  => e 2 4 | 9  => e 3 4
    | 10 => e 0 5 | 11 => e 1 5 | 12 => e 2 5 | 13 => e 3 5 | 14 => e 4 5
    | 15 => e 0 6 | 16 => e 1 6 | 17 => e 2 6 | 18 => e 3 6 | 19 => e 4 6 | 20 => e 5 6
    | 21 => e 0 7 | 22 => e 1 7 | 23 => e 2 7 | 24 => e 3 7 | 25 => e 4 7 | 26 => e 5 7 | 27 => e 6 7
    | _ => false) 28

theorem relabel8_lt (g : Nat) (p : List Nat) (sw : Bool) : relabel8 g p sw < 2 ^ 28 :=
  buildBits_lt _ 28

theorem hasEdge_comm (g i j : Nat) : hasEdge g i j = hasEdge g j i := by
  unfold hasEdge
  rw [edgeBit_comm]

theorem hasEdge_relabel8 (g : Nat) (p : List Nat) (sw : Bool)
    {i j : Nat} (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
    hasEdge (relabel8 g p sw) i j = Bool.xor sw (hasEdge g (p.getD i 0) (p.getD j 0)) := by
  unfold hasEdge relabel8
  have hlt : edgeBit i j < 28 := edgeBit_lt_tri hi hj hij
  rw [testBit_buildBits _ 28 (edgeBit i j) hlt]
  match i, j, hi, hj, hij with
  | 0, 1, _, _, _ => rfl | 1, 0, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 0, 2, _, _, _ => rfl | 2, 0, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 1, 2, _, _, _ => rfl | 2, 1, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 0, 3, _, _, _ => rfl | 3, 0, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 1, 3, _, _, _ => rfl | 3, 1, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 2, 3, _, _, _ => rfl | 3, 2, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 0, 4, _, _, _ => rfl | 4, 0, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 1, 4, _, _, _ => rfl | 4, 1, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 2, 4, _, _, _ => rfl | 4, 2, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 3, 4, _, _, _ => rfl | 4, 3, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 0, 5, _, _, _ => rfl | 5, 0, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 1, 5, _, _, _ => rfl | 5, 1, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 2, 5, _, _, _ => rfl | 5, 2, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 3, 5, _, _, _ => rfl | 5, 3, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 4, 5, _, _, _ => rfl | 5, 4, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 0, 6, _, _, _ => rfl | 6, 0, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 1, 6, _, _, _ => rfl | 6, 1, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 2, 6, _, _, _ => rfl | 6, 2, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 3, 6, _, _, _ => rfl | 6, 3, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 4, 6, _, _, _ => rfl | 6, 4, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 5, 6, _, _, _ => rfl | 6, 5, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 0, 7, _, _, _ => rfl | 7, 0, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 1, 7, _, _, _ => rfl | 7, 1, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 2, 7, _, _, _ => rfl | 7, 2, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 3, 7, _, _, _ => rfl | 7, 3, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 4, 7, _, _, _ => rfl | 7, 4, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 5, 7, _, _, _ => rfl | 7, 5, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 6, 7, _, _, _ => rfl | 7, 6, _, _, _ => exact congrArg (Bool.xor sw) (hasEdge_comm g _ _)
  | 0, 0, _, _, h => exact absurd rfl h | 1, 1, _, _, h => exact absurd rfl h
  | 2, 2, _, _, h => exact absurd rfl h | 3, 3, _, _, h => exact absurd rfl h
  | 4, 4, _, _, h => exact absurd rfl h | 5, 5, _, _, h => exact absurd rfl h
  | 6, 6, _, _, h => exact absurd rfl h | 7, 7, _, _, h => exact absurd rfl h
  | _ + 8, _, hi, _, _ => omega
  | _, _ + 8, _, hj, _ => omega

theorem buildBits_congr (f1 f2 : Nat → Bool) (m : Nat)
    (h : ∀ i, i < m → f1 i = f2 i) : buildBits f1 m = buildBits f2 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold buildBits
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem mask8_eq_of_hasEdge {g1 g2 : Nat} (h1 : g1 < 2 ^ 28) (h2 : g2 < 2 ^ 28)
    (he : ∀ i j : Nat, i < 8 → j < 8 → i < j → hasEdge g1 i j = hasEdge g2 i j) :
    g1 = g2 := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 28
  ·
    have hex : ∃ i j : Nat, i < 8 ∧ j < 8 ∧ i < j ∧ edgeBit i j = b := by
      match b, hb with
      | 0,  _ => exact ⟨0, 1, by omega, by omega, by omega, rfl⟩
      | 1,  _ => exact ⟨0, 2, by omega, by omega, by omega, rfl⟩
      | 2,  _ => exact ⟨1, 2, by omega, by omega, by omega, rfl⟩
      | 3,  _ => exact ⟨0, 3, by omega, by omega, by omega, rfl⟩
      | 4,  _ => exact ⟨1, 3, by omega, by omega, by omega, rfl⟩
      | 5,  _ => exact ⟨2, 3, by omega, by omega, by omega, rfl⟩
      | 6,  _ => exact ⟨0, 4, by omega, by omega, by omega, rfl⟩
      | 7,  _ => exact ⟨1, 4, by omega, by omega, by omega, rfl⟩
      | 8,  _ => exact ⟨2, 4, by omega, by omega, by omega, rfl⟩
      | 9,  _ => exact ⟨3, 4, by omega, by omega, by omega, rfl⟩
      | 10, _ => exact ⟨0, 5, by omega, by omega, by omega, rfl⟩
      | 11, _ => exact ⟨1, 5, by omega, by omega, by omega, rfl⟩
      | 12, _ => exact ⟨2, 5, by omega, by omega, by omega, rfl⟩
      | 13, _ => exact ⟨3, 5, by omega, by omega, by omega, rfl⟩
      | 14, _ => exact ⟨4, 5, by omega, by omega, by omega, rfl⟩
      | 15, _ => exact ⟨0, 6, by omega, by omega, by omega, rfl⟩
      | 16, _ => exact ⟨1, 6, by omega, by omega, by omega, rfl⟩
      | 17, _ => exact ⟨2, 6, by omega, by omega, by omega, rfl⟩
      | 18, _ => exact ⟨3, 6, by omega, by omega, by omega, rfl⟩
      | 19, _ => exact ⟨4, 6, by omega, by omega, by omega, rfl⟩
      | 20, _ => exact ⟨5, 6, by omega, by omega, by omega, rfl⟩
      | 21, _ => exact ⟨0, 7, by omega, by omega, by omega, rfl⟩
      | 22, _ => exact ⟨1, 7, by omega, by omega, by omega, rfl⟩
      | 23, _ => exact ⟨2, 7, by omega, by omega, by omega, rfl⟩
      | 24, _ => exact ⟨3, 7, by omega, by omega, by omega, rfl⟩
      | 25, _ => exact ⟨4, 7, by omega, by omega, by omega, rfl⟩
      | 26, _ => exact ⟨5, 7, by omega, by omega, by omega, rfl⟩
      | 27, _ => exact ⟨6, 7, by omega, by omega, by omega, rfl⟩
      | _ + 28, hb => omega
    rcases hex with ⟨i, j, hi, hj, hij, rfl⟩
    exact he i j hi hj hij
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem inducedMask8_permList8 {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) {p q : List Nat} (hp : IsPerm8 p q) (φ : List (Fin n)) :
    inducedMask8 hn c (permList8 ⟨0, hn⟩ p φ) = relabel8 (inducedMask8 hn c φ) p false := by
  apply mask8_eq_of_hasEdge (inducedMask8_lt hn c _) (relabel8_lt _ _ _)
  intro i j hi hj hij
  rw [hasEdge_inducedMask8 hn c hsym _ hi hj (by omega),
      hasEdge_relabel8 _ _ _ hi hj (by omega)]
  have hpi : p.getD i 0 < 8 := hp.2.2.1 i hi
  have hpj : p.getD j 0 < 8 := hp.2.2.1 j hj
  have hpne : p.getD i 0 ≠ p.getD j 0 := by
    intro heq
    have h1 := hp.2.2.2.2.1 i hi
    have h2 := hp.2.2.2.2.1 j hj
    rw [heq] at h1
    omega
  rw [hasEdge_inducedMask8 hn c hsym φ hpi hpj hpne]
  have hget (k : Nat) (hk : k < 8) :
      (permList8 ⟨0, hn⟩ p φ).getD k ⟨0, hn⟩ = φ.getD (p.getD k 0) ⟨0, hn⟩ := by
    have hkp : k < p.length := by rw [hp.1]; exact hk
    have hk' : k < (permList8 ⟨0, hn⟩ p φ).length := by simp [permList8, hkp]
    rw [list_getD_eq_getElem _ k hk']
    simp only [permList8, List.getElem_map]
    rw [← list_getD_eq_getElem p k hkp 0]
  rw [hget i hi, hget j hj]
  simp

theorem inducedMask8_permList8_swap {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) {p q : List Nat} (hp : IsPerm8 p q) (φ : List (Fin n)) :
    inducedMask8 hn (fun u v => !(c u v)) (permList8 ⟨0, hn⟩ p φ) =
      relabel8 (inducedMask8 hn c φ) p true := by
  have hsym' : IsSymmetric (fun u v => !(c u v)) := fun u v => congrArg (!·) (hsym u v)
  apply mask8_eq_of_hasEdge (inducedMask8_lt hn _ _) (relabel8_lt _ _ _)
  intro i j hi hj hij
  rw [hasEdge_inducedMask8 hn _ hsym' _ hi hj (by omega),
      hasEdge_relabel8 _ _ _ hi hj (by omega)]
  have hpi : p.getD i 0 < 8 := hp.2.2.1 i hi
  have hpj : p.getD j 0 < 8 := hp.2.2.1 j hj
  have hpne : p.getD i 0 ≠ p.getD j 0 := by
    intro heq
    have h1 := hp.2.2.2.2.1 i hi
    have h2 := hp.2.2.2.2.1 j hj
    rw [heq] at h1
    omega
  rw [hasEdge_inducedMask8 hn c hsym φ hpi hpj hpne]
  have hget (k : Nat) (hk : k < 8) :
      (permList8 ⟨0, hn⟩ p φ).getD k ⟨0, hn⟩ = φ.getD (p.getD k 0) ⟨0, hn⟩ := by
    have hkp : k < p.length := by rw [hp.1]; exact hk
    have hk' : k < (permList8 ⟨0, hn⟩ p φ).length := by simp [permList8, hkp]
    rw [list_getD_eq_getElem _ k hk']
    simp only [permList8, List.getElem_map]
    rw [← list_getD_eq_getElem p k hkp 0]
  rw [hget i hi, hget j hj]
  cases c (φ.getD (p.getD i 0) ⟨0, hn⟩) (φ.getD (p.getD j 0) ⟨0, hn⟩) <;> rfl

def allPerms8 : List (List Nat) :=
  injFrom 8 (List.range 8)

theorem allPerms8_nodup : allPerms8.Nodup :=
  injFrom_nodup 8 List.nodup_range

theorem allPerms8_length : allPerms8.length = 40320 := by
  unfold allPerms8
  rw [injFrom_length, List.length_range]
  rfl

theorem allPerms8_mem_iff (p : List Nat) :
    p ∈ allPerms8 ↔ p.length = 8 ∧ p.Nodup ∧ ∀ x ∈ p, x < 8 := by
  unfold allPerms8
  rw [injFrom_mem_iff 8 List.nodup_range]
  simp only [List.mem_range]

theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega)) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega)) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

theorem list_map_id_of {α : Type} (l : List α) (f : α → α) (hf : ∀ x ∈ l, f x = x) :
    l.map f = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, hf a (List.mem_cons_self ..),
      ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]

theorem sumListInt_zero_fn {α : Type} (l : List α) : sumListInt l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [sumListInt, ih]

def invList8 (p : List Nat) : List Nat :=
  (List.range 8).map fun x => ((List.range 8).find? (fun j => p.getD j 0 == x)).getD 0

theorem isPerm8_of_mem_allPerms8 {p : List Nat} (hp : p ∈ allPerms8) :
    ∃ q, IsPerm8 p q := by
  obtain ⟨hlen, hnd, hlt⟩ := (allPerms8_mem_iff p).mp hp
  have hmem_all : ∀ x, x < 8 → x ∈ p := by
    intro x hx
    by_cases hxp : x ∈ p
    · exact hxp
    · have hsub : ∀ y ∈ p, y ∈ (List.range 8).erase x := fun y hy =>
        (List.mem_erase_of_ne (fun h => hxp (by rw [← h]; exact hy))).mpr (List.mem_range.mpr (hlt y hy))
      have hle := nodup_length_le_of_subset hnd (List.nodup_range.erase x) hsub
      have her := length_erase_of_mem (List.mem_range.mpr hx)
      have hrl : (List.range 8).length = 8 := List.length_range
      omega
  have hex_idx : ∀ x, x < 8 → ∃ i, i < 8 ∧ p.getD i 0 = x := by
    intro x hx
    have hxp := hmem_all x hx
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hxp
    refine ⟨i, by omega, ?_⟩
    rw [list_getD_eq_getElem p i hi, hget]
  have hinv_prop : ∀ x, x < 8 → (invList8 p).getD x 0 < 8 ∧ p.getD ((invList8 p).getD x 0) 0 = x := by
    intro x hx
    have hilen : (invList8 p).length = 8 := by simp [invList8]
    rw [list_getD_eq_getElem _ x (by omega)]
    unfold invList8
    simp only [List.getElem_map, List.getElem_range]
    obtain ⟨i0, hi0, hpi0⟩ := hex_idx x hx
    have hsome : ∃ j, ((List.range 8).find? (fun j => p.getD j 0 == x)) = some j := by
      cases hf : (List.range 8).find? (fun j => p.getD j 0 == x) with
      | some j => exact ⟨j, rfl⟩
      | none =>
        have hfalse := List.find?_eq_none.mp hf i0 (List.mem_range.mpr hi0)
        have htrue : (p.getD i0 0 == x) = true := beq_iff_eq.mpr hpi0
        exact absurd htrue hfalse
    rcases hsome with ⟨j, hj⟩
    rw [hj]
    have hjm := List.mem_of_find?_eq_some hj
    have hjp := List.find?_some hj
    simp only [List.mem_range, beq_iff_eq] at hjm hjp
    exact ⟨hjm, hjp⟩
  have hpinj : ∀ i j, i < 8 → j < 8 → p.getD i 0 = p.getD j 0 → i = j := by
    intro i j hi hj heq
    rw [list_getD_eq_getElem p i (by omega), list_getD_eq_getElem p j (by omega)] at heq
    exact nodup_getElem_inj hnd (by omega) (by omega) heq
  refine ⟨invList8 p, hlen, by simp [invList8], ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [list_getD_eq_getElem p i (by omega)]
    exact hlt _ (List.getElem_mem (by omega))
  · intro i hi
    exact (hinv_prop i hi).1
  · intro i hi
    have hpi : p.getD i 0 < 8 := by
      rw [list_getD_eq_getElem p i (by omega)]; exact hlt _ (List.getElem_mem (by omega))
    have h1 := hinv_prop (p.getD i 0) hpi
    exact hpinj _ _ h1.1 hi h1.2
  · intro i hi
    exact (hinv_prop i hi).2

def sym8 (F : Nat → Int) (g : Nat) : Int :=
  sumListInt allPerms8 fun p => F (relabel8 g p false) + F (relabel8 g p true)

theorem sumListInt_eq_add_erase {α : Type} [DecidableEq α] {l : List α} {x : α} (hx : x ∈ l)
    (f : α → Int) :
    sumListInt l f = f x + sumListInt (l.erase x) f := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax; simp [sumListInt]
    · have hxt : x ∈ t := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ h' => exact h'
      have hne : ¬(a == x) = true := by simp [hax]
      simp only [sumListInt, List.erase_cons_tail hne, ih hxt]
      omega

theorem sumListInt_eq_of_nodup_equiv {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → Int) :
    sumListInt l1 f = sumListInt l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b t2 => cases (heq b).mpr (List.mem_cons_self ..)
  | cons a t1 ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := (heq a).mp (List.mem_cons_self ..)
    rw [sumListInt, sumListInt_eq_add_erase ha2 f]
    congr 1
    apply ih h1.2 (h2.erase a)
    intro x; constructor
    · intro hxt1
      have hxa : x ≠ a := fun h => h1.1 (by rw [← h]; exact hxt1)
      exact (List.mem_erase_of_ne hxa).mpr ((heq x).mp (List.mem_cons_of_mem a hxt1))
    · intro hxer
      have hxa : x ≠ a := fun h => not_mem_erase_of_nodup h2 a (by rw [h] at hxer; exact hxer)
      cases (heq x).mpr (List.mem_of_mem_erase hxer) with
      | head => exact absurd rfl hxa
      | tail _ h' => exact h'

theorem sumListInt_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    {l1 : List α} {l2 : List β} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (g : α → β) (gInv : β → α)
    (hg_mem : ∀ a ∈ l1, g a ∈ l2)
    (hgi_mem : ∀ b ∈ l2, gInv b ∈ l1)
    (hl : ∀ a ∈ l1, gInv (g a) = a)
    (hr : ∀ b ∈ l2, g (gInv b) = b)
    (f : β → Int) :
    sumListInt l1 (fun a => f (g a)) = sumListInt l2 f := by
  rw [← sumListInt_map l1 g f]
  have hmap_nd : (l1.map g).Nodup := nodup_map_of_inj_on h1 fun a ha b hb hab => by
    have := congrArg gInv hab; rw [hl a ha, hl b hb] at this; exact this
  apply sumListInt_eq_of_nodup_equiv hmap_nd h2
  intro b; constructor
  · intro hb; rw [List.mem_map] at hb; rcases hb with ⟨a, ha, rfl⟩; exact hg_mem a ha
  · intro hb; rw [List.mem_map]; exact ⟨gInv b, hgi_mem b hb, hr b hb⟩

theorem sym8_graphIso_inv (F : Nat → Int) {g1 g2 : Nat} (hiso : GraphIso 8 g1 g2) :
    sym8 F g1 = sym8 F g2 := by
  rcases hiso with ⟨π, πInv, sw, hL, hR, hE⟩
  let act : List Nat → List Nat := fun p => p.map fun x => if h : x < 8 then (π ⟨x, h⟩).val else 0
  let actInv : List Nat → List Nat := fun p => p.map fun x => if h : x < 8 then (πInv ⟨x, h⟩).val else 0
  have hact_mem : ∀ p ∈ allPerms8, act p ∈ allPerms8 := by
    intro p hp
    obtain ⟨hl, hnd, hlt⟩ := (allPerms8_mem_iff p).mp hp
    rw [allPerms8_mem_iff]
    refine ⟨by simp [act, hl], ?_, ?_⟩
    · apply nodup_map_of_inj_on hnd
      intro a ha b hb hab
      have ha8 := hlt a ha; have hb8 := hlt b hb
      simp only [ha8, hb8, ↓reduceDIte] at hab
      have hfin : (⟨a, ha8⟩ : Fin 8) = ⟨b, hb8⟩ := by
        have := congrArg πInv (Fin.ext hab); rw [hL, hL] at this; exact this
      exact congrArg Fin.val hfin
    · intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
      have hx8 := hlt x hx; simp [hx8]
  have hinv_mem : ∀ p ∈ allPerms8, actInv p ∈ allPerms8 := by
    intro p hp
    obtain ⟨hl, hnd, hlt⟩ := (allPerms8_mem_iff p).mp hp
    rw [allPerms8_mem_iff]
    refine ⟨by simp [actInv, hl], ?_, ?_⟩
    · apply nodup_map_of_inj_on hnd
      intro a ha b hb hab
      have ha8 := hlt a ha; have hb8 := hlt b hb
      simp only [ha8, hb8, ↓reduceDIte] at hab
      have hfin : (⟨a, ha8⟩ : Fin 8) = ⟨b, hb8⟩ := by
        have := congrArg π (Fin.ext hab); rw [hR, hR] at this; exact this
      exact congrArg Fin.val hfin
    · intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
      have hx8 := hlt x hx; simp [hx8]
  have hact_L : ∀ p ∈ allPerms8, actInv (act p) = p := by
    intro p hp
    obtain ⟨_, _, hlt⟩ := (allPerms8_mem_iff p).mp hp
    unfold actInv act
    rw [List.map_map]
    apply list_map_id_of p
    intro x hx
    have hx8 := hlt x hx
    simp only [Function.comp_apply, hx8, ↓reduceDIte, (π ⟨x, hx8⟩).isLt, hL]
  have hact_R : ∀ p ∈ allPerms8, act (actInv p) = p := by
    intro p hp
    obtain ⟨_, _, hlt⟩ := (allPerms8_mem_iff p).mp hp
    unfold act actInv
    rw [List.map_map]
    apply list_map_id_of p
    intro x hx
    have hx8 := hlt x hx
    simp only [Function.comp_apply, hx8, ↓reduceDIte, (πInv ⟨x, hx8⟩).isLt, hR]
  have hrel : ∀ p ∈ allPerms8, ∀ b : Bool,
      relabel8 g2 p b = relabel8 g1 (act p) (Bool.xor b sw) := by
    intro p hp b
    obtain ⟨hl, hnd, hlt⟩ := (allPerms8_mem_iff p).mp hp
    apply mask8_eq_of_hasEdge (relabel8_lt _ _ _) (relabel8_lt _ _ _)
    intro i j hi hj hij
    rw [hasEdge_relabel8 g2 p b hi hj (by omega),
        hasEdge_relabel8 g1 (act p) (Bool.xor b sw) hi hj (by omega)]
    have hpi : p.getD i 0 < 8 := by
      rw [list_getD_eq_getElem p i (by omega)]; exact hlt _ (List.getElem_mem (by omega))
    have hpj : p.getD j 0 < 8 := by
      rw [list_getD_eq_getElem p j (by omega)]; exact hlt _ (List.getElem_mem (by omega))
    have hpne : p.getD i 0 ≠ p.getD j 0 := by
      rw [list_getD_eq_getElem p i (by omega), list_getD_eq_getElem p j (by omega)]
      intro heq
      have := nodup_getElem_inj hnd (by omega) (by omega) heq
      omega
    have hget_act (k : Nat) (hk : k < 8) (hpk : p.getD k 0 < 8) :
        (act p).getD k 0 = (π ⟨p.getD k 0, hpk⟩).val := by
      have hk1 : k < (act p).length := by simp [act, hl, hk]
      rw [list_getD_eq_getElem (act p) k hk1]
      simp only [act, List.getElem_map]
      have hpe : p[k]'(by omega) = p.getD k 0 := (list_getD_eq_getElem p k (by omega) 0).symm
      simp only [hpe, hpk, ↓reduceDIte]
    rw [hget_act i hi hpi, hget_act j hj hpj]
    have hfin_ne : (⟨p.getD i 0, hpi⟩ : Fin 8) ≠ ⟨p.getD j 0, hpj⟩ :=
      fun h => hpne (congrArg Fin.val h)
    rw [hE ⟨p.getD i 0, hpi⟩ ⟨p.getD j 0, hpj⟩ hfin_ne]
    cases b <;> cases sw <;> cases hasEdge g1 (π ⟨p.getD i 0, hpi⟩).val (π ⟨p.getD j 0, hpj⟩).val <;> rfl
  unfold sym8
  symm
  have hcongr : sumListInt allPerms8 (fun p => F (relabel8 g2 p false) + F (relabel8 g2 p true)) =
      sumListInt allPerms8 (fun p => F (relabel8 g1 (act p) false) + F (relabel8 g1 (act p) true)) := by
    apply sumListInt_congr; intro p hp
    rw [hrel p hp false, hrel p hp true]
    cases sw <;> simp <;> omega
  rw [hcongr]
  exact sumListInt_bij allPerms8_nodup allPerms8_nodup act actInv hact_mem hinv_mem hact_L hact_R
    (fun p => F (relabel8 g1 p false) + F (relabel8 g1 p true))

theorem sumInt_injTuples8_perm {n : Nat} (hn : 0 < n) {p q : List Nat} (hp : IsPerm8 p q)
    (f : List (Fin n) → Int) :
    sumListInt (injTuples n 8) (fun φ => f (permList8 ⟨0, hn⟩ p φ)) =
    sumListInt (injTuples n 8) f := by
  have hp_sym : IsPerm8 q p := ⟨hp.2.1, hp.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.2, hp.2.2.2.2.1⟩
  exact sumListInt_bij (injFrom_nodup 8 (List.nodup_finRange n))
    (injFrom_nodup 8 (List.nodup_finRange n))
    (permList8 ⟨0, hn⟩ p) (permList8 ⟨0, hn⟩ q)
    (fun φ hφ => permList8_mem_injTuples hn hp hφ)
    (fun φ hφ => permList8_mem_injTuples hn hp_sym hφ)
    (fun φ hφ => permList8_inv hn hp ((injFrom_mem_iff 8 (List.nodup_finRange n) φ).mp hφ).1)
    (fun φ hφ => permList8_inv hn hp_sym ((injFrom_mem_iff 8 (List.nodup_finRange n) φ).mp hφ).1)
    f

theorem sum_injTuples8_sym8 {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) (F : Nat → Int) :
    sumListInt (injTuples n 8) (fun φ => sym8 F (inducedMask8 hn c φ)) =
      40320 * (sumListInt (injTuples n 8) (fun φ => F (inducedMask8 hn c φ)) +
               sumListInt (injTuples n 8) (fun φ => F (inducedMask8 hn (fun u v => !(c u v)) φ))) := by
  unfold sym8
  rw [sumListInt_comm]
  have hterm : ∀ p ∈ allPerms8,
      sumListInt (injTuples n 8)
        (fun φ => F (relabel8 (inducedMask8 hn c φ) p false) +
                  F (relabel8 (inducedMask8 hn c φ) p true)) =
      sumListInt (injTuples n 8) (fun φ => F (inducedMask8 hn c φ)) +
      sumListInt (injTuples n 8) (fun φ => F (inducedMask8 hn (fun u v => !(c u v)) φ)) := by
    intro p hp
    obtain ⟨q, hpq⟩ := isPerm8_of_mem_allPerms8 hp
    rw [sumListInt_add]
    have h1 : sumListInt (injTuples n 8) (fun φ => F (relabel8 (inducedMask8 hn c φ) p false)) =
        sumListInt (injTuples n 8) (fun φ => F (inducedMask8 hn c φ)) := by
      have hc : ∀ φ ∈ injTuples n 8,
          F (relabel8 (inducedMask8 hn c φ) p false) = F (inducedMask8 hn c (permList8 ⟨0, hn⟩ p φ)) :=
        fun φ _ => congrArg F (inducedMask8_permList8 hn c hsym hpq φ).symm
      rw [sumListInt_congr _ _ _ hc]
      exact sumInt_injTuples8_perm hn hpq (fun ψ => F (inducedMask8 hn c ψ))
    have h2 : sumListInt (injTuples n 8) (fun φ => F (relabel8 (inducedMask8 hn c φ) p true)) =
        sumListInt (injTuples n 8) (fun φ => F (inducedMask8 hn (fun u v => !(c u v)) φ)) := by
      have hc : ∀ φ ∈ injTuples n 8,
          F (relabel8 (inducedMask8 hn c φ) p true) =
            F (inducedMask8 hn (fun u v => !(c u v)) (permList8 ⟨0, hn⟩ p φ)) :=
        fun φ _ => congrArg F (inducedMask8_permList8_swap hn c hsym hpq φ).symm
      rw [sumListInt_congr _ _ _ hc]
      exact sumInt_injTuples8_perm hn hpq (fun ψ => F (inducedMask8 hn (fun u v => !(c u v)) ψ))
    rw [h1, h2]
  rw [sumListInt_congr _ _ _ hterm, sumListInt_const, allPerms8_length]
  rfl

private def tuple5ToList (t : Nat × Nat × Nat × Nat × Nat) : List (Fin 8) :=
  if h0 : t.1 < 8 then if h1 : t.2.1 < 8 then if h2 : t.2.2.1 < 8 then
  if h3 : t.2.2.2.1 < 8 then if h4 : t.2.2.2.2 < 8 then
    [⟨t.1, h0⟩, ⟨t.2.1, h1⟩, ⟨t.2.2.1, h2⟩, ⟨t.2.2.2.1, h3⟩, ⟨t.2.2.2.2, h4⟩]
  else [] else [] else [] else [] else []

private theorem mem_tuples5of8_iff (t : Nat × Nat × Nat × Nat × Nat) :
    t ∈ tuples5of8 ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2.1 ∧
      t.2.2.2.1 < t.2.2.2.2 ∧ t.2.2.2.2 < 8 := by
  unfold tuples5of8
  constructor
  · intro ht
    simp only [List.mem_flatMap, List.mem_range] at ht
    rcases ht with ⟨i0, hi0, i1, hi1, h1⟩
    split at h1
    · simp only [List.mem_flatMap, List.mem_range] at h1
      rcases h1 with ⟨i2, hi2, h2⟩
      split at h2
      · simp only [List.mem_flatMap, List.mem_range] at h2
        rcases h2 with ⟨i3, hi3, h3⟩
        split at h3
        · simp only [List.mem_flatMap, List.mem_range] at h3
          rcases h3 with ⟨i4, hi4, h4⟩
          split at h4
          · simp only [List.mem_singleton] at h4; subst h4; exact ⟨‹_›, ‹_›, ‹_›, ‹_›, hi4⟩
          · cases h4
        · cases h3
      · cases h2
    · cases h1
  · rintro ⟨h01, h12, h23, h34, h48⟩
    rcases t with ⟨i0, i1, i2, i3, i4⟩
    dsimp only at h01 h12 h23 h34 h48
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨i0, by omega, i1, by omega, ?_⟩
    simp only [h01, ↓reduceIte, List.mem_flatMap, List.mem_range]
    refine ⟨i2, by omega, ?_⟩
    simp only [h12, ↓reduceIte, List.mem_flatMap, List.mem_range]
    refine ⟨i3, by omega, ?_⟩
    simp only [h23, ↓reduceIte, List.mem_flatMap, List.mem_range]
    refine ⟨i4, by omega, ?_⟩
    simp [h34]

private theorem tuples5of8_nodup : tuples5of8.Nodup := by
  decide +kernel

theorem monoCliques5Mask8_eq_monoCliques5 (g : Nat) :
    monoCliques5Mask8 g = monoCliques5 8 (fun i j => hasEdge g i.val j.val) := by
  rw [← sum_strict5_eq_monoCliques5 8 (fun i j => hasEdge g i.val j.val)]
  unfold monoCliques5Mask8
  let gMap : Nat × Nat × Nat × Nat × Nat → List (Fin 8) := tuple5ToList
  let gInv : List (Fin 8) → Nat × Nat × Nat × Nat × Nat := fun l =>
    ((l.getD 0 ⟨0, by omega⟩).val,
     ((l.getD 1 ⟨0, by omega⟩).val,
      ((l.getD 2 ⟨0, by omega⟩).val,
       ((l.getD 3 ⟨0, by omega⟩).val,
        (l.getD 4 ⟨0, by omega⟩).val))))
  have hcongr : sumListNat tuples5of8 (fun t =>
      if isMono5Mask g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 then 1 else 0) =
      sumListNat tuples5of8 (fun t => isMono5List (fun i j : Fin 8 => hasEdge g i.val j.val) (gMap t)) := by
    apply sumListNat_congr; intro t ht
    obtain ⟨h01, h12, h23, h34, h48⟩ := (mem_tuples5of8_iff t).mp ht
    have h0 : t.1 < 8 := by omega
    have h1 : t.2.1 < 8 := by omega
    have h2 : t.2.2.1 < 8 := by omega
    have h3 : t.2.2.2.1 < 8 := by omega
    simp only [gMap, tuple5ToList, h0, h1, h2, h3, h48, ↓reduceDIte, isMono5List]
    rfl
  rw [hcongr]
  apply sumListNat_bij tuples5of8_nodup (strict5_nodup 8) gMap gInv
  · intro t ht
    obtain ⟨h01, h12, h23, h34, h48⟩ := (mem_tuples5of8_iff t).mp ht
    have h0 : t.1 < 8 := by omega
    have h1 : t.2.1 < 8 := by omega
    have h2 : t.2.2.1 < 8 := by omega
    have h3 : t.2.2.2.1 < 8 := by omega
    simp only [gMap, tuple5ToList, h0, h1, h2, h3, h48, ↓reduceDIte]
    exact (strict5_mem_iff 8 _).mpr ⟨rfl, h01, h12, h23, h34, trivial⟩
  · intro l hl
    obtain ⟨hlen, hinc⟩ := (strict5_mem_iff 8 l).mp hl
    match l, hlen with
    | [v0, v1, v2, v3, v4], _ =>
      obtain ⟨h01, h12, h23, h34, _⟩ := hinc
      exact (mem_tuples5of8_iff _).mpr ⟨h01, h12, h23, h34, v4.isLt⟩
  · intro t ht
    obtain ⟨h01, h12, h23, h34, h48⟩ := (mem_tuples5of8_iff t).mp ht
    have h0 : t.1 < 8 := by omega
    have h1 : t.2.1 < 8 := by omega
    have h2 : t.2.2.1 < 8 := by omega
    have h3 : t.2.2.2.1 < 8 := by omega
    simp [gMap, gInv, tuple5ToList, h0, h1, h2, h3, h48]
  · intro l hl
    obtain ⟨hlen, _⟩ := (strict5_mem_iff 8 l).mp hl
    match l, hlen with
    | [v0, v1, v2, v3, v4], _ =>
      simp [gMap, gInv, tuple5ToList, v0.isLt, v1.isLt, v2.isLt, v3.isLt, v4.isLt]

theorem monoCliques5Mask8_graphIso_inv {g1 g2 : Nat} (hiso : GraphIso 8 g1 g2) :
    monoCliques5Mask8 g1 = monoCliques5Mask8 g2 := by
  rw [monoCliques5Mask8_eq_monoCliques5 g1, monoCliques5Mask8_eq_monoCliques5 g2]
  let c1 : Fin 8 → Fin 8 → Bool := fun i j => hasEdge g1 i.val j.val
  let c2 : Fin 8 → Fin 8 → Bool := fun i j => hasEdge g2 i.val j.val
  have hs1 : IsSymmetric c1 := fun i j => hasEdge_comm g1 i.val j.val
  have hs2 : IsSymmetric c2 := fun i j => hasEdge_comm g2 i.val j.val
  have h120 : 120 * monoCliques5 8 c1 = 120 * monoCliques5 8 c2 := by
    rw [← orderedMono5_eq_120_mul_monoCliques5 c1 hs1,
        ← orderedMono5_eq_120_mul_monoCliques5 c2 hs2]
    rcases hiso with ⟨π, πInv, sw, hL, hR, hE⟩
    unfold orderedMono5 injTuples
    symm
    have hnd85 : (injFrom 5 (List.finRange 8)).Nodup := injFrom_nodup 5 (List.nodup_finRange 8)
    have h1 := sumListNat_bij hnd85 hnd85 (fun l => l.map π) (fun l => l.map πInv)
      (fun l hl => by
        obtain ⟨hlen, hnd, _⟩ := (injFrom_mem_iff 5 (List.nodup_finRange 8) l).mp hl
        exact (injFrom_mem_iff 5 (List.nodup_finRange 8) (l.map π)).mpr
          ⟨by simp [hlen], nodup_map_of_inj_on hnd (fun a _ b _ hab => by have := congrArg πInv hab; rw [hL, hL] at this; exact this),
           fun x _ => List.mem_finRange x⟩)
      (fun l hl => by
        obtain ⟨hlen, hnd, _⟩ := (injFrom_mem_iff 5 (List.nodup_finRange 8) l).mp hl
        exact (injFrom_mem_iff 5 (List.nodup_finRange 8) (l.map πInv)).mpr
          ⟨by simp [hlen], nodup_map_of_inj_on hnd (fun a _ b _ hab => by have := congrArg π hab; rw [hR, hR] at this; exact this),
           fun x _ => List.mem_finRange x⟩)
      (fun l _ => by rw [List.map_map]; exact list_map_id_of l _ (fun x _ => hL x))
      (fun l _ => by rw [List.map_map]; exact list_map_id_of l _ (fun x _ => hR x))
      (isMono5List c1)
    rw [← h1]
    apply sumListNat_congr
    intro l hl
    obtain ⟨hlen, hnd, _⟩ := (injFrom_mem_iff 5 (List.nodup_finRange 8) l).mp hl
    match l, hlen with
    | [v0, v1, v2, v3, v4], _ =>
      have hne : v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧
                 v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2,
               hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2,
               hnd.2.2.1.1, hnd.2.2.1.2, hnd.2.2.2.1⟩
      simp only [List.map_cons, List.map_nil, isMono5List]
      have hbeq : isMono5 c2 v0 v1 v2 v3 v4 = isMono5 c1 (π v0) (π v1) (π v2) (π v3) (π v4) := by
        unfold isMono5; dsimp only [c1, c2]
        rw [hE v0 v1 hne.1, hE v0 v2 hne.2.1, hE v0 v3 hne.2.2.1, hE v0 v4 hne.2.2.2.1,
            hE v1 v2 hne.2.2.2.2.1, hE v1 v3 hne.2.2.2.2.2.1, hE v1 v4 hne.2.2.2.2.2.2.1,
            hE v2 v3 hne.2.2.2.2.2.2.2.1, hE v2 v4 hne.2.2.2.2.2.2.2.2.1, hE v3 v4 hne.2.2.2.2.2.2.2.2.2]
        have hxor_beq : ∀ a b : Bool, (Bool.xor sw a == Bool.xor sw b) = (a == b) := by
          intro a b; cases sw <;> cases a <;> cases b <;> rfl
        simp only [hxor_beq]
      rw [hbeq]
  dsimp only [c1, c2] at h120
  omega


def subMask4 (g v0 v1 v2 v3 : Nat) : Nat :=
  (if hasEdge g v0 v1 then 1 else 0) +
  (if hasEdge g v0 v2 then 2 else 0) +
  (if hasEdge g v1 v2 then 4 else 0) +
  (if hasEdge g v0 v3 then 8 else 0) +
  (if hasEdge g v1 v3 then 16 else 0) +
  (if hasEdge g v2 v3 then 32 else 0)

def subMask5 (g v0 v1 v2 v3 v4 : Nat) : Nat :=
  subMask4 g v0 v1 v2 v3 +
  (if hasEdge g v0 v4 then 64 else 0) +
  (if hasEdge g v1 v4 then 128 else 0) +
  (if hasEdge g v2 v4 then 256 else 0) +
  (if hasEdge g v3 v4 then 512 else 0)

def subMask6 (g v0 v1 v2 v3 v4 v5 : Nat) : Nat :=
  subMask5 g v0 v1 v2 v3 v4 +
  (if hasEdge g v0 v5 then 1024 else 0) +
  (if hasEdge g v1 v5 then 2048 else 0) +
  (if hasEdge g v2 v5 then 4096 else 0) +
  (if hasEdge g v3 v5 then 8192 else 0) +
  (if hasEdge g v4 v5 then 16384 else 0)

def nbhdMask6 (g v0 v1 v2 v3 v4 v5 u : Nat) : Nat :=
  (if hasEdge g v0 u then 1 else 0) +
  (if hasEdge g v1 u then 2 else 0) +
  (if hasEdge g v2 u then 4 else 0) +
  (if hasEdge g v3 u then 8 else 0) +
  (if hasEdge g v4 u then 16 else 0) +
  (if hasEdge g v5 u then 32 else 0)

def flagMask (fam g : Nat) (slot : Bool) : Nat :=
  match fam with
  | 0 => if slot then subMask4 g 4 5 6 7 else subMask4 g 0 1 2 3
  | 2 => if slot then subMask5 g 0 1 5 6 7 else subMask5 g 0 1 2 3 4
  | 4 => if slot then subMask6 g 0 1 2 3 6 7 else subMask6 g 0 1 2 3 4 5
  | 6 => subMask6 g 0 1 2 3 4 5 * 64 + (if slot then nbhdMask6 g 0 1 2 3 4 5 7 else nbhdMask6 g 0 1 2 3 4 5 6)
  | _ => 0

def famOverlapConst (fam : Nat) : Nat :=
  match fam with
  | 0 => 600
  | 2 => 160
  | 4 => 40
  | 6 => 8
  | _ => 0

def flagMaskOfLists {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool)
    (fam : Nat) (θ α : List (Fin n)) : Nat :=
  let v (l : List (Fin n)) (k : Nat) : Fin n := l.getD k ⟨0, hn⟩
  let e (x y : Fin n) : Nat := if c x y then 1 else 0
  match fam with
  | 0 =>
    let a0 := v α 0; let a1 := v α 1; let a2 := v α 2; let a3 := v α 3
    e a0 a1 + 2 * e a0 a2 + 4 * e a1 a2 + 8 * e a0 a3 + 16 * e a1 a3 + 32 * e a2 a3
  | 2 =>
    let t0 := v θ 0; let t1 := v θ 1; let a0 := v α 0; let a1 := v α 1; let a2 := v α 2
    e t0 t1 + 2 * e t0 a0 + 4 * e t1 a0 + 8 * e t0 a1 + 16 * e t1 a1 + 32 * e a0 a1 +
    64 * e t0 a2 + 128 * e t1 a2 + 256 * e a0 a2 + 512 * e a1 a2
  | 4 =>
    let t0 := v θ 0; let t1 := v θ 1; let t2 := v θ 2; let t3 := v θ 3
    let a0 := v α 0; let a1 := v α 1
    e t0 t1 + 2 * e t0 t2 + 4 * e t1 t2 + 8 * e t0 t3 + 16 * e t1 t3 + 32 * e t2 t3 +
    64 * e t0 a0 + 128 * e t1 a0 + 256 * e t2 a0 + 512 * e t3 a0 +
    1024 * e t0 a1 + 2048 * e t1 a1 + 4096 * e t2 a1 + 8192 * e t3 a1 + 16384 * e a0 a1
  | 6 =>
    let t0 := v θ 0; let t1 := v θ 1; let t2 := v θ 2; let t3 := v θ 3; let t4 := v θ 4; let t5 := v θ 5
    let u := v α 0
    let root6 :=
      e t0 t1 + 2 * e t0 t2 + 4 * e t1 t2 + 8 * e t0 t3 + 16 * e t1 t3 + 32 * e t2 t3 +
      64 * e t0 t4 + 128 * e t1 t4 + 256 * e t2 t4 + 512 * e t3 t4 +
      1024 * e t0 t5 + 2048 * e t1 t5 + 4096 * e t2 t5 + 8192 * e t3 t5 + 16384 * e t4 t5
    let nb := e t0 u + 2 * e t1 u + 4 * e t2 u + 8 * e t3 u + 16 * e t4 u + 32 * e t5 u
    root6 * 64 + nb
  | _ => 0

theorem list_getD_eq_default {α : Type} (l : List α) (i : Nat) (h : l.length ≤ i) (d : α) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

theorem getD_take_eq {α : Type} (d : α) (l : List α) (t k : Nat) (hk : k < t) :
    (l.take t).getD k d = l.getD k d := by
  by_cases hlt : k < l.length
  · have h1 : k < (l.take t).length := by simp; omega
    rw [list_getD_eq_getElem _ k h1, list_getD_eq_getElem l k hlt, List.getElem_take]
  · have h1 : (l.take t).length ≤ k := by simp; omega
    rw [list_getD_eq_default _ k h1, list_getD_eq_default l k (by omega)]

theorem getD_drop_eq {α : Type} (d : α) (l : List α) (t k : Nat) :
    (l.drop t).getD k d = l.getD (t + k) d := by
  by_cases hlt : t + k < l.length
  · have h1 : k < (l.drop t).length := by simp; omega
    rw [list_getD_eq_getElem _ k h1, list_getD_eq_getElem l (t + k) hlt, List.getElem_drop]
  · have h1 : (l.drop t).length ≤ k := by simp; omega
    rw [list_getD_eq_default _ k h1, list_getD_eq_default l (t + k) (by omega)]

private theorem mul_ite_one (b : Bool) (k : Nat) : k * (if b then 1 else 0) = if b then k else 0 := by
  cases b <;> simp

theorem flagMask_inducedMask8_false {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) (fam : Nat) (hfam : fam = 0 ∨ fam = 2 ∨ fam = 4 ∨ fam = 6)
    (φ : List (Fin n)) :
    flagMask fam (inducedMask8 hn c φ) false =
      flagMaskOfLists hn c fam (φ.take fam) ((φ.drop fam).take ((8 - fam) / 2)) := by
  have he (i j : Nat) (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
      hasEdge (inducedMask8 hn c φ) i j = c (φ.getD i ⟨0, hn⟩) (φ.getD j ⟨0, hn⟩) :=
    hasEdge_inducedMask8 hn c hsym φ hi hj hij
  rcases hfam with rfl | rfl | rfl | rfl
  · change subMask4 (inducedMask8 hn c φ) 0 1 2 3 = flagMaskOfLists hn c 0 (φ.take 0) ((φ.drop 0).take 4)
    unfold subMask4 flagMaskOfLists; dsimp only
    rw [List.drop_zero,
        getD_take_eq _ φ 4 0 (by omega), getD_take_eq _ φ 4 1 (by omega),
        getD_take_eq _ φ 4 2 (by omega), getD_take_eq _ φ 4 3 (by omega),
        he 0 1 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
        he 1 2 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
        he 1 3 (by omega) (by omega) (by omega), he 2 3 (by omega) (by omega) (by omega)]
    simp only [mul_ite_one]
  · change subMask5 (inducedMask8 hn c φ) 0 1 2 3 4 = flagMaskOfLists hn c 2 (φ.take 2) ((φ.drop 2).take 3)
    unfold subMask5 subMask4 flagMaskOfLists; dsimp only
    rw [getD_take_eq _ φ 2 0 (by omega), getD_take_eq _ φ 2 1 (by omega),
        getD_take_eq _ (φ.drop 2) 3 0 (by omega), getD_take_eq _ (φ.drop 2) 3 1 (by omega),
        getD_take_eq _ (φ.drop 2) 3 2 (by omega),
        getD_drop_eq _ φ 2 0, getD_drop_eq _ φ 2 1, getD_drop_eq _ φ 2 2,
        he 0 1 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
        he 1 2 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
        he 1 3 (by omega) (by omega) (by omega), he 2 3 (by omega) (by omega) (by omega),
        he 0 4 (by omega) (by omega) (by omega), he 1 4 (by omega) (by omega) (by omega),
        he 2 4 (by omega) (by omega) (by omega), he 3 4 (by omega) (by omega) (by omega)]
    simp only [mul_ite_one]
  · change subMask6 (inducedMask8 hn c φ) 0 1 2 3 4 5 = flagMaskOfLists hn c 4 (φ.take 4) ((φ.drop 4).take 2)
    unfold subMask6 subMask5 subMask4 flagMaskOfLists; dsimp only
    rw [getD_take_eq _ φ 4 0 (by omega), getD_take_eq _ φ 4 1 (by omega),
        getD_take_eq _ φ 4 2 (by omega), getD_take_eq _ φ 4 3 (by omega),
        getD_take_eq _ (φ.drop 4) 2 0 (by omega), getD_take_eq _ (φ.drop 4) 2 1 (by omega),
        getD_drop_eq _ φ 4 0, getD_drop_eq _ φ 4 1,
        he 0 1 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
        he 1 2 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
        he 1 3 (by omega) (by omega) (by omega), he 2 3 (by omega) (by omega) (by omega),
        he 0 4 (by omega) (by omega) (by omega), he 1 4 (by omega) (by omega) (by omega),
        he 2 4 (by omega) (by omega) (by omega), he 3 4 (by omega) (by omega) (by omega),
        he 0 5 (by omega) (by omega) (by omega), he 1 5 (by omega) (by omega) (by omega),
        he 2 5 (by omega) (by omega) (by omega), he 3 5 (by omega) (by omega) (by omega),
        he 4 5 (by omega) (by omega) (by omega)]
    simp only [mul_ite_one]
  · change subMask6 (inducedMask8 hn c φ) 0 1 2 3 4 5 * 64 + nbhdMask6 (inducedMask8 hn c φ) 0 1 2 3 4 5 6 =
        flagMaskOfLists hn c 6 (φ.take 6) ((φ.drop 6).take 1)
    unfold subMask6 subMask5 subMask4 nbhdMask6 flagMaskOfLists; dsimp only
    rw [getD_take_eq _ φ 6 0 (by omega), getD_take_eq _ φ 6 1 (by omega),
        getD_take_eq _ φ 6 2 (by omega), getD_take_eq _ φ 6 3 (by omega),
        getD_take_eq _ φ 6 4 (by omega), getD_take_eq _ φ 6 5 (by omega),
        getD_take_eq _ (φ.drop 6) 1 0 (by omega), getD_drop_eq _ φ 6 0,
        he 0 1 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
        he 1 2 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
        he 1 3 (by omega) (by omega) (by omega), he 2 3 (by omega) (by omega) (by omega),
        he 0 4 (by omega) (by omega) (by omega), he 1 4 (by omega) (by omega) (by omega),
        he 2 4 (by omega) (by omega) (by omega), he 3 4 (by omega) (by omega) (by omega),
        he 0 5 (by omega) (by omega) (by omega), he 1 5 (by omega) (by omega) (by omega),
        he 2 5 (by omega) (by omega) (by omega), he 3 5 (by omega) (by omega) (by omega),
        he 4 5 (by omega) (by omega) (by omega),
        he 0 6 (by omega) (by omega) (by omega), he 1 6 (by omega) (by omega) (by omega),
        he 2 6 (by omega) (by omega) (by omega), he 3 6 (by omega) (by omega) (by omega),
        he 4 6 (by omega) (by omega) (by omega), he 5 6 (by omega) (by omega) (by omega)]
    simp only [mul_ite_one]

theorem flagMask_inducedMask8_true {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) (fam : Nat) (hfam : fam = 0 ∨ fam = 2 ∨ fam = 4 ∨ fam = 6)
    (φ : List (Fin n)) :
    flagMask fam (inducedMask8 hn c φ) true =
      flagMaskOfLists hn c fam (φ.take fam) (φ.drop (fam + (8 - fam) / 2)) := by
  have he (i j : Nat) (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
      hasEdge (inducedMask8 hn c φ) i j = c (φ.getD i ⟨0, hn⟩) (φ.getD j ⟨0, hn⟩) :=
    hasEdge_inducedMask8 hn c hsym φ hi hj hij
  rcases hfam with rfl | rfl | rfl | rfl
  · change subMask4 (inducedMask8 hn c φ) 4 5 6 7 = flagMaskOfLists hn c 0 (φ.take 0) (φ.drop 4)
    unfold subMask4 flagMaskOfLists; dsimp only
    rw [getD_drop_eq _ φ 4 0, getD_drop_eq _ φ 4 1, getD_drop_eq _ φ 4 2, getD_drop_eq _ φ 4 3,
        he 4 5 (by omega) (by omega) (by omega), he 4 6 (by omega) (by omega) (by omega),
        he 5 6 (by omega) (by omega) (by omega), he 4 7 (by omega) (by omega) (by omega),
        he 5 7 (by omega) (by omega) (by omega), he 6 7 (by omega) (by omega) (by omega)]
    simp only [mul_ite_one]
  · change subMask5 (inducedMask8 hn c φ) 0 1 5 6 7 = flagMaskOfLists hn c 2 (φ.take 2) (φ.drop 5)
    unfold subMask5 subMask4 flagMaskOfLists; dsimp only
    rw [getD_take_eq _ φ 2 0 (by omega), getD_take_eq _ φ 2 1 (by omega),
        getD_drop_eq _ φ 5 0, getD_drop_eq _ φ 5 1, getD_drop_eq _ φ 5 2,
        he 0 1 (by omega) (by omega) (by omega), he 0 5 (by omega) (by omega) (by omega),
        he 1 5 (by omega) (by omega) (by omega), he 0 6 (by omega) (by omega) (by omega),
        he 1 6 (by omega) (by omega) (by omega), he 5 6 (by omega) (by omega) (by omega),
        he 0 7 (by omega) (by omega) (by omega), he 1 7 (by omega) (by omega) (by omega),
        he 5 7 (by omega) (by omega) (by omega), he 6 7 (by omega) (by omega) (by omega)]
    simp only [mul_ite_one]
  · change subMask6 (inducedMask8 hn c φ) 0 1 2 3 6 7 = flagMaskOfLists hn c 4 (φ.take 4) (φ.drop 6)
    unfold subMask6 subMask5 subMask4 flagMaskOfLists; dsimp only
    rw [getD_take_eq _ φ 4 0 (by omega), getD_take_eq _ φ 4 1 (by omega),
        getD_take_eq _ φ 4 2 (by omega), getD_take_eq _ φ 4 3 (by omega),
        getD_drop_eq _ φ 6 0, getD_drop_eq _ φ 6 1,
        he 0 1 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
        he 1 2 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
        he 1 3 (by omega) (by omega) (by omega), he 2 3 (by omega) (by omega) (by omega),
        he 0 6 (by omega) (by omega) (by omega), he 1 6 (by omega) (by omega) (by omega),
        he 2 6 (by omega) (by omega) (by omega), he 3 6 (by omega) (by omega) (by omega),
        he 0 7 (by omega) (by omega) (by omega), he 1 7 (by omega) (by omega) (by omega),
        he 2 7 (by omega) (by omega) (by omega), he 3 7 (by omega) (by omega) (by omega),
        he 6 7 (by omega) (by omega) (by omega)]
    simp only [mul_ite_one]
  · change subMask6 (inducedMask8 hn c φ) 0 1 2 3 4 5 * 64 + nbhdMask6 (inducedMask8 hn c φ) 0 1 2 3 4 5 7 =
        flagMaskOfLists hn c 6 (φ.take 6) (φ.drop 7)
    unfold subMask6 subMask5 subMask4 nbhdMask6 flagMaskOfLists; dsimp only
    rw [getD_take_eq _ φ 6 0 (by omega), getD_take_eq _ φ 6 1 (by omega),
        getD_take_eq _ φ 6 2 (by omega), getD_take_eq _ φ 6 3 (by omega),
        getD_take_eq _ φ 6 4 (by omega), getD_take_eq _ φ 6 5 (by omega),
        getD_drop_eq _ φ 7 0,
        he 0 1 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
        he 1 2 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
        he 1 3 (by omega) (by omega) (by omega), he 2 3 (by omega) (by omega) (by omega),
        he 0 4 (by omega) (by omega) (by omega), he 1 4 (by omega) (by omega) (by omega),
        he 2 4 (by omega) (by omega) (by omega), he 3 4 (by omega) (by omega) (by omega),
        he 0 5 (by omega) (by omega) (by omega), he 1 5 (by omega) (by omega) (by omega),
        he 2 5 (by omega) (by omega) (by omega), he 3 5 (by omega) (by omega) (by omega),
        he 4 5 (by omega) (by omega) (by omega),
        he 0 7 (by omega) (by omega) (by omega), he 1 7 (by omega) (by omega) (by omega),
        he 2 7 (by omega) (by omega) (by omega), he 3 7 (by omega) (by omega) (by omega),
        he 4 7 (by omega) (by omega) (by omega), he 5 7 (by omega) (by omega) (by omega)]
    simp only [mul_ite_one]

structure FlagBlock where
  fam : Nat
  nf : Nat
  idx : Nat → Nat
  Q : Array (Array Int)

def evalBlock (b : FlagBlock) (g : Nat) : Int :=
  let i := b.idx (flagMask b.fam g false)
  let j := b.idx (flagMask b.fam g true)
  if i < b.nf && j < b.nf then (b.Q.getD i #[]).getD j 0 else 0

theorem single_col_lower_bound {n : Nat} (hn8 : 8 ≤ n) (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) (fam nf W : Nat) (hfam : fam = 0 ∨ fam = 2 ∨ fam = 4 ∨ fam = 6)
    (idx : Nat → Nat) (col : Array Int)
    (hW : ∀ i, -(W : Int) ≤ col.getD i 0 ∧ col.getD i 0 ≤ (W : Int)) :
    -((famOverlapConst fam * W * W : Nat) : Int) * (falling n 7 : Int) ≤
      sumListInt (injTuples n 8) (fun φ =>
        let i := idx (flagMask fam (inducedMask8 (by omega) c φ) false)
        let j := idx (flagMask fam (inducedMask8 (by omega) c φ) true)
        (if i < nf then col.getD i 0 else 0) * (if j < nf then col.getD j 0 else 0)) := by
  let m := (8 - fam) / 2
  have h8eq : fam + (m + m) = 8 := by rcases hfam with rfl | rfl | rfl | rfl <;> rfl
  let w : List (Fin n) → List (Fin n) → Int := fun θ α =>
    let k := idx (flagMaskOfLists (by omega) c fam θ α)
    if k < nf then col.getD k 0 else 0
  have hw : ∀ θ α, -(W : Int) ≤ w θ α ∧ w θ α ≤ (W : Int) := by
    intro θ α; dsimp only [w]; split
    · exact hW _
    · omega
  have hbase := flag_sq_lower_bound n fam m W w hw
  have heq_sum :
      sumListInt (injTuples n (fam + (m + m))) (fun φ =>
        w (φ.take fam) ((φ.drop fam).take m) * w (φ.take fam) (φ.drop (fam + m))) =
      sumListInt (injTuples n 8) (fun φ =>
        let i := idx (flagMask fam (inducedMask8 (by omega) c φ) false)
        let j := idx (flagMask fam (inducedMask8 (by omega) c φ) true)
        (if i < nf then col.getD i 0 else 0) * (if j < nf then col.getD j 0 else 0)) := by
    rw [h8eq]
    apply sumListInt_congr; intro φ _
    dsimp only [w]
    rw [flagMask_inducedMask8_false (by omega) c hsym fam hfam φ,
        flagMask_inducedMask8_true (by omega) c hsym fam hfam φ]
  rw [heq_sum] at hbase
  have hov_core : n * (falling (n - fam) m - falling (n - fam - m) m) ≤
      famOverlapConst fam * falling (n - fam - m) m := by
    rcases hfam with rfl | rfl | rfl | rfl
    · exact overlap_bound_t0_m4 hn8
    · exact overlap_bound_t2_m3 hn8
    · exact overlap_bound_t4_m2 hn8
    · exact overlap_bound_t6_m1 hn8
  have hov : falling n fam * falling (n - fam) m * (falling (n - fam) m - falling (n - fam - m) m) ≤
      famOverlapConst fam * falling n 7 := by
    have h1 := Nat.mul_le_mul_left (falling n fam * falling (n - fam) m) hov_core
    have h2 : n * (falling n fam * falling (n - fam) m * (falling (n - fam) m - falling (n - fam - m) m)) ≤
        n * (famOverlapConst fam * falling n 7) := by
      have hL : n * (falling n fam * falling (n - fam) m * (falling (n - fam) m - falling (n - fam - m) m)) =
          (falling n fam * falling (n - fam) m) * (n * (falling (n - fam) m - falling (n - fam - m) m)) := by grind
      have hR : (falling n fam * falling (n - fam) m) * (famOverlapConst fam * falling (n - fam - m) m) =
          famOverlapConst fam * falling n 8 := by
        rw [falling_8_decomp n fam m h8eq]; grind
      have h87 : falling n 8 ≤ n * falling n 7 := by
        rw [falling8_eq_falling7_mul n]
        calc falling n 7 * (n - 7) ≤ falling n 7 * n := Nat.mul_le_mul_left _ (by omega)
          _ = n * falling n 7 := Nat.mul_comm _ _
      calc n * (falling n fam * falling (n - fam) m * (falling (n - fam) m - falling (n - fam - m) m))
          = (falling n fam * falling (n - fam) m) * (n * (falling (n - fam) m - falling (n - fam - m) m)) := hL
        _ ≤ (falling n fam * falling (n - fam) m) * (famOverlapConst fam * falling (n - fam - m) m) := h1
        _ = famOverlapConst fam * falling n 8 := hR
        _ ≤ famOverlapConst fam * (n * falling n 7) := Nat.mul_le_mul_left _ h87
        _ = n * (famOverlapConst fam * falling n 7) := by grind
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hmul := Nat.mul_le_mul_right (W * W) hov
  have hint_le : ((falling n fam * falling (n - fam) m * (falling (n - fam) m - falling (n - fam - m) m) : Nat) : Int) *
      ((W * W : Nat) : Int) ≤
      ((famOverlapConst fam * W * W : Nat) : Int) * (falling n 7 : Int) := by
    have hrew : famOverlapConst fam * falling n 7 * (W * W) = famOverlapConst fam * W * W * falling n 7 := by grind
    rw [hrew] at hmul
    have hcast : ((falling n fam * falling (n - fam) m * (falling (n - fam) m - falling (n - fam - m) m) * (W * W) : Nat) : Int) ≤
        ((famOverlapConst fam * W * W * falling n 7 : Nat) : Int) := Int.ofNat_le.mpr hmul
    rw [Int.natCast_mul (falling n fam * falling (n - fam) m * (falling (n - fam) m - falling (n - fam - m) m)),
        Int.natCast_mul (famOverlapConst fam * W * W)] at hcast
    exact hcast
  have hneg := Int.neg_le_neg hint_le
  rw [← Int.neg_mul, ← Int.neg_mul] at hneg
  exact Int.le_trans hneg hbase

theorem evalBlock_lower_bound {n : Nat} (hn8 : 8 ≤ n) (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) (b : FlagBlock)
    (hfam : b.fam = 0 ∨ b.fam = 2 ∨ b.fam = 4 ∨ b.fam = 6)
    (L : List (Array Int)) (W : Nat)
    (hW : ∀ col ∈ L, ∀ i, -(W : Int) ≤ col.getD i 0 ∧ col.getD i 0 ≤ (W : Int))
    (hfac : ∀ i j, i < b.nf → j < b.nf →
      (b.Q.getD i #[]).getD j 0 = sumListInt L (fun col => col.getD i 0 * col.getD j 0)) :
    -((L.length * (famOverlapConst b.fam * W * W) : Nat) : Int) * (falling n 7 : Int) ≤
      sumListInt (injTuples n 8) (fun φ => evalBlock b (inducedMask8 (by omega) c φ)) := by
  have hpoint : ∀ φ ∈ injTuples n 8,
      evalBlock b (inducedMask8 (by omega) c φ) =
      sumListInt L (fun col =>
        let i := b.idx (flagMask b.fam (inducedMask8 (by omega) c φ) false)
        let j := b.idx (flagMask b.fam (inducedMask8 (by omega) c φ) true)
        (if i < b.nf then col.getD i 0 else 0) * (if j < b.nf then col.getD j 0 else 0)) := by
    intro φ _
    unfold evalBlock
    by_cases hi : b.idx (flagMask b.fam (inducedMask8 (by omega) c φ) false) < b.nf
    · by_cases hj : b.idx (flagMask b.fam (inducedMask8 (by omega) c φ) true) < b.nf
      · simp only [hi, hj, Bool.and_self, ↓reduceIte, decide_true]
        exact hfac _ _ hi hj
      · simp only [hi, hj, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
        exact (sumListInt_zero_fn L).symm
    · simp only [hi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      exact (sumListInt_zero_fn L).symm
  rw [sumListInt_congr _ _ _ hpoint, sumListInt_comm]
  have hterm : ∀ col ∈ L,
      -((famOverlapConst b.fam * W * W : Nat) : Int) * (falling n 7 : Int) ≤
      sumListInt (injTuples n 8) (fun φ =>
        let i := b.idx (flagMask b.fam (inducedMask8 (by omega) c φ) false)
        let j := b.idx (flagMask b.fam (inducedMask8 (by omega) c φ) true)
        (if i < b.nf then col.getD i 0 else 0) * (if j < b.nf then col.getD j 0 else 0)) :=
    fun col hcol => single_col_lower_bound hn8 c hsym b.fam b.nf W hfam b.idx col (hW col hcol)
  have hle := sumListInt_le L _ _ hterm
  rw [sumListInt_const] at hle
  have hrew : (L.length : Int) * (-((famOverlapConst b.fam * W * W : Nat) : Int) * (falling n 7 : Int)) =
      -((L.length * (famOverlapConst b.fam * W * W) : Nat) : Int) * (falling n 7 : Int) := by
    rw [Int.natCast_mul L.length (famOverlapConst b.fam * W * W)]
    simp only [Int.mul_neg, Int.neg_mul, Int.mul_assoc]
  rw [hrew] at hle
  exact hle

theorem ramsey_k5_of_canon8_cert (canon8 : List Nat) (F : Nat → Int)
    (scale target err_F : Nat)
    (hscale : 0 < scale)
    (hratio : 152415 * (56 * scale) ≤ 100000000 * target)
    (hcov : ∀ g, g < 2 ^ 28 → ∃ g_c ∈ canon8, GraphIso 8 g g_c)
    (hpsd : ∀ (n : Nat) (hn : 8 ≤ n) (c : Fin n → Fin n → Bool), IsSymmetric c →
      -(err_F : Int) * (falling n 7 : Int) ≤
        sumListInt (injTuples n 8) (fun φ => F (inducedMask8 (by omega) c φ)))
    (hcanon : ∀ g_c ∈ canon8,
      (target : Int) + sym8 F g_c ≤ (scale : Int) * (monoCliques5Mask8 g_c : Int)) :
    TargetStatement := by
  apply ramsey_k5_of_int_lower_bound scale target (80640 * err_F) hscale hratio
  intro n hn c hsym
  have hall : ∀ g, g < 2 ^ 28 →
      (target : Int) + sym8 F g ≤ (scale : Int) * (monoCliques5Mask8 g : Int) := by
    intro g hg
    obtain ⟨g_c, hmem, hiso⟩ := hcov g hg
    rw [sym8_graphIso_inv F hiso, monoCliques5Mask8_graphIso_inv hiso]
    exact hcanon g_c hmem
  have hsum_le :
      sumListInt (injTuples n 8) (fun φ => (target : Int) + sym8 F (inducedMask8 (by omega) c φ)) ≤
      sumListInt (injTuples n 8) (fun φ => (scale : Int) * (monoCliques5Mask8 (inducedMask8 (by omega) c φ) : Int)) :=
    sumListInt_le _ _ _ fun φ _ => hall _ (inducedMask8_lt (by omega) c φ)
  rw [sumListInt_add, sumListInt_const, injTuples_length, sumListInt_mul_left] at hsum_le
  have hsym' : IsSymmetric (fun u v => !(c u v)) := fun u v => congrArg (!·) (hsym u v)
  have hp1 := hpsd n hn c hsym
  have hp2 := hpsd n hn (fun u v => !(c u v)) hsym'
  have hsym_lb : -((80640 * err_F : Nat) : Int) * (falling n 7 : Int) ≤
      sumListInt (injTuples n 8) (fun φ => sym8 F (inducedMask8 (by omega) c φ)) := by
    rw [sum_injTuples8_sym8 (by omega) c hsym F]
    have hadd : -((2 * err_F : Nat) : Int) * (falling n 7 : Int) ≤
        sumListInt (injTuples n 8) (fun φ => F (inducedMask8 (by omega) c φ)) +
        sumListInt (injTuples n 8) (fun φ => F (inducedMask8 (by omega) (fun u v => !(c u v)) φ)) := by
      have h2 : -((2 * err_F : Nat) : Int) * (falling n 7 : Int) =
          -(err_F : Int) * (falling n 7 : Int) + -(err_F : Int) * (falling n 7 : Int) := by
        rw [Int.natCast_mul 2 err_F]; grind
      rw [h2]; omega
    have h40 := Int.mul_le_mul_of_nonneg_left hadd (by omega : (0 : Int) ≤ 40320)
    have hrew : (40320 : Int) * (-((2 * err_F : Nat) : Int) * (falling n 7 : Int)) =
        -((80640 * err_F : Nat) : Int) * (falling n 7 : Int) := by
      rw [Int.natCast_mul 2 err_F, Int.natCast_mul 80640 err_F]; grind
    rw [hrew] at h40
    exact h40
  have hmul_comm : (falling n 8 : Int) * (target : Int) = (target : Int) * (falling n 8 : Int) :=
    Int.mul_comm _ _
  have hneg_eq : (target : Int) * (falling n 8 : Int) - ((80640 * err_F : Nat) : Int) * (falling n 7 : Int) =
      (target : Int) * (falling n 8 : Int) + -((80640 * err_F : Nat) : Int) * (falling n 7 : Int) := by
    rw [Int.neg_mul]; omega
  rw [hneg_eq, ← hmul_comm]
  omega

end C89bRamseyK5
