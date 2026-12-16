module

public import RamseyK5.Core
public import RamseyK5.Statement


@[expose] public section

namespace C89bRamseyK5


theorem falling_split (n a b : Nat) :
    falling n (a + b) = falling n a * falling (n - a) b := by
  induction a generalizing n with
  | zero => simp [falling]
  | succ a ih =>
    have hsucc : a + 1 + b = (a + b) + 1 := by omega
    rw [hsucc, falling, falling, ih (n - 1), Nat.mul_assoc]
    have hsub : n - (a + 1) = n - 1 - a := by omega
    rw [hsub]

theorem falling_8_decomp (n t m : Nat) (h : t + (m + m) = 8) :
    falling n 8 = falling n t * falling (n - t) m * falling (n - t - m) m := by
  have h1 : falling n 8 = falling n (t + (m + m)) := by rw [h]
  rw [h1, falling_split n t (m + m), falling_split (n - t) m m, Nat.mul_assoc]

theorem overlap_bound_t6_m1 {n : Nat} (hn : 8 ≤ n) :
    n * (falling (n - 6) 1 - falling (n - 7) 1) ≤ 8 * falling (n - 7) 1 := by
  simp only [falling, Nat.mul_one]
  have hd : n - 6 - (n - 7) = 1 := by omega
  rw [hd, Nat.mul_one]
  omega

theorem overlap_bound_t4_m2 {n : Nat} (hn : 8 ≤ n) :
    n * (falling (n - 4) 2 - falling (n - 6) 2) ≤ 40 * falling (n - 6) 2 := by
  simp only [falling, Nat.mul_one]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hsub : k + 7 - 4 = k + 3 ∧ k + 3 - 1 = k + 2 ∧ k + 7 - 6 = k + 1 ∧ k + 1 - 1 = k := by omega
  rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2]
  have hdiff : (k + 3) * (k + 2) - (k + 1) * k = 4 * k + 6 := by
    have heq : (k + 3) * (k + 2) = (k + 1) * k + (4 * k + 6) := by grind
    omega
  rw [hdiff]
  have hmul1 : (k + 7) * (4 * k + 6) = 4 * (k * k) + 34 * k + 42 := by grind
  have hmul2 : 40 * ((k + 1) * k) = 40 * (k * k) + 40 * k := by grind
  rw [hmul1, hmul2]
  have hkk : 1 ≤ k * k := Nat.mul_pos hk1 hk1
  omega

theorem overlap_bound_t2_m3 {n : Nat} (hn : 8 ≤ n) :
    n * (falling (n - 2) 3 - falling (n - 5) 3) ≤ 160 * falling (n - 5) 3 := by
  simp only [falling, Nat.mul_one]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hsub :
      k + 7 - 2 = k + 5 ∧ k + 5 - 1 = k + 4 ∧ k + 4 - 1 = k + 3 ∧
      k + 7 - 5 = k + 2 ∧ k + 2 - 1 = k + 1 ∧ k + 1 - 1 = k := by omega
  rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2]
  have hdiff : (k + 5) * ((k + 4) * (k + 3)) - (k + 2) * ((k + 1) * k) = 9 * (k * k) + 45 * k + 60 := by
    have hA : (k + 5) * ((k + 4) * (k + 3)) = k * (k * k) + 12 * (k * k) + 47 * k + 60 := by grind
    have hB : (k + 2) * ((k + 1) * k) = k * (k * k) + 3 * (k * k) + 2 * k := by grind
    omega
  rw [hdiff]
  have hLHS : (k + 7) * (9 * (k * k) + 45 * k + 60) = 9 * (k * (k * k)) + 108 * (k * k) + 375 * k + 420 := by grind
  have hRHS : 160 * ((k + 2) * ((k + 1) * k)) = 160 * (k * (k * k)) + 480 * (k * k) + 320 * k := by grind
  rw [hLHS, hRHS]
  have hk2 : k ≤ k * k := Nat.le_mul_self k
  have hk3 : k * k ≤ k * (k * k) := Nat.le_mul_of_pos_left (k * k) hk1
  have hk1_sq : 1 ≤ k * k := Nat.mul_pos hk1 hk1
  omega

theorem overlap_bound_t0_m4 {n : Nat} (hn : 8 ≤ n) :
    n * (falling n 4 - falling (n - 4) 4) ≤ 600 * falling (n - 4) 4 := by
  simp only [falling, Nat.mul_one]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hsub :
      k + 7 - 1 = k + 6 ∧ k + 6 - 1 = k + 5 ∧ k + 5 - 1 = k + 4 ∧
      k + 7 - 4 = k + 3 ∧ k + 3 - 1 = k + 2 ∧ k + 2 - 1 = k + 1 ∧
      k + 1 - 1 = k := by omega
  rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1, hsub.2.2.2.2.2.2]
  let k2 := k * k
  let k3 := k * k2
  let k4 := k * k3
  have hA : (k + 7) * ((k + 6) * ((k + 5) * (k + 4))) =
      k4 + 22 * k3 + 179 * k2 + 638 * k + 840 := by
    dsimp only [k4, k3, k2]; grind
  have hB : (k + 3) * ((k + 2) * ((k + 1) * k)) =
      k4 + 6 * k3 + 11 * k2 + 6 * k := by
    dsimp only [k4, k3, k2]; grind
  have hdiff : (k + 7) * ((k + 6) * ((k + 5) * (k + 4))) - (k + 3) * ((k + 2) * ((k + 1) * k)) =
      16 * k3 + 168 * k2 + 632 * k + 840 := by omega
  rw [hdiff, hB]
  have hLHS : (k + 7) * (16 * k3 + 168 * k2 + 632 * k + 840) =
      16 * k4 + 280 * k3 + 1808 * k2 + 5264 * k + 5880 := by
    dsimp only [k4, k3, k2]; grind
  rw [hLHS]
  have h12 : k ≤ k2 := Nat.le_mul_self k
  have h23 : k2 ≤ k3 := Nat.le_mul_of_pos_left k2 hk1
  have h34 : k3 ≤ k4 := Nat.le_mul_of_pos_left k3 hk1
  have hk2_pos : 1 ≤ k2 := Nat.mul_pos hk1 hk1
  omega


theorem liminf_of_finite_bound {P Q C_err : Nat} (hQ : 0 < Q)
    (hfin : ∀ (n : Nat), 8 ≤ n →
      ∀ (c : Fin n → Fin n → Bool), IsSymmetric c →
        P * n * choose5 n ≤ Q * n * monoCliques5 n c + C_err * choose5 n) :
    ∀ (a b : Nat), a * Q < b * P →
      ∃ N0 : Nat, ∀ (n : Nat), N0 ≤ n →
        ∀ (c : Fin n → Fin n → Bool), IsSymmetric c →
          a * choose5 n ≤ b * monoCliques5 n c := by
  intro a b hab
  refine ⟨max 8 (b * C_err + 1), fun n hn c hsym => ?_⟩
  have hn8 : 8 ≤ n := Nat.le_trans (Nat.le_max_left ..) hn
  have hnb : b * C_err + 1 ≤ n := Nat.le_trans (Nat.le_max_right ..) hn
  have hpos : 0 < n := by omega
  have hbase := hfin n hn8 c hsym
  have hmul : b * (P * n * choose5 n) ≤ b * (Q * n * monoCliques5 n c + C_err * choose5 n) :=
    Nat.mul_le_mul_left b hbase
  have hstep : a * Q * n + b * C_err ≤ b * P * n := by
    have h1 : (a * Q + 1) * n ≤ (b * P) * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have h1 : (a * Q * n + b * C_err) * choose5 n ≤ (b * P * n) * choose5 n :=
    Nat.mul_le_mul_right (choose5 n) hstep
  have h2 : b * (P * n * choose5 n) = (b * P * n) * choose5 n := by
    simp only [Nat.mul_assoc]
  have h3 : b * (Q * n * monoCliques5 n c + C_err * choose5 n) =
      (Q * n) * (b * monoCliques5 n c) + (b * C_err) * choose5 n := by
    rw [Nat.mul_add]; simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [Nat.add_mul] at h1
  have h4 : (Q * n) * (a * choose5 n) ≤ (Q * n) * (b * monoCliques5 n c) := by
    have hrew : a * Q * n * choose5 n = (Q * n) * (a * choose5 n) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    omega
  exact Nat.le_of_mul_le_mul_left h4 (Nat.mul_pos hQ hpos)


theorem sumListNat_eq_add_erase {α : Type} [DecidableEq α] {l : List α} {x : α} (hx : x ∈ l)
    (f : α → Nat) :
    sumListNat l f = f x + sumListNat (l.erase x) f := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax; simp [sumListNat]
    · have hxt : x ∈ t := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ h' => exact h'
      have hne : ¬(a == x) = true := by simp [hax]
      simp only [sumListNat, List.erase_cons_tail hne, ih hxt]
      omega

theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) (a : α) :
    a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : x = a
    · subst h; simp [hnd.1]
    · have hne : ¬(x == a) = true := by simp [h]
      rw [List.erase_cons_tail hne, List.mem_cons]
      rintro (rfl | ht)
      · exact h rfl
      · exact ih hnd.2 ht

theorem nodup_map_of_inj_on {α β : Type} {l : List α} (hnd : l.Nodup) {g : α → β}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) : (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hgb⟩
    have hba := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hgb
    subst hba
    exact hnd.1 hb

theorem nodup_append_of {α : Type} {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hdisj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rw [List.mem_append]
    rintro (ht | hl2)
    · exact h1.1 ht
    · exact hdisj a (List.mem_cons_self ..) hl2

theorem nodup_flatMap_of {α β : Type} {l : List α} (hnd : l.Nodup) {g : α → List β}
    (hg : ∀ a ∈ l, (g a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y ∈ g a, y ∉ g b) :
    (l.flatMap g).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    apply nodup_append_of (hg a (List.mem_cons_self ..))
    · exact ih hnd.2 (fun b hb => hg b (List.mem_cons_of_mem a hb))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne)
    · intro y hya hyt
      rw [List.mem_flatMap] at hyt
      rcases hyt with ⟨b, hb, hyb⟩
      have hab : a ≠ b := fun h => hnd.1 (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab y hya hyb

theorem sumListNat_eq_of_nodup_equiv {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → Nat) :
    sumListNat l1 f = sumListNat l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b t2 =>
      have := (heq b).mpr (List.mem_cons_self ..)
      cases this
  | cons a t1 ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := (heq a).mp (List.mem_cons_self ..)
    rw [sumListNat, sumListNat_eq_add_erase ha2 f]
    congr 1
    apply ih h1.2 (h2.erase a)
    intro x
    constructor
    · intro hxt1
      have hxa : x ≠ a := fun h => h1.1 (h ▸ hxt1)
      have hxl2 : x ∈ l2 := (heq x).mp (List.mem_cons_of_mem a hxt1)
      exact (List.mem_erase_of_ne hxa).mpr hxl2
    · intro hxer
      have hxa : x ≠ a := fun h => not_mem_erase_of_nodup h2 a (h ▸ hxer)
      have hxl2 : x ∈ l2 := List.mem_of_mem_erase hxer
      have hxa1 := (heq x).mpr hxl2
      cases hxa1 with
      | head => exact absurd rfl hxa
      | tail _ h' => exact h'

theorem sumListNat_map_nat {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumListNat (l.map g) f = sumListNat l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumListNat, ih]

theorem sumListNat_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    {l1 : List α} {l2 : List β} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (g : α → β) (gInv : β → α)
    (hg_mem : ∀ a ∈ l1, g a ∈ l2)
    (hgi_mem : ∀ b ∈ l2, gInv b ∈ l1)
    (hl : ∀ a ∈ l1, gInv (g a) = a)
    (hr : ∀ b ∈ l2, g (gInv b) = b)
    (f : β → Nat) :
    sumListNat l1 (fun a => f (g a)) = sumListNat l2 f := by
  rw [← sumListNat_map_nat l1 g f]
  have hmap_nd : (l1.map g).Nodup := nodup_map_of_inj_on h1 fun a ha b hb hab => by
    have := congrArg gInv hab
    rw [hl a ha, hl b hb] at this
    exact this
  apply sumListNat_eq_of_nodup_equiv hmap_nd h2
  intro b
  constructor
  · intro hb
    rw [List.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩
    exact hg_mem a ha
  · intro hb
    rw [List.mem_map]
    exact ⟨gInv b, hgi_mem b hb, hr b hb⟩

theorem injFrom_nodup {α : Type} [DecidableEq α] (k : Nat) {l : List α} (hnd : l.Nodup) :
    (injFrom k l).Nodup := by
  induction k generalizing l with
  | zero => simp [injFrom]
  | succ k ih =>
    simp only [injFrom]
    apply nodup_flatMap_of hnd
    · intro x _
      exact nodup_map_of_inj_on (ih (hnd.erase x)) (fun _ _ _ _ h => (List.cons.inj h).2)
    · intro a _ b _ hab xs hxa hxb
      rw [List.mem_map] at hxa hxb
      rcases hxa with ⟨_, _, rfl⟩
      rcases hxb with ⟨_, _, hcons⟩
      exact hab (List.cons.inj hcons).1.symm

theorem injFrom_mem_iff {α : Type} [DecidableEq α] (k : Nat) {l : List α} (hnd : l.Nodup)
    (xs : List α) :
    xs ∈ injFrom k l ↔ xs.length = k ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∈ l := by
  induction k generalizing l xs with
  | zero =>
    simp only [injFrom, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [injFrom, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, ys, hys, rfl⟩
      obtain ⟨hl, hndy, hsub⟩ := (ih (hnd.erase a) ys).mp hys
      refine ⟨by simp [hl], List.nodup_cons.mpr ⟨?_, hndy⟩, ?_⟩
      · intro hay
        exact not_mem_erase_of_nodup hnd a (hsub a hay)
      · intro x hx
        cases hx with
        | head => exact ha
        | tail _ h' => exact List.mem_of_mem_erase (hsub x h')
    · rintro ⟨hlen, hndxs, hsub⟩
      cases xs with
      | nil => simp at hlen
      | cons a ys =>
        rw [List.nodup_cons] at hndxs
        have ha : a ∈ l := hsub a (List.mem_cons_self ..)
        refine ⟨a, ha, ys, ?_, rfl⟩
        apply (ih (hnd.erase a) ys).mpr
        refine ⟨by simp at hlen; omega, hndxs.2, fun y hy => ?_⟩
        have hya : y ≠ a := fun h => hndxs.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hya).mpr (hsub y (List.mem_cons_of_mem a hy))

end C89bRamseyK5
