module

public import RamseyK5.UltraT6


@[expose] public section

namespace C89bRamseyK5

theorem perm6At_lt_64 (p i : Nat) : perm6At p i < 64 := by
  unfold perm6At
  rw [show (63 : Nat) = (1 <<< 6) - 1 by rfl, land_two_pow_sub_one]
  exact Nat.mod_lt _ (by decide)

theorem permNbhd6_id (nb : Nat) (hnb : nb < 64) : permNbhd6 [0, 1, 2, 3, 4, 5] nb = nb := by
  unfold permNbhd6 bit6
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.pow_zero, Nat.div_one]
  have h1 : (2 : Nat) ^ 1 = 2 := rfl
  have h2 : (2 : Nat) ^ 2 = 4 := rfl
  have h3 : (2 : Nat) ^ 3 = 8 := rfl
  have h4 : (2 : Nat) ^ 4 = 16 := rfl
  have h5 : (2 : Nat) ^ 5 = 32 := rfl
  rw [h1, h2, h3, h4, h5]
  omega

private theorem bit6_permNbhd6 (a : List Nat) (nb k : Nat) (hk : k < 6) :
    bit6 (permNbhd6 a nb) k = bit6 nb (a.getD k 0) := by
  have hmod2 : ∀ b y : Nat, b < 2 → (b + 2 * y) % 2 = b := fun b y hb => by omega
  have hdiv2 : ∀ b y : Nat, b < 2 → (b + 2 * y) / 2 = y := fun b y hb => by omega
  let b0 := bit6 nb (a.getD 0 0); let b1 := bit6 nb (a.getD 1 0)
  let b2 := bit6 nb (a.getD 2 0); let b3 := bit6 nb (a.getD 3 0)
  let b4 := bit6 nb (a.getD 4 0); let b5 := bit6 nb (a.getD 5 0)
  have hb0 : b0 < 2 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 2 := Nat.mod_lt _ (by decide)
  have hb2 : b2 < 2 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 2 := Nat.mod_lt _ (by decide)
  have hb4 : b4 < 2 := Nat.mod_lt _ (by decide)
  have hb5 : b5 < 2 := Nat.mod_lt _ (by decide)
  let m5 := b5
  let m4 := b4 + 2 * m5
  let m3 := b3 + 2 * m4
  let m2 := b2 + 2 * m3
  let m1 := b1 + 2 * m2
  let m0 := b0 + 2 * m1
  have hm_eq : permNbhd6 a nb = m0 := by
    unfold permNbhd6
    dsimp only [m0, m1, m2, m3, m4, m5, b0, b1, b2, b3, b4, b5]; omega
  rw [hm_eq]
  unfold bit6
  have hd1 : m0 / 2 = m1 := hdiv2 b0 m1 hb0
  have hd2 : m0 / 4 = m2 := by rw [show (4 : Nat) = 2 * 2 by rfl, ← Nat.div_div_eq_div_mul, hd1]; exact hdiv2 b1 m2 hb1
  have hd3 : m0 / 8 = m3 := by rw [show (8 : Nat) = 4 * 2 by rfl, ← Nat.div_div_eq_div_mul, hd2]; exact hdiv2 b2 m3 hb2
  have hd4 : m0 / 16 = m4 := by rw [show (16 : Nat) = 8 * 2 by rfl, ← Nat.div_div_eq_div_mul, hd3]; exact hdiv2 b3 m4 hb3
  have hd5 : m0 / 32 = m5 := by rw [show (32 : Nat) = 16 * 2 by rfl, ← Nat.div_div_eq_div_mul, hd4]; exact hdiv2 b4 m5 hb4
  match k, hk with
  | 0, _ => simp only [Nat.pow_zero, Nat.div_one]; exact hmod2 b0 m1 hb0
  | 1, _ => rw [show (2 : Nat) ^ 1 = 2 by rfl, hd1]; exact hmod2 b1 m2 hb1
  | 2, _ => rw [show (2 : Nat) ^ 2 = 4 by rfl, hd2]; exact hmod2 b2 m3 hb2
  | 3, _ => rw [show (2 : Nat) ^ 3 = 8 by rfl, hd3]; exact hmod2 b3 m4 hb3
  | 4, _ => rw [show (2 : Nat) ^ 4 = 16 by rfl, hd4]; exact hmod2 b4 m5 hb4
  | 5, _ => rw [show (2 : Nat) ^ 5 = 32 by rfl, hd5]; exact Nat.mod_eq_of_lt hb5
  | _ + 6, hk => omega

theorem permNbhd6_comp (a b : List Nat) (_ha : a ∈ allPerms6) (hb : b ∈ allPerms6) (nb : Nat) :
    permNbhd6 b (permNbhd6 a nb) = permNbhd6 (applyPermList a b) nb := by
  have hnd05 : ([0, 1, 2, 3, 4, 5] : List Nat).Nodup := by decide
  obtain ⟨hb_len, _, hb_sub⟩ := (injFrom_mem_iff 6 hnd05 b).mp hb
  have hblt (k : Nat) (hk : k < 6) : b.getD k 0 < 6 := by
    rw [list_getD_eq_getElem b k (by omega)]
    have := hb_sub (b[k]'(by omega)) (List.getElem_mem (by omega))
    simp at this; omega
  have hget (k : Nat) (hk : k < 6) : (applyPermList a b).getD k 0 = a.getD (b.getD k 0) 0 := by
    have hk1 : k < (applyPermList a b).length := by simp [applyPermList, hb_len, hk]
    rw [list_getD_eq_getElem _ k hk1]; simp only [applyPermList, List.getElem_map]
    rw [← list_getD_eq_getElem b k (by omega) 0]
  change bit6 (permNbhd6 a nb) (b.getD 0 0) + 2 * bit6 (permNbhd6 a nb) (b.getD 1 0) +
         4 * bit6 (permNbhd6 a nb) (b.getD 2 0) + 8 * bit6 (permNbhd6 a nb) (b.getD 3 0) +
         16 * bit6 (permNbhd6 a nb) (b.getD 4 0) + 32 * bit6 (permNbhd6 a nb) (b.getD 5 0) =
         bit6 nb ((applyPermList a b).getD 0 0) + 2 * bit6 nb ((applyPermList a b).getD 1 0) +
         4 * bit6 nb ((applyPermList a b).getD 2 0) + 8 * bit6 nb ((applyPermList a b).getD 3 0) +
         16 * bit6 nb ((applyPermList a b).getD 4 0) + 32 * bit6 nb ((applyPermList a b).getD 5 0)
  rw [bit6_permNbhd6 a nb _ (hblt 0 (by omega)),
      bit6_permNbhd6 a nb _ (hblt 1 (by omega)),
      bit6_permNbhd6 a nb _ (hblt 2 (by omega)),
      bit6_permNbhd6 a nb _ (hblt 3 (by omega)),
      bit6_permNbhd6 a nb _ (hblt 4 (by omega)),
      bit6_permNbhd6 a nb _ (hblt 5 (by omega)),
      hget 0 (by omega), hget 1 (by omega), hget 2 (by omega),
      hget 3 (by omega), hget 4 (by omega), hget 5 (by omega)]

def checkPackedPerms6 (pairs : List (List Nat × Nat)) : Bool :=
  pairs.all fun rp =>
    isPerm6Bool rp.1 && (List.range 64).all (fun i => perm6At rp.2 i == permNbhd6 rp.1 i)

theorem symStep6_advance (Qbits QShift QbitsA QShiftA QbitsB QShiftB : Nat)
    (qOrig rowA rowB : Nat → Nat)
    (S_prev : List (List Nat))
    (hS_prev_mem : ∀ h ∈ S_prev, h ∈ allPerms6)
    (hprev : ∀ i, i < 64 → ∀ j, j < 64 →
      fastRowCell QbitsA QShiftA (rowA i) j =
        sumListInt S_prev (fun ρ => fastRowCell Qbits QShift (qOrig (permNbhd6 ρ i)) (permNbhd6 ρ j)))
    (pairs : List (List Nat × Nat))
    (hpairs : checkPackedPerms6 pairs = true)
    (hstep : checkSymStepList6 QbitsA QShiftA QbitsB QShiftB (pairs.map Prod.snd) rowA rowB = true) :
    ∀ i, i < 64 → ∀ j, j < 64 →
      fastRowCell QbitsB QShiftB (rowB i) j =
        sumListInt (pairs.flatMap fun rp => S_prev.map (applyPermList rp.1)) (fun ρ =>
          fastRowCell Qbits QShift (qOrig (permNbhd6 ρ i)) (permNbhd6 ρ j)) := by
  intro i hi j hj
  have hst := checkSymStepList6_sound QbitsA QShiftA QbitsB QShiftB (pairs.map Prod.snd) rowA rowB hstep i hi j hj
  rw [hst, sumListInt_map, sumListInt_flatMap]
  apply sumListInt_congr
  intro rp hrp
  have hrp_ok := List.all_eq_true.mp hpairs rp hrp
  simp only [Bool.and_eq_true] at hrp_ok
  have hr_mem : rp.1 ∈ allPerms6 := isPerm6Bool_sound hrp_ok.1
  have hpi : perm6At rp.2 i = permNbhd6 rp.1 i :=
    beq_iff_eq.mp (List.all_eq_true.mp hrp_ok.2 i (List.mem_range.mpr hi))
  have hpj : perm6At rp.2 j = permNbhd6 rp.1 j :=
    beq_iff_eq.mp (List.all_eq_true.mp hrp_ok.2 j (List.mem_range.mpr hj))
  rw [hpi, hpj, hprev _ (permNbhd6_lt_64 rp.1 i) _ (permNbhd6_lt_64 rp.1 j), sumListInt_map]
  apply sumListInt_congr
  intro h hh
  have hh_mem := hS_prev_mem h hh
  rw [permNbhd6_comp rp.1 h hr_mem hh_mem i, permNbhd6_comp rp.1 h hr_mem hh_mem j]

theorem applyPermList_mem_allPerms6 (a b : List Nat) (ha : a ∈ allPerms6) (hb : b ∈ allPerms6) :
    applyPermList a b ∈ allPerms6 := by
  have hnd05 : ([0, 1, 2, 3, 4, 5] : List Nat).Nodup := by decide
  obtain ⟨ha_len, ha_nd, ha_sub⟩ := (injFrom_mem_iff 6 hnd05 a).mp ha
  obtain ⟨hb_len, hb_nd, hb_sub⟩ := (injFrom_mem_iff 6 hnd05 b).mp hb
  have hmem_lt (l : List Nat) (hl : ∀ x ∈ l, x ∈ [0, 1, 2, 3, 4, 5]) : ∀ x ∈ l, x < 6 := by
    intro x hx; have := hl x hx; simp at this; omega
  have hlen : (applyPermList a b).length = 6 := by simp [applyPermList, hb_len]
  have hsub : ∀ x ∈ applyPermList a b, x ∈ [0, 1, 2, 3, 4, 5] := by
    intro x hx
    simp only [applyPermList, List.mem_map] at hx
    rcases hx with ⟨k, hk, rfl⟩
    have hk6 := hmem_lt b hb_sub k hk
    rw [list_getD_eq_getElem a k (by omega)]
    exact ha_sub _ (List.getElem_mem (by omega))
  have hnd : (applyPermList a b).Nodup := by
    unfold applyPermList
    have hinj : ∀ x ∈ b, ∀ y ∈ b, a.getD x 0 = a.getD y 0 → x = y := by
      intro x hx y hy heq
      have hx6 := hmem_lt b hb_sub x hx
      have hy6 := hmem_lt b hb_sub y hy
      rw [list_getD_eq_getElem a x (by omega), list_getD_eq_getElem a y (by omega)] at heq
      exact nodup_getElem_inj ha_nd (by omega) (by omega) heq
    clear hlen hsub hb hb_len
    induction b with
    | nil => simp
    | cons hd tl ih =>
      obtain ⟨hhd, htl⟩ := List.nodup_cons.mp hb_nd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih htl (fun x hx => hb_sub x (List.mem_cons_of_mem hd hx))
        (fun x hx y hy => hinj x (List.mem_cons_of_mem hd hx) y (List.mem_cons_of_mem hd hy))⟩
      intro hmem
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, heq⟩
      have := hinj y (List.mem_cons_of_mem hd hy) hd (List.mem_cons_self ..) heq
      exact hhd (this ▸ hy)
  exact (injFrom_mem_iff 6 hnd05 _).mpr ⟨hlen, hnd, hsub⟩

theorem step6_mem_allPerms6 (S_prev : List (List Nat))
    (hS : ∀ h ∈ S_prev, h ∈ allPerms6)
    (pairs : List (List Nat × Nat)) (hp : checkPackedPerms6 pairs = true) :
    ∀ ρ ∈ pairs.flatMap (fun rp => S_prev.map (applyPermList rp.1)), ρ ∈ allPerms6 := by
  intro ρ hρ
  simp only [List.mem_flatMap, List.mem_map] at hρ
  rcases hρ with ⟨rp, hrp, h, hh, rfl⟩
  have hrp_ok := List.all_eq_true.mp hp rp hrp
  simp only [Bool.and_eq_true] at hrp_ok
  exact applyPermList_mem_allPerms6 rp.1 h (isPerm6Bool_sound hrp_ok.1) (hS h hh)

theorem sumListInt_eq_of_nodup_sub_length {α : Type} [DecidableEq α]
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hlen : l1.length = l2.length) (hsub : ∀ x ∈ l1, x ∈ l2) (f : α → Int) :
    sumListInt l1 f = sumListInt l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t ih =>
    obtain ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp h1
    have ha_in : a ∈ l2 := hsub a (List.mem_cons_self ..)
    rw [sumListInt_eq_add_erase ha_in]
    simp only [sumListInt]
    congr 1
    have hlen' : t.length = (l2.erase a).length := by
      rw [List.length_erase_of_mem ha_in]; simp at hlen; omega
    exact ih (l2.erase a) ht_nd (List.Nodup.erase a h2) hlen' (fun x hx => by
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx)))

def checkCosetReps6 (rm m : Nat) (pairs : List (List Nat × Nat)) : Bool :=
  checkPackedPerms6 pairs &&
  decide (pairs.map fun rp => rp.1.getD m 0).Nodup &&
  pairs.all fun rp =>
    (relabel6 rm rp.1 == rm) && (List.range m).all (fun t => rp.1.getD t 0 == t)

private theorem relabel6_comp (rm : Nat) (aL bL : List Nat)
    (hb : bL ∈ allPerms6)
    (hrm_a : relabel6 rm aL = rm) (hrm_b : relabel6 rm bL = rm) :
    relabel6 rm (applyPermList aL bL) = rm := by
  have h1 : relabel6 rm (applyPermList aL bL) = maskOf6 rm (applyPermList aL bL) := rfl
  have h2 : maskOf6 rm aL = relabel6 rm aL := rfl
  rw [h1, maskOf6_applyPermList rm aL bL hb, h2, hrm_a, hrm_b]

theorem step6_invariants (rm m : Nat) (hm : m < 6)
    (S_prev : List (List Nat))
    (h_nd : S_prev.Nodup)
    (h_mem : ∀ h ∈ S_prev, h ∈ allPerms6)
    (h_fix_rm : ∀ h ∈ S_prev, relabel6 rm h = rm)
    (h_fix_m : ∀ h ∈ S_prev, ∀ t, t ≤ m → h.getD t 0 = t)
    (pairs : List (List Nat × Nat))
    (hchk : checkCosetReps6 rm m pairs = true) :
    let S_next := pairs.flatMap fun rp => S_prev.map (applyPermList rp.1)
    S_next.Nodup ∧
    (∀ ρ ∈ S_next, ρ ∈ allPerms6) ∧
    (∀ ρ ∈ S_next, relabel6 rm ρ = rm) ∧
    (∀ ρ ∈ S_next, ∀ t, t < m → ρ.getD t 0 = t) := by
  unfold checkCosetReps6 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hpairs, hreps_nd⟩, hreps_fix⟩ := hchk
  have hnd05 : ([0, 1, 2, 3, 4, 5] : List Nat).Nodup := by decide
  have h_mem_next : ∀ ρ ∈ pairs.flatMap (fun rp => S_prev.map (applyPermList rp.1)), ρ ∈ allPerms6 :=
    step6_mem_allPerms6 S_prev h_mem pairs hpairs
  have h_fix_rm_next : ∀ ρ ∈ pairs.flatMap (fun rp => S_prev.map (applyPermList rp.1)), relabel6 rm ρ = rm := by
    intro ρ hρ
    simp only [List.mem_flatMap, List.mem_map] at hρ
    rcases hρ with ⟨rp, hrp, h, hh, rfl⟩
    have hrp_ok := List.all_eq_true.mp hpairs rp hrp
    simp only [Bool.and_eq_true] at hrp_ok
    have hrf := List.all_eq_true.mp hreps_fix rp hrp
    simp only [Bool.and_eq_true, beq_iff_eq] at hrf
    exact relabel6_comp rm rp.1 h (h_mem h hh) hrf.1 (h_fix_rm h hh)
  have h_fix_m_next : ∀ ρ ∈ pairs.flatMap (fun rp => S_prev.map (applyPermList rp.1)), ∀ t, t < m → ρ.getD t 0 = t := by
    intro ρ hρ t ht
    simp only [List.mem_flatMap, List.mem_map] at hρ
    rcases hρ with ⟨rp, hrp, h, hh, rfl⟩
    obtain ⟨hh_len, _, _⟩ := (injFrom_mem_iff 6 hnd05 h).mp (h_mem h hh)
    have hrf := List.all_eq_true.mp hreps_fix rp hrp
    simp only [Bool.and_eq_true] at hrf
    have hrt := beq_iff_eq.mp (List.all_eq_true.mp hrf.2 t (List.mem_range.mpr ht))
    have hht := h_fix_m h hh t (by omega)
    have hk1 : t < (applyPermList rp.1 h).length := by simp [applyPermList, hh_len]; omega
    rw [list_getD_eq_getElem _ t hk1]; simp only [applyPermList, List.getElem_map]
    rw [← list_getD_eq_getElem h t (by omega) 0, hht, hrt]
  have h_nd_next : (pairs.flatMap fun rp => S_prev.map (applyPermList rp.1)).Nodup := by
    have hinj_cos : ∀ rp ∈ pairs, ∀ h1 ∈ S_prev, ∀ h2 ∈ S_prev,
        applyPermList rp.1 h1 = applyPermList rp.1 h2 → h1 = h2 := by
      intro rp hrp h1 hh1 h2 hh2 heq
      have hrp_ok := List.all_eq_true.mp hpairs rp hrp
      simp only [Bool.and_eq_true] at hrp_ok
      obtain ⟨hr_len, hr_nd, _⟩ := (injFrom_mem_iff 6 hnd05 rp.1).mp (isPerm6Bool_sound hrp_ok.1)
      obtain ⟨h1_len, _, h1_sub⟩ := (injFrom_mem_iff 6 hnd05 h1).mp (h_mem h1 hh1)
      obtain ⟨h2_len, _, h2_sub⟩ := (injFrom_mem_iff 6 hnd05 h2).mp (h_mem h2 hh2)
      apply List.ext_getElem (by omega)
      intro k hk1 hk2
      have hget := congrArg (fun l => l.getD k 0) heq
      have hk1' : k < (applyPermList rp.1 h1).length := by simp [applyPermList, h1_len]; omega
      have hk2' : k < (applyPermList rp.1 h2).length := by simp [applyPermList, h2_len]; omega
      rw [list_getD_eq_getElem _ k hk1', list_getD_eq_getElem _ k hk2'] at hget
      simp only [applyPermList, List.getElem_map] at hget
      have h1lt : h1[k]'hk1 < 6 := by have := h1_sub _ (List.getElem_mem hk1); simp at this; omega
      have h2lt : h2[k]'hk2 < 6 := by have := h2_sub _ (List.getElem_mem hk2); simp at this; omega
      rw [list_getD_eq_getElem rp.1 _ (by omega), list_getD_eq_getElem rp.1 _ (by omega)] at hget
      exact nodup_getElem_inj hr_nd (by omega) (by omega) hget
    have hget_m : ∀ rp ∈ pairs, ∀ h ∈ S_prev, (applyPermList rp.1 h).getD m 0 = rp.1.getD m 0 := by
      intro rp _ h hh
      obtain ⟨hh_len, _, _⟩ := (injFrom_mem_iff 6 hnd05 h).mp (h_mem h hh)
      have hk1 : m < (applyPermList rp.1 h).length := by simp [applyPermList, hh_len, hm]
      rw [list_getD_eq_getElem _ m hk1]; simp only [applyPermList, List.getElem_map]
      rw [← list_getD_eq_getElem h m (by omega) 0, h_fix_m h hh m (by omega)]
    clear h_mem_next h_fix_rm_next h_fix_m_next hreps_fix hpairs
    induction pairs with
    | nil => simp
    | cons rp rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hreps_nd
      obtain ⟨hrp_not, hrest_nd⟩ := hreps_nd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hrest_nd (fun q hq => hinj_cos q (List.mem_cons_of_mem rp hq))
        (fun q hq => hget_m q (List.mem_cons_of_mem rp hq)), ?_⟩
      ·
        have hinj1 := hinj_cos rp (List.mem_cons_self ..)
        clear ih hrest_nd hrp_not hget_m hinj_cos h_fix_m h_fix_rm h_mem
        induction S_prev with
        | nil => simp
        | cons h1 t1 ih1 =>
          obtain ⟨hh1, ht1⟩ := List.nodup_cons.mp h_nd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih1 ht1 (fun a ha b hb => hinj1 a (List.mem_cons_of_mem h1 ha) b (List.mem_cons_of_mem h1 hb))⟩
          intro hmem
          simp only [List.mem_map] at hmem
          rcases hmem with ⟨h2, hh2, heq⟩
          have := hinj1 h2 (List.mem_cons_of_mem h1 hh2) h1 (List.mem_cons_self ..) heq
          exact hh1 (this ▸ hh2)
      ·
        intro x hx y hy hxy
        subst hxy
        simp only [List.mem_map] at hx
        simp only [List.mem_flatMap, List.mem_map] at hy
        rcases hx with ⟨h1, hh1, rfl⟩
        rcases hy with ⟨rp2, hrp2, h2, hh2, heq⟩
        have hm1 := hget_m rp (List.mem_cons_self ..) h1 hh1
        have hm2 := hget_m rp2 (List.mem_cons_of_mem rp hrp2) h2 hh2
        rw [heq, hm1] at hm2
        exact hrp_not (List.mem_map.mpr ⟨rp2, hrp2, hm2.symm⟩)
  exact ⟨h_nd_next, h_mem_next, h_fix_rm_next, h_fix_m_next⟩

end C89bRamseyK5
end
