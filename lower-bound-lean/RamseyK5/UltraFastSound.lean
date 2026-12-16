module

public import RamseyK5.UltraFast

@[expose] public section

namespace C89bRamseyK5

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl

private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl

private theorem mask64_eq : MASK64 = (1 <<< 64) - 1 := by decide +kernel

private theorem mask72_eq : MASK72 = (1 <<< 72) - 1 := by decide +kernel

private theorem mask80_eq : MASK80 = (1 <<< 80) - 1 := by decide +kernel

private theorem nat_ble_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := iff_of_eq Nat.ble_eq

private theorem nat_blt_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := iff_of_eq Nat.blt_eq

private theorem nat_beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := iff_of_eq Nat.beq_eq

private theorem eq_pick4 (s0 s1 s2 s3 : Nat) (f : Nat → Nat)
    (h0 : f 0 = s0) (h1 : f 1 = s1) (h2 : f 2 = s2) (h3 : ∀ n, f (n + 3) = s3) (k : Nat) :
    f k = pick4 s0 s1 s2 s3 k := by
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | n + 3 => exact h3 n

private theorem testBit_add_two_pow_of_false (a x j : Nat) (hx : Nat.testBit x a = false) :
    Nat.testBit ((1 <<< a) + x) j = (Nat.testBit (1 <<< a) j || Nat.testBit x j) := by
  have hp : 0 < 2 ^ a := Nat.two_pow_pos a
  have hmod_lt : x % 2 ^ a < 2 ^ a := Nat.mod_lt x hp
  have hx_eq : x = x % 2 ^ a + ((x / 2 ^ a) <<< a) := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]; exact (Nat.mod_add_div x (2 ^ a)).symm
  have hpx_eq : (1 <<< a) + x = x % 2 ^ a + ((x / 2 ^ a + 1) <<< a) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / 2 ^ a)]
    have hdiv := Nat.mod_add_div x (2 ^ a)
    omega
  have heven : (x / 2 ^ a) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hx
    have hne : (x / 2 ^ a) % 2 ≠ 1 := fun h => by rw [h] at hx; cases hx
    omega
  by_cases hja : j < a
  · rw [hpx_eq, testBit_add_shiftLeft_low hmod_lt hja]
    have hx_j : Nat.testBit x j = Nat.testBit (x % 2 ^ a) j := by
      conv => lhs; rw [hx_eq]
      exact testBit_add_shiftLeft_low hmod_lt hja
    have h1_j : Nat.testBit (1 <<< a) j = false := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    rw [hx_j, h1_j, Bool.false_or]
  · have hge : a ≤ j := by omega
    obtain ⟨d, rfl⟩ : ∃ d, j = a + d := ⟨j - a, by omega⟩
    rw [hpx_eq, testBit_add_shiftLeft_high hmod_lt]
    have hx_j : Nat.testBit x (a + d) = Nat.testBit (x / 2 ^ a) d := by
      conv => lhs; rw [hx_eq]
      exact testBit_add_shiftLeft_high hmod_lt
    rw [hx_j, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    cases d with
    | zero =>
      simp only [Nat.add_zero, decide_true, Bool.true_or]
      rw [Nat.testBit_zero]
      exact decide_eq_true (by omega)
    | succ d' =>
      have hne : a ≠ a + (d' + 1) := by omega
      simp only [hne, decide_false, Bool.false_or]
      rw [Nat.testBit_succ, Nat.testBit_succ]
      congr 1
      omega

private theorem adj_subMask4_eq (x adj s0 s1 s2 s3 : Nat)
    (h01 : Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul s0 8)) s1) 1 = if hasEdge x s0 s1 then 1 else 0)
    (h02 : Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul s0 8)) s2) 1 = if hasEdge x s0 s2 then 1 else 0)
    (h12 : Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul s1 8)) s2) 1 = if hasEdge x s1 s2 then 1 else 0)
    (h03 : Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul s0 8)) s3) 1 = if hasEdge x s0 s3 then 1 else 0)
    (h13 : Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul s1 8)) s3) 1 = if hasEdge x s1 s3 then 1 else 0)
    (h23 : Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul s2 8)) s3) 1 = if hasEdge x s2 s3 then 1 else 0) :
    let rs0 := Nat.shiftRight adj (Nat.mul s0 8)
    let rs1 := Nat.shiftRight adj (Nat.mul s1 8)
    let rs2 := Nat.shiftRight adj (Nat.mul s2 8)
    Nat.add (Nat.land (Nat.shiftRight rs0 s1) 1)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs0 s2) 1) 1)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs1 s2) 1) 2)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs0 s3) 1) 3)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs1 s3) 1) 4)
               (Nat.shiftLeft (Nat.land (Nat.shiftRight rs2 s3) 1) 5))))) =
    subMask4 x s0 s1 s2 s3 := by
  dsimp only
  rw [h01, h02, h12, h03, h13, h23]
  unfold subMask4
  cases hasEdge x s0 s1 <;> cases hasEdge x s0 s2 <;> cases hasEdge x s1 s2 <;>
  cases hasEdge x s0 s3 <;> cases hasEdge x s1 s3 <;> cases hasEdge x s2 s3 <;> rfl

private theorem adj_nb4_eq (x adj t0 t1 t2 t3 r : Nat)
    (h0 : Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul r 8)) t0) 1 = if hasEdge x t0 r then 1 else 0)
    (h1 : Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul r 8)) t1) 1 = if hasEdge x t1 r then 1 else 0)
    (h2 : Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul r 8)) t2) 1 = if hasEdge x t2 r then 1 else 0)
    (h3 : Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul r 8)) t3) 1 = if hasEdge x t3 r then 1 else 0) :
    let rr := Nat.shiftRight adj (Nat.mul r 8)
    Nat.add (Nat.land (Nat.shiftRight rr t0) 1)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr t1) 1) 1)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr t2) 1) 2)
               (Nat.shiftLeft (Nat.land (Nat.shiftRight rr t3) 1) 3))) =
    nb4 x t0 t1 t2 t3 r := by
  dsimp only
  rw [h0, h1, h2, h3]
  unfold nb4
  cases hasEdge x t0 r <;> cases hasEdge x t1 r <;> cases hasEdge x t2 r <;> cases hasEdge x t3 r <;> rfl

private theorem tuple8_props (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (hv : tuple8Valid (a0, a1, a2, a3, a4, a5, a6, a7) = true) :
    (∀ y ∈ [a0, a1, a2, a3, a4, a5, a6, a7], y < 8) ∧
    ([a0, a1, a2, a3, a4, a5, a6, a7] : List Nat).Nodup := by
  unfold tuple8Valid at hv
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  exact hv

private theorem evalT4OneP_eq (QShiftS t4CanonP lut42P : Nat) (q4SymRow : Nat → Nat → Nat)
    (x adj s0 s1 s2 s3 r0 r1 r2 r3 : Nat)
    (hadj : ∀ u v, u < 8 → v < 8 → u ≠ v →
      Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul u 8)) v) 1 = if hasEdge x u v then 1 else 0)
    (hval : tuple8Valid (s0, s1, s2, s3, r0, r1, r2, r3) = true) :
    let m4 := subMask4 x s0 s1 s2 s3
    let p := evalT4OneP t4CanonP lut42P q4SymRow s0 s1 s2 s3 m4 r1 r2 r3
      (Nat.shiftRight adj (Nat.mul r0 8)) (Nat.shiftRight adj (Nat.mul r1 8))
      (Nat.shiftRight adj (Nat.mul r2 8)) (Nat.shiftRight adj (Nat.mul r3 8))
    (p.1 : Int) - ((p.2 * (3 * QShiftS) : Nat) : Int) =
      evalT4Quad 72 QShiftS t4CanonP lut42P q4SymRow x s0 s1 s2 s3 r0 r1 r2 r3 := by
  obtain ⟨hlt, hnd⟩ := tuple8_props s0 s1 s2 s3 r0 r1 r2 r3 hval
  have hlt_i : ∀ k, k < 8 → ([s0, s1, s2, s3, r0, r1, r2, r3] : List Nat).getD k 0 < 8 := fun k hk => by
    rw [list_getD_eq_getElem _ k (by simp; omega)]
    exact hlt _ (List.getElem_mem (by simp; omega))
  have hne_ij : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ([s0, s1, s2, s3, r0, r1, r2, r3] : List Nat).getD i 0 ≠
      ([s0, s1, s2, s3, r0, r1, r2, r3] : List Nat).getD j 0 := fun i j hi hj hij => by
    rw [list_getD_eq_getElem _ i (by simp; omega), list_getD_eq_getElem _ j (by simp; omega)]
    intro heq; exact hij (nodup_getElem_inj hnd (by simp; omega) (by simp; omega) heq)
  have hs_lt : ∀ idx, pick4 s0 s1 s2 s3 idx < 8 := fun idx => by
    match idx with
    | 0 => exact hlt_i 0 (by omega) | 1 => exact hlt_i 1 (by omega)
    | 2 => exact hlt_i 2 (by omega) | _ + 3 => exact hlt_i 3 (by omega)
  have hsr_ne : ∀ idx j, 4 ≤ j → j < 8 →
      ([s0, s1, s2, s3, r0, r1, r2, r3] : List Nat).getD j 0 ≠
      pick4 s0 s1 s2 s3 idx := fun idx j hj1 hj2 => by
    match idx with
    | 0 => exact hne_ij j 0 hj2 (by omega) (by omega)
    | 1 => exact hne_ij j 1 hj2 (by omega) (by omega)
    | 2 => exact hne_ij j 2 hj2 (by omega) (by omega)
    | _ + 3 => exact hne_ij j 3 hj2 (by omega) (by omega)
  dsimp only
  unfold evalT4OneP evalT4Quad
  dsimp only
  have hcode : Nat.land (Nat.shiftRight t4CanonP (Nat.mul (subMask4 x s0 s1 s2 s3) 11)) 2047 =
      (t4CanonP >>> (subMask4 x s0 s1 s2 s3 * 11)) &&& 2047 := rfl
  rw [hcode]
  generalize ((t4CanonP >>> (subMask4 x s0 s1 s2 s3 * 11)) &&& 2047) = code
  have htau : Nat.land code 7 = code &&& 7 := rfl
  rw [htau]
  by_cases hlt7 : code &&& 7 < 7
  · have hblt : Nat.blt (code &&& 7) 7 = true := (nat_blt_iff _ _).mpr hlt7
    simp only [hblt, hlt7, ↓reduceIte]
    have hnb : ∀ (j : Nat) (hj1 : 4 ≤ j) (hj2 : j < 8) (r : Nat),
        r = ([s0, s1, s2, s3, r0, r1, r2, r3] : List Nat).getD j 0 →
        Nat.add (Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul r 8)) (pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 3) 3))) 1)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul r 8)) (pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 5) 3))) 1) 1)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul r 8)) (pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 7) 3))) 1) 2)
                   (Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul r 8)) (pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 9) 3))) 1) 3))) =
        nb4 x (pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 3) 3))
              (pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 5) 3))
              (pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 7) 3))
              (pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 9) 3)) r := by
      intro j hj1 hj2 r hr; subst hr
      apply adj_nb4_eq x adj _ _ _ _ _
      · rw [hadj _ _ (hlt_i j hj2) (hs_lt _) (hsr_ne _ j hj1 hj2), hasEdge_comm]
      · rw [hadj _ _ (hlt_i j hj2) (hs_lt _) (hsr_ne _ j hj1 hj2), hasEdge_comm]
      · rw [hadj _ _ (hlt_i j hj2) (hs_lt _) (hsr_ne _ j hj1 hj2), hasEdge_comm]
      · rw [hadj _ _ (hlt_i j hj2) (hs_lt _) (hsr_ne _ j hj1 hj2), hasEdge_comm]
    have hn0 := hnb 4 (by omega) (by omega) r0 rfl
    have hn1 := hnb 5 (by omega) (by omega) r1 rfl
    have hn2 := hnb 6 (by omega) (by omega) r2 rfl
    have hn3 := hnb 7 (by omega) (by omega) r3 rfl
    have hm4_eq : ∀ k, (match k with | 0 => s0 | 1 => s1 | 2 => s2 | _ => s3) = pick4 s0 s1 s2 s3 k :=
      eq_pick4 s0 s1 s2 s3 _ rfl rfl rfl (fun _ => rfl)
    rw [hn0, hn1, hn2, hn3]
    rw [hadj r0 r1 (hlt_i 4 (by omega)) (hlt_i 5 (by omega)) (hne_ij 4 5 (by omega) (by omega) (by omega)),
        hadj r2 r3 (hlt_i 6 (by omega)) (hlt_i 7 (by omega)) (hne_ij 6 7 (by omega) (by omega) (by omega)),
        hadj r0 r2 (hlt_i 4 (by omega)) (hlt_i 6 (by omega)) (hne_ij 4 6 (by omega) (by omega) (by omega)),
        hadj r1 r3 (hlt_i 5 (by omega)) (hlt_i 7 (by omega)) (hne_ij 5 7 (by omega) (by omega) (by omega)),
        hadj r0 r3 (hlt_i 4 (by omega)) (hlt_i 7 (by omega)) (hne_ij 4 7 (by omega) (by omega) (by omega)),
        hadj r1 r2 (hlt_i 5 (by omega)) (hlt_i 6 (by omega)) (hne_ij 5 6 (by omega) (by omega) (by omega))]
    have hatt : ∀ (na nb_ : Nat) (b : Bool),
        Nat.add na (Nat.add (Nat.shiftLeft nb_ 4) (Nat.shiftLeft (if b then 1 else 0) 8)) =
        na + 16 * nb_ + if b then 256 else 0 := by
      intro na nb_ b
      change na + ((nb_ <<< 4) + ((if b then 1 else 0) <<< 8)) = _
      cases b <;> simp only [Nat.shiftLeft_eq, Nat.reducePow, ↓reduceIte, Bool.false_eq_true] <;> omega
    have hshift_eq : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
    have hland_eq : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
    simp only [hatt]
    rw [← mask72_eq]
    simp only [hshift_eq, hland_eq, nat_add_eq, nat_mul_eq, Nat.one_mul]
    have h3 : (3 : Int) * (QShiftS : Int) = ((3 * QShiftS : Nat) : Int) := (Int.natCast_mul 3 QShiftS).symm
    change ((_ + (_ + _) : Nat) : Int) - ((3 * QShiftS : Nat) : Int) = ((_ + _ + _ : Nat) : Int) - ((3 : Int) * (QShiftS : Int))
    rw [h3]
    apply congrArg (fun n : Nat => (n : Int) - ((3 * QShiftS : Nat) : Int))
    rw [← Nat.add_assoc]
    have hnb_congr' : ∀ (f : Nat → Nat), f 0 = s0 → f 1 = s1 → f 2 = s2 → (∀ n, f (n + 3) = s3) →
        ∀ r, nb4 x (pick4 s0 s1 s2 s3 (code >>> 3 &&& 3)) (pick4 s0 s1 s2 s3 (code >>> 5 &&& 3))
                   (pick4 s0 s1 s2 s3 (code >>> 7 &&& 3)) (pick4 s0 s1 s2 s3 (code >>> 9 &&& 3)) r =
             nb4 x (f (code >>> 3 &&& 3)) (f (code >>> 5 &&& 3)) (f (code >>> 7 &&& 3)) (f (code >>> 9 &&& 3)) r := by
      intro f h0 h1 h2 h3 r
      rw [eq_pick4 s0 s1 s2 s3 f h0 h1 h2 h3, eq_pick4 s0 s1 s2 s3 f h0 h1 h2 h3,
          eq_pick4 s0 s1 s2 s3 f h0 h1 h2 h3, eq_pick4 s0 s1 s2 s3 f h0 h1 h2 h3]
    repeat (first | rfl | exact hnb_congr' _ rfl rfl rfl (fun _ => rfl) _ | congr 1)
  · have hblt : Nat.blt (code &&& 7) 7 = false := Bool.eq_false_iff.mpr (fun h => hlt7 ((nat_blt_iff _ _).mp h))
    simp only [hblt, Bool.false_eq_true, ↓reduceIte, hlt7]
    simp

theorem t04LoopP_eq (QShift QShiftS lut4P t4CanonP lut42P : Nat)
    (lut4 : Nat → Nat) (q0Row : Nat → Nat) (q4SymRow : Nat → Nat → Nat)
    (x adj : Nat)
    (hadj : ∀ u v, u < 8 → v < 8 → u ≠ v →
      Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul u 8)) v) 1 = if hasEdge x u v then 1 else 0)
    (hlut4P : ∀ m, m < 64 → Nat.land (Nat.shiftRight lut4P (Nat.mul m 4)) 15 = lut4 m)
    (hlut4_lt : ∀ m, m < 64 → lut4 m < 11)
    (hq0_sym : ∀ i, i < 11 → ∀ j, j < 11 → fastRowCell 64 QShift (q0Row i) j = fastRowCell 64 QShift (q0Row j) i) :
    ∀ (t4h : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) (acc0 acc4 cnt4 : Nat),
      t4h.all tuple8Valid = true →
      let res := t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow adj acc0 acc4 cnt4 t4h
      (2 * ((res.1 : Int) - (acc0 : Int) - ((t4h.length * QShift : Nat) : Int)) =
        sumListInt (t4HalfExpand t4h) (fun sr =>
          let i := lut4 (maskOf4 x sr.1)
          let j := lut4 (maskOf4 x sr.2)
          if i < 11 && j < 11 then fastRowCell 64 QShift (q0Row i) j else 0)) ∧
      (((res.2.1 : Int) - (acc4 : Int)) - (((res.2.2 - cnt4) * (3 * QShiftS) : Nat) : Int) =
        sumListInt (t4HalfExpand t4h) (fun sr =>
          evalT4Quad 72 QShiftS t4CanonP lut42P q4SymRow x
            (sr.1.getD 0 0) (sr.1.getD 1 0) (sr.1.getD 2 0) (sr.1.getD 3 0)
            (sr.2.getD 0 0) (sr.2.getD 1 0) (sr.2.getD 2 0) (sr.2.getD 3 0))) ∧
      cnt4 ≤ res.2.2
  | [], acc0, acc4, cnt4, _ => by simp [t04LoopP, t4HalfExpand, sumListInt]
  | (s0, s1, s2, s3, r0, r1, r2, r3) :: rest, acc0, acc4, cnt4, hvalid => by
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    obtain ⟨hv_hd, hv_tl⟩ := hvalid
    obtain ⟨hlt, hnd⟩ := tuple8_props s0 s1 s2 s3 r0 r1 r2 r3 hv_hd
    have hlt_i : ∀ k, k < 8 → ([s0, s1, s2, s3, r0, r1, r2, r3] : List Nat).getD k 0 < 8 := fun k hk => by
      rw [list_getD_eq_getElem _ k (by simp; omega)]
      exact hlt _ (List.getElem_mem (by simp; omega))
    have hne_ij : ∀ i j, i < 8 → j < 8 → i ≠ j →
        ([s0, s1, s2, s3, r0, r1, r2, r3] : List Nat).getD i 0 ≠
        ([s0, s1, s2, s3, r0, r1, r2, r3] : List Nat).getD j 0 := fun i j hi hj hij => by
      rw [list_getD_eq_getElem _ i (by simp; omega), list_getD_eq_getElem _ j (by simp; omega)]
      intro heq; exact hij (nodup_getElem_inj hnd (by simp; omega) (by simp; omega) heq)
    have hval_swap : tuple8Valid (r0, r1, r2, r3, s0, s1, s2, s3) = true := by
      unfold tuple8Valid
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun y hy => hlt y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp), ?_⟩
      have hperm : [r0, r1, r2, r3, s0, s1, s2, s3] = [r0, r1, r2, r3] ++ [s0, s1, s2, s3] := rfl
      have hperm2 : [s0, s1, s2, s3, r0, r1, r2, r3] = [s0, s1, s2, s3] ++ [r0, r1, r2, r3] := rfl
      rw [hperm2, List.nodup_append] at hnd
      rw [hperm, List.nodup_append]
      exact ⟨hnd.2.1, hnd.1, fun a ha b hb heq => hnd.2.2 b hb a ha heq.symm⟩
    have hmS :
        let rs0 := Nat.shiftRight adj (Nat.mul s0 8)
        let rs1 := Nat.shiftRight adj (Nat.mul s1 8)
        let rs2 := Nat.shiftRight adj (Nat.mul s2 8)
        Nat.add (Nat.land (Nat.shiftRight rs0 s1) 1)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs0 s2) 1) 1)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs1 s2) 1) 2)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs0 s3) 1) 3)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs1 s3) 1) 4)
                   (Nat.shiftLeft (Nat.land (Nat.shiftRight rs2 s3) 1) 5))))) =
        subMask4 x s0 s1 s2 s3 :=
      adj_subMask4_eq x adj s0 s1 s2 s3
        (hadj s0 s1 (hlt_i 0 (by omega)) (hlt_i 1 (by omega)) (hne_ij 0 1 (by omega) (by omega) (by omega)))
        (hadj s0 s2 (hlt_i 0 (by omega)) (hlt_i 2 (by omega)) (hne_ij 0 2 (by omega) (by omega) (by omega)))
        (hadj s1 s2 (hlt_i 1 (by omega)) (hlt_i 2 (by omega)) (hne_ij 1 2 (by omega) (by omega) (by omega)))
        (hadj s0 s3 (hlt_i 0 (by omega)) (hlt_i 3 (by omega)) (hne_ij 0 3 (by omega) (by omega) (by omega)))
        (hadj s1 s3 (hlt_i 1 (by omega)) (hlt_i 3 (by omega)) (hne_ij 1 3 (by omega) (by omega) (by omega)))
        (hadj s2 s3 (hlt_i 2 (by omega)) (hlt_i 3 (by omega)) (hne_ij 2 3 (by omega) (by omega) (by omega)))
    have hmR :
        let rr0 := Nat.shiftRight adj (Nat.mul r0 8)
        let rr1 := Nat.shiftRight adj (Nat.mul r1 8)
        let rr2 := Nat.shiftRight adj (Nat.mul r2 8)
        Nat.add (Nat.land (Nat.shiftRight rr0 r1) 1)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr0 r2) 1) 1)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr1 r2) 1) 2)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr0 r3) 1) 3)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr1 r3) 1) 4)
                   (Nat.shiftLeft (Nat.land (Nat.shiftRight rr2 r3) 1) 5))))) =
        subMask4 x r0 r1 r2 r3 :=
      adj_subMask4_eq x adj r0 r1 r2 r3
        (hadj r0 r1 (hlt_i 4 (by omega)) (hlt_i 5 (by omega)) (hne_ij 4 5 (by omega) (by omega) (by omega)))
        (hadj r0 r2 (hlt_i 4 (by omega)) (hlt_i 6 (by omega)) (hne_ij 4 6 (by omega) (by omega) (by omega)))
        (hadj r1 r2 (hlt_i 5 (by omega)) (hlt_i 6 (by omega)) (hne_ij 5 6 (by omega) (by omega) (by omega)))
        (hadj r0 r3 (hlt_i 4 (by omega)) (hlt_i 7 (by omega)) (hne_ij 4 7 (by omega) (by omega) (by omega)))
        (hadj r1 r3 (hlt_i 5 (by omega)) (hlt_i 7 (by omega)) (hne_ij 5 7 (by omega) (by omega) (by omega)))
        (hadj r2 r3 (hlt_i 6 (by omega)) (hlt_i 7 (by omega)) (hne_ij 6 7 (by omega) (by omega) (by omega)))
    unfold t04LoopP
    dsimp only
    rw [hmS, hmR]
    have hmS_lt : subMask4 x s0 s1 s2 s3 < 64 := by
      unfold subMask4
      have : (if hasEdge x s0 s1 then 1 else 0) ≤ 1 := by split <;> omega
      have : (if hasEdge x s0 s2 then 2 else 0) ≤ 2 := by split <;> omega
      have : (if hasEdge x s1 s2 then 4 else 0) ≤ 4 := by split <;> omega
      have : (if hasEdge x s0 s3 then 8 else 0) ≤ 8 := by split <;> omega
      have : (if hasEdge x s1 s3 then 16 else 0) ≤ 16 := by split <;> omega
      have : (if hasEdge x s2 s3 then 32 else 0) ≤ 32 := by split <;> omega
      omega
    have hmR_lt : subMask4 x r0 r1 r2 r3 < 64 := by
      unfold subMask4
      have : (if hasEdge x r0 r1 then 1 else 0) ≤ 1 := by split <;> omega
      have : (if hasEdge x r0 r2 then 2 else 0) ≤ 2 := by split <;> omega
      have : (if hasEdge x r1 r2 then 4 else 0) ≤ 4 := by split <;> omega
      have : (if hasEdge x r0 r3 then 8 else 0) ≤ 8 := by split <;> omega
      have : (if hasEdge x r1 r3 then 16 else 0) ≤ 16 := by split <;> omega
      have : (if hasEdge x r2 r3 then 32 else 0) ≤ 32 := by split <;> omega
      omega
    rw [hlut4P _ hmS_lt, hlut4P _ hmR_lt]
    let p1 := evalT4OneP t4CanonP lut42P q4SymRow s0 s1 s2 s3 (subMask4 x s0 s1 s2 s3) r1 r2 r3
      (Nat.shiftRight adj (Nat.mul r0 8)) (Nat.shiftRight adj (Nat.mul r1 8))
      (Nat.shiftRight adj (Nat.mul r2 8)) (Nat.shiftRight adj (Nat.mul r3 8))
    let p2 := evalT4OneP t4CanonP lut42P q4SymRow r0 r1 r2 r3 (subMask4 x r0 r1 r2 r3) s1 s2 s3
      (Nat.shiftRight adj (Nat.mul s0 8)) (Nat.shiftRight adj (Nat.mul s1 8))
      (Nat.shiftRight adj (Nat.mul s2 8)) (Nat.shiftRight adj (Nat.mul s3 8))
    have hp1 := evalT4OneP_eq QShiftS t4CanonP lut42P q4SymRow x adj s0 s1 s2 s3 r0 r1 r2 r3 hadj hv_hd
    have hp2 := evalT4OneP_eq QShiftS t4CanonP lut42P q4SymRow x adj r0 r1 r2 r3 s0 s1 s2 s3 hadj hval_swap
    let c0 := Nat.land (Nat.shiftRight (q0Row (lut4 (subMask4 x s0 s1 s2 s3))) (Nat.mul (lut4 (subMask4 x r0 r1 r2 r3)) 64)) MASK64
    obtain ⟨ih0, ih4, ihcnt⟩ :=
      t04LoopP_eq QShift QShiftS lut4P t4CanonP lut42P lut4 q0Row q4SymRow x adj hadj hlut4P hlut4_lt hq0_sym
        rest (Nat.add acc0 c0) (Nat.add acc4 (Nat.add p1.1 p2.1)) (Nat.add cnt4 (Nat.add p1.2 p2.2)) hv_tl
    refine ⟨?_, ?_, Nat.le_trans (Nat.le_add_right cnt4 _) ihcnt⟩
    · have hi : lut4 (subMask4 x s0 s1 s2 s3) < 11 := hlut4_lt _ hmS_lt
      have hj : lut4 (subMask4 x r0 r1 r2 r3) < 11 := hlut4_lt _ hmR_lt
      have hcell : (c0 : Int) - (QShift : Int) = fastRowCell 64 QShift (q0Row (lut4 (subMask4 x s0 s1 s2 s3))) (lut4 (subMask4 x r0 r1 r2 r3)) := by
        unfold fastRowCell; dsimp only [c0]; rw [mask64_eq]; rfl
      have hsym := hq0_sym _ hj _ hi
      unfold t4HalfExpand
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, sumListInt, List.length_cons]
      have hms1 : maskOf4 x [s0, s1, s2, s3] = subMask4 x s0 s1 s2 s3 := rfl
      have hmr1 : maskOf4 x [r0, r1, r2, r3] = subMask4 x r0 r1 r2 r3 := rfl
      simp only [hms1, hmr1, hi, hj, decide_true, Bool.and_self, ↓reduceIte]
      rw [hsym, ← hcell]
      change 2 * (((t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow adj (Nat.add acc0 c0) (Nat.add acc4 (Nat.add p1.1 p2.1)) (Nat.add cnt4 (Nat.add p1.2 p2.2)) rest).1 : Int) - (acc0 : Int) - (((rest.length + 1) * QShift : Nat) : Int)) = _
      have hlen : ((rest.length + 1) * QShift : Nat) = QShift + rest.length * QShift := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hlen]
      dsimp only [t4HalfExpand] at ih0
      have hacc : ((Nat.add acc0 c0 : Nat) : Int) = (acc0 : Int) + (c0 : Int) := Int.natCast_add acc0 c0
      rw [hacc] at ih0
      omega
    · unfold t4HalfExpand
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, sumListInt, List.getD_cons_zero, List.getD_cons_succ]
      dsimp only [t4HalfExpand] at ih4
      have h1 : (Nat.add acc4 (Nat.add p1.1 p2.1) : Int) = (acc4 : Int) + (p1.1 : Int) + (p2.1 : Int) := by
        change ((acc4 + (p1.1 + p2.1) : Nat) : Int) = _; simp only [Int.natCast_add]; omega
      dsimp only [c0, p1, p2] at hp1 hp2 ih4 ihcnt h1 ⊢
      rw [← hp1, ← hp2]
      have h2 : (((t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow adj (Nat.add acc0 c0) (Nat.add acc4 (Nat.add p1.1 p2.1)) (Nat.add cnt4 (Nat.add p1.2 p2.2)) rest).2.2 - cnt4) * (3 * QShiftS) : Nat) =
          (((t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow adj (Nat.add acc0 c0) (Nat.add acc4 (Nat.add p1.1 p2.1)) (Nat.add cnt4 (Nat.add p1.2 p2.2)) rest).2.2 - Nat.add cnt4 (Nat.add p1.2 p2.2)) * (3 * QShiftS)) +
          (p1.2 * (3 * QShiftS)) + (p2.2 * (3 * QShiftS)) := by
        have hsub : (t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow adj (Nat.add acc0 c0) (Nat.add acc4 (Nat.add p1.1 p2.1)) (Nat.add cnt4 (Nat.add p1.2 p2.2)) rest).2.2 - cnt4 =
            ((t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow adj (Nat.add acc0 c0) (Nat.add acc4 (Nat.add p1.1 p2.1)) (Nat.add cnt4 (Nat.add p1.2 p2.2)) rest).2.2 - Nat.add cnt4 (Nat.add p1.2 p2.2)) + p1.2 + p2.2 := by
          have hc1 : cnt4 + (p1.2 + p2.2) ≤ (t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow adj (Nat.add acc0 c0) (Nat.add acc4 (Nat.add p1.1 p2.1)) (Nat.add cnt4 (Nat.add p1.2 p2.2)) rest).2.2 := ihcnt
          change _ = (_ - (cnt4 + (p1.2 + p2.2))) + p1.2 + p2.2
          omega
        rw [hsub, Nat.add_mul, Nat.add_mul]
      dsimp only [c0, p1, p2] at h2
      rw [h1] at ih4
      rw [h2]
      simp only [Int.natCast_add]
      omega

theorem t2LoopP_eq (QShiftS lut23P : Nat) (q2SymRow : Nat → Nat) (x adj : Nat)
    (hadj : ∀ u v, u < 8 → v < 8 → u ≠ v →
      Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul u 8)) v) 1 = if hasEdge x u v then 1 else 0) :
    ∀ (t26f : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) (accSum accCnt : Nat),
      t26f.all tuple8Valid = true →
      let res := t2LoopP lut23P q2SymRow adj accSum accCnt t26f
      ((res.1 : Int) - (accSum : Int)) - (((res.2 - accCnt) * (10 * QShiftS) : Nat) : Int) =
        sumListInt (t26FlatToList t26f) (fun e =>
          evalT2Pair 72 QShiftS lut23P q2SymRow x e.1 e.2.1
            (e.2.2.getD 0 0) (e.2.2.getD 1 0) (e.2.2.getD 2 0)
            (e.2.2.getD 3 0) (e.2.2.getD 4 0) (e.2.2.getD 5 0)) ∧
      accCnt ≤ res.2
  | [], accSum, accCnt, _ => by simp [t2LoopP, t26FlatToList, sumListInt]
  | (u, v, r0, r1, r2, r3, r4, r5) :: rest, accSum, accCnt, hvalid => by
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    obtain ⟨hv_hd, hv_tl⟩ := hvalid
    obtain ⟨hlt, hnd⟩ := tuple8_props u v r0 r1 r2 r3 r4 r5 hv_hd
    have hlt_i : ∀ k, k < 8 → ([u, v, r0, r1, r2, r3, r4, r5] : List Nat).getD k 0 < 8 := fun k hk => by
      rw [list_getD_eq_getElem _ k (by simp; omega)]
      exact hlt _ (List.getElem_mem (by simp; omega))
    have hne_ij : ∀ i j, i < 8 → j < 8 → i ≠ j →
        ([u, v, r0, r1, r2, r3, r4, r5] : List Nat).getD i 0 ≠
        ([u, v, r0, r1, r2, r3, r4, r5] : List Nat).getD j 0 := fun i j hi hj hij => by
      rw [list_getD_eq_getElem _ i (by simp; omega), list_getD_eq_getElem _ j (by simp; omega)]
      intro heq; exact hij (nodup_getElem_inj hnd (by simp; omega) (by simp; omega) heq)
    have he_uv := hadj u v (hlt_i 0 (by omega)) (hlt_i 1 (by omega)) (hne_ij 0 1 (by omega) (by omega) (by omega))
    unfold t2LoopP t26FlatToList
    simp only [List.map_cons, sumListInt, List.getD_cons_zero, List.getD_cons_succ]
    rw [he_uv]
    cases huv : hasEdge x u v with
    | true =>
      simp only [↓reduceIte]
      unfold evalT2Pair; simp only [huv, ↓reduceIte, Int.zero_add]
      exact t2LoopP_eq QShiftS lut23P q2SymRow x adj hadj rest accSum accCnt hv_tl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnb : ∀ (j : Nat) (hj1 : 2 ≤ j) (hj2 : j < 8) (r : Nat),
          r = ([u, v, r0, r1, r2, r3, r4, r5] : List Nat).getD j 0 →
          Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul u 8)) r) 1) 1)
                  (Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul v 8)) r) 1) 2) =
          (if hasEdge x u r then 2 else 0) + (if hasEdge x v r then 4 else 0) := by
        intro j hj1 hj2 r hr; subst hr
        rw [hadj u _ (hlt_i 0 (by omega)) (hlt_i j hj2) (hne_ij 0 j (by omega) hj2 (by omega)),
            hadj v _ (hlt_i 1 (by omega)) (hlt_i j hj2) (hne_ij 1 j (by omega) hj2 (by omega))]
        cases hasEdge x u _ <;> cases hasEdge x v _ <;> rfl
      have hnb0 := hnb 2 (by omega) (by omega) r0 rfl
      have hnb1 := hnb 3 (by omega) (by omega) r1 rfl
      have hnb2 := hnb 4 (by omega) (by omega) r2 rfl
      have hnb3 := hnb 5 (by omega) (by omega) r3 rfl
      have hnb4 := hnb 6 (by omega) (by omega) r4 rfl
      have hnb5 := hnb 7 (by omega) (by omega) r5 rfl
      have hmk : ∀ na nb_ nc eab eac ebc : Nat,
          Nat.add na (Nat.add (Nat.shiftLeft nb_ 2) (Nat.add (Nat.shiftLeft (Nat.add eab nc) 5) (Nat.add (Nat.shiftLeft eac 8) (Nat.shiftLeft ebc 9)))) =
          na + nb_ * 4 + eab * 32 + nc * 32 + eac * 256 + ebc * 512 := by
        intro na nb_ nc eab eac ebc
        change na + ((nb_ <<< 2) + (((eab + nc) <<< 5) + ((eac <<< 8) + (ebc <<< 9)))) = _
        simp only [Nat.shiftLeft_eq]; omega
      have hsum10 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat,
          Nat.add a0 (Nat.add a1 (Nat.add a2 (Nat.add a3 (Nat.add a4 (Nat.add a5 (Nat.add a6 (Nat.add a7 (Nat.add a8 a9)))))))) =
          a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 := by
        intros; simp only [nat_add_eq]; omega
      have hrr : ∀ (i j : Nat) (hi : 2 ≤ i) (hij : i < j) (hj : j < 8) (ri rj : Nat),
          ri = ([u, v, r0, r1, r2, r3, r4, r5] : List Nat).getD i 0 →
          rj = ([u, v, r0, r1, r2, r3, r4, r5] : List Nat).getD j 0 →
          Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul ri 8)) rj) 1 = if hasEdge x ri rj then 1 else 0 := by
        intro i j hi hij hj ri rj hri hrj; subst hri; subst hrj
        exact hadj _ _ (hlt_i i (by omega)) (hlt_i j hj) (hne_ij i j (by omega) hj (by omega))
      rw [hnb0, hnb1, hnb2, hnb3, hnb4, hnb5,
          hrr 2 3 (by omega) (by omega) (by omega) r0 r1 rfl rfl,
          hrr 2 4 (by omega) (by omega) (by omega) r0 r2 rfl rfl,
          hrr 2 5 (by omega) (by omega) (by omega) r0 r3 rfl rfl,
          hrr 2 6 (by omega) (by omega) (by omega) r0 r4 rfl rfl,
          hrr 2 7 (by omega) (by omega) (by omega) r0 r5 rfl rfl,
          hrr 3 4 (by omega) (by omega) (by omega) r1 r2 rfl rfl,
          hrr 3 5 (by omega) (by omega) (by omega) r1 r3 rfl rfl,
          hrr 3 6 (by omega) (by omega) (by omega) r1 r4 rfl rfl,
          hrr 3 7 (by omega) (by omega) (by omega) r1 r5 rfl rfl,
          hrr 4 5 (by omega) (by omega) (by omega) r2 r3 rfl rfl,
          hrr 4 6 (by omega) (by omega) (by omega) r2 r4 rfl rfl,
          hrr 4 7 (by omega) (by omega) (by omega) r2 r5 rfl rfl,
          hrr 5 6 (by omega) (by omega) (by omega) r3 r4 rfl rfl,
          hrr 5 7 (by omega) (by omega) (by omega) r3 r5 rfl rfl,
          hrr 6 7 (by omega) (by omega) (by omega) r4 r5 rfl rfl]
      simp only [hmk, hsum10]
      generalize haccS : Nat.add accSum _ = accS'
      obtain ⟨ih, ihc⟩ := t2LoopP_eq QShiftS lut23P q2SymRow x adj hadj rest accS' (Nat.add accCnt 1) hv_tl
      refine ⟨?_, Nat.le_trans (Nat.le_add_right accCnt 1) ihc⟩
      dsimp only [t26FlatToList] at ih
      have hsub : ((t2LoopP lut23P q2SymRow adj accS' (Nat.add accCnt 1) rest).2 - accCnt) * (10 * QShiftS) =
          ((t2LoopP lut23P q2SymRow adj accS' (Nat.add accCnt 1) rest).2 - Nat.add accCnt 1) * (10 * QShiftS) + 10 * QShiftS := by
        have h1 : (t2LoopP lut23P q2SymRow adj accS' (Nat.add accCnt 1) rest).2 - accCnt =
            ((t2LoopP lut23P q2SymRow adj accS' (Nat.add accCnt 1) rest).2 - Nat.add accCnt 1) + 1 := by
          have hc1 : accCnt + 1 ≤ (t2LoopP lut23P q2SymRow adj accS' (Nat.add accCnt 1) rest).2 := ihc
          change _ = (_ - (accCnt + 1)) + 1
          omega
        rw [h1, Nat.add_mul, Nat.one_mul]
      rw [hsub]
      have hshift_eq : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
      have hland_eq : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
      have haccS_i := congrArg (fun n : Nat => (n : Int)) haccS
      simp only [hshift_eq, hland_eq, nat_add_eq, nat_mul_eq, Int.natCast_add] at haccS_i
      rw [← haccS_i] at ih
      have h10 : ((10 * QShiftS : Nat) : Int) = 10 * (QShiftS : Int) := Int.natCast_mul 10 QShiftS
      conv => rhs; arg 1; unfold evalT2Pair; simp only [huv, Bool.false_eq_true, ↓reduceIte, ← mask72_eq]
      simp only [Int.natCast_add, h10] at ih ⊢
      omega

theorem t6LoopP_eq (QShift6 nAct nRoot6 perm6P rootMask6P : Nat)
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat) (q6SymRow : Nat → Nat → Nat)
    (hperm6 : ∀ pidx, pidx < 720 → perm6Fn pidx ∈ allPerms6)
    (hperm6P : ∀ pidx, pidx < 720 →
      let pc := Nat.land (Nat.shiftRight perm6P (Nat.mul pidx 18)) 262143
      perm6Fn pidx = [Nat.land pc 7, Nat.land (Nat.shiftRight pc 3) 7, Nat.land (Nat.shiftRight pc 6) 7,
        Nat.land (Nat.shiftRight pc 9) 7, Nat.land (Nat.shiftRight pc 12) 7, Nat.land (Nat.shiftRight pc 15) 7])
    (hrm6P : ∀ τ, τ < nRoot6 → Nat.land (Nat.shiftRight rootMask6P (Nat.mul τ 15)) 32767 = rootMask6Fn τ)
    (x adj : Nat)
    (hadj : ∀ u v, u < 8 → v < 8 → u ≠ v →
      Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul u 8)) v) 1 = if hasEdge x u v then 1 else 0) :
    ∀ (t26f : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) (ws : List Nat) (accSum accCnt : Nat) (accInt : Int) (res : Nat × Nat),
      t26f.all tuple8Valid = true →
      t6LoopP nAct nRoot6 perm6P rootMask6P q6SymRow adj accSum accCnt t26f ws = some res →
      accCnt ≤ res.2 ∧
      fastHalfT6AuxUltra 80 QShift6 nAct nRoot6 rootMask6Fn perm6Fn q6SymRow x (t26FlatToList t26f) ws accInt =
        some (accInt + 2 * (((res.1 : Int) - (accSum : Int)) - (((res.2 - accCnt) * QShift6 : Nat) : Int)))
  | [], [], accSum, accCnt, accInt, res, _, h => by
    simp only [t6LoopP, Option.some.injEq] at h; subst h
    simp [t26FlatToList, fastHalfT6AuxUltra]
  | [], _ :: _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, h => by cases h
  | (u, v, s0, s1, s2, s3, s4, s5) :: rest, w :: ws, accSum, accCnt, accInt, res, hvalid, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    obtain ⟨hv_hd, hv_tl⟩ := hvalid
    obtain ⟨hlt, hnd⟩ := tuple8_props u v s0 s1 s2 s3 s4 s5 hv_hd
    have hlt_i : ∀ k, k < 8 → ([u, v, s0, s1, s2, s3, s4, s5] : List Nat).getD k 0 < 8 := fun k hk => by
      rw [list_getD_eq_getElem _ k (by simp; omega)]
      exact hlt _ (List.getElem_mem (by simp; omega))
    have hne_ij : ∀ i j, i < 8 → j < 8 → i ≠ j →
        ([u, v, s0, s1, s2, s3, s4, s5] : List Nat).getD i 0 ≠
        ([u, v, s0, s1, s2, s3, s4, s5] : List Nat).getD j 0 := fun i j hi hj hij => by
      rw [list_getD_eq_getElem _ i (by simp; omega), list_getD_eq_getElem _ j (by simp; omega)]
      intro heq; exact hij (nodup_getElem_inj hnd (by simp; omega) (by simp; omega) heq)
    unfold t6LoopP at h
    dsimp only at h
    split at h
    · rename_i hτb
      have hτ : w / 720 < nRoot6 := (nat_blt_iff _ _).mp hτb
      have hpidx : w % 720 < 720 := Nat.mod_lt w (by decide)
      let S : List Nat := [s0, s1, s2, s3, s4, s5]
      let π0 := perm6Fn (w % 720)
      have hπ0_mem : π0 ∈ allPerms6 := hperm6 (w % 720) hpidx
      have hnd05 : ([0, 1, 2, 3, 4, 5] : List Nat).Nodup := by decide
      obtain ⟨hπ0_len, hπ0_nd, hπ0_sub⟩ := (injFrom_mem_iff 6 hnd05 π0).mp hπ0_mem
      have hπ0_eq := hperm6P (w % 720) hpidx
      let pc := Nat.land (Nat.shiftRight perm6P (Nat.mul (w % 720) 18)) 262143
      let getS (k : Nat) : Nat := match k with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | _ => s5
      have hgetS : ∀ k, k < 6 → getS k = S.getD k 0 := fun k hk => by
        match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, hk => omega
      have hπ0_k : ∀ k, k < 6 → π0.getD k 0 < 6 := fun k hk => by
        rw [list_getD_eq_getElem π0 k (by omega)]
        have := hπ0_sub (π0[k]'(by omega)) (List.getElem_mem (by omega)); simp at this; omega
      have hS0_get : ∀ k, k < 6 → (applyPermList S π0).getD k 0 = getS (π0.getD k 0) := fun k hk => by
        have hk1 : k < (applyPermList S π0).length := by simp [applyPermList, hπ0_len, hk]
        rw [list_getD_eq_getElem _ k hk1]; simp only [applyPermList, List.getElem_map]
        rw [← list_getD_eq_getElem π0 k (by omega) 0, hgetS _ (hπ0_k k hk)]
      have hS_getD : ∀ j, ([u, v, s0, s1, s2, s3, s4, s5] : List Nat).getD (j + 2) 0 = S.getD j 0 := fun _ => rfl
      have hS0_lt : ∀ k, k < 6 → (applyPermList S π0).getD k 0 < 8 := fun k hk => by
        rw [hS0_get k hk, hgetS _ (hπ0_k k hk), ← hS_getD]
        exact hlt_i (π0.getD k 0 + 2) (by have := hπ0_k k hk; omega)
      have hS0_ne : ∀ i j, i < 6 → j < 6 → i ≠ j →
          (applyPermList S π0).getD i 0 ≠ (applyPermList S π0).getD j 0 := fun i j hi hj hij => by
        rw [hS0_get i hi, hS0_get j hj, hgetS _ (hπ0_k i hi), hgetS _ (hπ0_k j hj), ← hS_getD, ← hS_getD]
        have hpi_ne : π0.getD i 0 ≠ π0.getD j 0 := by
          rw [list_getD_eq_getElem π0 i (by omega), list_getD_eq_getElem π0 j (by omega)]
          intro heq; exact hij (nodup_getElem_inj hπ0_nd (by omega) (by omega) heq)
        exact hne_ij (π0.getD i 0 + 2) (π0.getD j 0 + 2) (by have := hπ0_k i hi; omega) (by have := hπ0_k j hj; omega) (by omega)
      have hS0_ne_u : ∀ k, k < 6 → u ≠ (applyPermList S π0).getD k 0 := fun k hk => by
        rw [hS0_get k hk, hgetS _ (hπ0_k k hk), ← hS_getD]
        exact hne_ij 0 (π0.getD k 0 + 2) (by omega) (by have := hπ0_k k hk; omega) (by omega)
      have hS0_ne_v : ∀ k, k < 6 → v ≠ (applyPermList S π0).getD k 0 := fun k hk => by
        rw [hS0_get k hk, hgetS _ (hπ0_k k hk), ← hS_getD]
        exact hne_ij 1 (π0.getD k 0 + 2) (by omega) (by have := hπ0_k k hk; omega) (by omega)
      have hdiv : Nat.div w 720 = w / 720 := rfl
      have ha0 : pick6 s0 s1 s2 s3 s4 s5 (Nat.land (Nat.land (Nat.shiftRight perm6P (Nat.mul (Nat.mod w 720) 18)) 262143) 7) = (applyPermList S π0).getD 0 0 := by
        rw [hS0_get 0 (by omega)]; change getS (Nat.land pc 7) = _; simp [π0, hπ0_eq, pc]
      have ha1 : pick6 s0 s1 s2 s3 s4 s5 (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight perm6P (Nat.mul (Nat.mod w 720) 18)) 262143) 3) 7) = (applyPermList S π0).getD 1 0 := by
        rw [hS0_get 1 (by omega)]; change getS (Nat.land (Nat.shiftRight pc 3) 7) = _; simp [π0, hπ0_eq, pc]
      have ha2 : pick6 s0 s1 s2 s3 s4 s5 (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight perm6P (Nat.mul (Nat.mod w 720) 18)) 262143) 6) 7) = (applyPermList S π0).getD 2 0 := by
        rw [hS0_get 2 (by omega)]; change getS (Nat.land (Nat.shiftRight pc 6) 7) = _; simp [π0, hπ0_eq, pc]
      have ha3 : pick6 s0 s1 s2 s3 s4 s5 (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight perm6P (Nat.mul (Nat.mod w 720) 18)) 262143) 9) 7) = (applyPermList S π0).getD 3 0 := by
        rw [hS0_get 3 (by omega)]; change getS (Nat.land (Nat.shiftRight pc 9) 7) = _; simp [π0, hπ0_eq, pc]
      have ha4 : pick6 s0 s1 s2 s3 s4 s5 (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight perm6P (Nat.mul (Nat.mod w 720) 18)) 262143) 12) 7) = (applyPermList S π0).getD 4 0 := by
        rw [hS0_get 4 (by omega)]; change getS (Nat.land (Nat.shiftRight pc 12) 7) = _; simp [π0, hπ0_eq, pc]
      have ha5 : pick6 s0 s1 s2 s3 s4 s5 (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight perm6P (Nat.mul (Nat.mod w 720) 18)) 262143) 15) 7) = (applyPermList S π0).getD 5 0 := by
        rw [hS0_get 5 (by omega)]; change getS (Nat.land (Nat.shiftRight pc 15) 7) = _; simp [π0, hπ0_eq, pc]
      have hae : ∀ i j, i < 6 → j < 6 → i ≠ j →
          Nat.land (Nat.shiftRight (Nat.shiftRight adj (Nat.mul ((applyPermList S π0).getD i 0) 8)) ((applyPermList S π0).getD j 0)) 1 =
          if hasEdge x ((applyPermList S π0).getD i 0) ((applyPermList S π0).getD j 0) then 1 else 0 :=
        fun i j hi hj hij => hadj _ _ (hS0_lt i hi) (hS0_lt j hj) (hS0_ne i j hi hj hij)
      have hm6_eq :
          let a0 := (applyPermList S π0).getD 0 0; let a1 := (applyPermList S π0).getD 1 0
          let a2 := (applyPermList S π0).getD 2 0; let a3 := (applyPermList S π0).getD 3 0
          let a4 := (applyPermList S π0).getD 4 0; let a5 := (applyPermList S π0).getD 5 0
          let ra0 := Nat.shiftRight adj (Nat.mul a0 8); let ra1 := Nat.shiftRight adj (Nat.mul a1 8)
          let ra2 := Nat.shiftRight adj (Nat.mul a2 8); let ra3 := Nat.shiftRight adj (Nat.mul a3 8); let ra4 := Nat.shiftRight adj (Nat.mul a4 8)
          Nat.add (Nat.land (Nat.shiftRight ra0 a1) 1)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra0 a2) 1) 1)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra1 a2) 1) 2)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra0 a3) 1) 3)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra1 a3) 1) 4)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra2 a3) 1) 5)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra0 a4) 1) 6)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra1 a4) 1) 7)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra2 a4) 1) 8)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra3 a4) 1) 9)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra0 a5) 1) 10)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra1 a5) 1) 11)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra2 a5) 1) 12)
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra3 a5) 1) 13)
                   (Nat.shiftLeft (Nat.land (Nat.shiftRight ra4 a5) 1) 14)))))))))))))) =
          relabel6 (maskOf6 x S) π0 := by
        rw [← maskOf6_applyPermList x S π0 hπ0_mem]
        unfold maskOf6 subMask6 subMask5 subMask4
        dsimp only
        rw [hae 0 1 (by omega) (by omega) (by omega), hae 0 2 (by omega) (by omega) (by omega),
            hae 1 2 (by omega) (by omega) (by omega), hae 0 3 (by omega) (by omega) (by omega),
            hae 1 3 (by omega) (by omega) (by omega), hae 2 3 (by omega) (by omega) (by omega),
            hae 0 4 (by omega) (by omega) (by omega), hae 1 4 (by omega) (by omega) (by omega),
            hae 2 4 (by omega) (by omega) (by omega), hae 3 4 (by omega) (by omega) (by omega),
            hae 0 5 (by omega) (by omega) (by omega), hae 1 5 (by omega) (by omega) (by omega),
            hae 2 5 (by omega) (by omega) (by omega), hae 3 5 (by omega) (by omega) (by omega),
            hae 4 5 (by omega) (by omega) (by omega)]
        have hshb : ∀ (b : Bool) (k : Nat), Nat.shiftLeft (if b then 1 else 0) k = if b then 2 ^ k else 0 := by
          intro b k; change (if b then 1 else 0) <<< k = _; cases b <;> simp [Nat.shiftLeft_eq]
        simp only [hshb, nat_add_eq, Nat.reducePow]; omega
      rw [ha0, ha1, ha2, ha3, ha4, ha5, hm6_eq, hdiv, hrm6P (w / 720) hτ] at h
      split at h
      · rename_i hrel_b
        have hrel : relabel6 (maskOf6 x [s0, s1, s2, s3, s4, s5]) (perm6Fn (w % 720)) = rootMask6Fn (w / 720) := (nat_beq_iff _ _).mp hrel_b
        unfold t26FlatToList fastHalfT6AuxUltra
        simp only [List.map_cons, hτ, hpidx, decide_true, Bool.and_self, ↓reduceIte, hrel, beq_self_eq_true]
        by_cases hact : w / 720 < nAct
        · have hact_b : Nat.blt (w / 720) nAct = true := (nat_blt_iff _ _).mpr hact
          simp only [hact_b, hact, ↓reduceIte] at h ⊢
          have hnb6 : ∀ z, z < 8 → (∀ k, k < 6 → z ≠ (applyPermList S π0).getD k 0) →
              let rz := Nat.shiftRight adj (Nat.mul z 8)
              Nat.add (Nat.land (Nat.shiftRight rz ((applyPermList S π0).getD 0 0)) 1)
                (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rz ((applyPermList S π0).getD 1 0)) 1) 1)
                (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rz ((applyPermList S π0).getD 2 0)) 1) 2)
                (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rz ((applyPermList S π0).getD 3 0)) 1) 3)
                (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rz ((applyPermList S π0).getD 4 0)) 1) 4)
                         (Nat.shiftLeft (Nat.land (Nat.shiftRight rz ((applyPermList S π0).getD 5 0)) 1) 5))))) =
              nbhdMask6 x ((applyPermList S π0).getD 0 0) ((applyPermList S π0).getD 1 0)
                ((applyPermList S π0).getD 2 0) ((applyPermList S π0).getD 3 0)
                ((applyPermList S π0).getD 4 0) ((applyPermList S π0).getD 5 0) z := by
            intro z hz hne_z
            dsimp only
            rw [hadj z _ hz (hS0_lt 0 (by omega)) (hne_z 0 (by omega)),
                hadj z _ hz (hS0_lt 1 (by omega)) (hne_z 1 (by omega)),
                hadj z _ hz (hS0_lt 2 (by omega)) (hne_z 2 (by omega)),
                hadj z _ hz (hS0_lt 3 (by omega)) (hne_z 3 (by omega)),
                hadj z _ hz (hS0_lt 4 (by omega)) (hne_z 4 (by omega)),
                hadj z _ hz (hS0_lt 5 (by omega)) (hne_z 5 (by omega)),
                hasEdge_comm x z _, hasEdge_comm x z _, hasEdge_comm x z _,
                hasEdge_comm x z _, hasEdge_comm x z _, hasEdge_comm x z _]
            unfold nbhdMask6
            have hshb : ∀ (b : Bool) (k : Nat), Nat.shiftLeft (if b then 1 else 0) k = if b then 2 ^ k else 0 := by
              intro b k; change (if b then 1 else 0) <<< k = _; cases b <;> simp [Nat.shiftLeft_eq]
            simp only [hshb, nat_add_eq, Nat.reducePow]; omega
          rw [hnb6 u (hlt_i 0 (by omega)) hS0_ne_u, hnb6 v (hlt_i 1 (by omega)) hS0_ne_v] at h
          let c := Nat.land (Nat.shiftRight (q6SymRow (w / 720) (nbhdMask6 x ((applyPermList S π0).getD 0 0) ((applyPermList S π0).getD 1 0) ((applyPermList S π0).getD 2 0) ((applyPermList S π0).getD 3 0) ((applyPermList S π0).getD 4 0) ((applyPermList S π0).getD 5 0) u)) (Nat.mul (nbhdMask6 x ((applyPermList S π0).getD 0 0) ((applyPermList S π0).getD 1 0) ((applyPermList S π0).getD 2 0) ((applyPermList S π0).getD 3 0) ((applyPermList S π0).getD 4 0) ((applyPermList S π0).getD 5 0) v) 80)) MASK80
          have hcell : (c : Int) - (QShift6 : Int) =
              fastRowCell 80 QShift6 (q6SymRow (w / 720) (nbhdMask6 x ((applyPermList S π0).getD 0 0) ((applyPermList S π0).getD 1 0) ((applyPermList S π0).getD 2 0) ((applyPermList S π0).getD 3 0) ((applyPermList S π0).getD 4 0) ((applyPermList S π0).getD 5 0) u))
                (nbhdMask6 x ((applyPermList S π0).getD 0 0) ((applyPermList S π0).getD 1 0) ((applyPermList S π0).getD 2 0) ((applyPermList S π0).getD 3 0) ((applyPermList S π0).getD 4 0) ((applyPermList S π0).getD 5 0) v) := by
            unfold fastRowCell; dsimp only [c]; rw [mask80_eq]; rfl
          obtain ⟨ihc, ih⟩ :=
            t6LoopP_eq QShift6 nAct nRoot6 perm6P rootMask6P rootMask6Fn perm6Fn q6SymRow hperm6 hperm6P hrm6P
              x adj hadj rest ws (Nat.add accSum c) (Nat.add accCnt 1) (accInt + 2 * ((c : Int) - (QShift6 : Int))) res hv_tl h
          refine ⟨Nat.le_trans (Nat.le_add_right accCnt 1) ihc, ?_⟩
          rw [← hcell]
          dsimp only [t26FlatToList] at ih
          rw [ih]; apply congrArg some
          have hsub : (res.2 - accCnt) * QShift6 = (res.2 - Nat.add accCnt 1) * QShift6 + QShift6 := by
            have h1 : res.2 - accCnt = (res.2 - Nat.add accCnt 1) + 1 := by
              have hc1 : accCnt + 1 ≤ res.2 := ihc
              change _ = (_ - (accCnt + 1)) + 1
              omega
            rw [h1, Nat.add_mul, Nat.one_mul]
          rw [hsub]; simp only [nat_add_eq, Int.natCast_add]; omega
        · have hact_b : Nat.blt (w / 720) nAct = false := Bool.eq_false_iff.mpr (fun h' => hact ((nat_blt_iff _ _).mp h'))
          simp only [hact_b, hact, ↓reduceIte, Int.add_zero] at h ⊢
          exact t6LoopP_eq QShift6 nAct nRoot6 perm6P rootMask6P rootMask6Fn perm6Fn q6SymRow hperm6 hperm6P hrm6P
            x adj hadj rest ws accSum accCnt accInt res hv_tl h
      · cases h
    · cases h

private theorem testBit_sumPow2 : ∀ (S : List Nat) (j : Nat), S.Nodup →
    Nat.testBit (sumListNat S (fun k => 1 <<< k)) j = S.contains j
  | [], j, _ => by simp [sumListNat]
  | a :: rest, j, hnd => by
    rw [List.nodup_cons] at hnd
    have hrest_a : Nat.testBit (sumListNat rest (fun k => 1 <<< k)) a = false := by
      rw [testBit_sumPow2 rest a hnd.2]
      exact Bool.eq_false_iff.mpr (fun hm => hnd.1 (List.contains_iff_mem.mp hm))
    simp only [sumListNat]
    rw [testBit_add_two_pow_of_false a _ j hrest_a, testBit_sumPow2 rest j hnd.2,
        Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    simp only [List.contains_cons]
    by_cases hja : a = j
    · subst hja; simp
    · have hne : j ≠ a := Ne.symm hja
      simp [hja, hne]

private theorem k5_step_eq (g a b c d e : Nat)
    (hnd : ([edgeBit a b, edgeBit a c, edgeBit a d, edgeBit a e,
             edgeBit b c, edgeBit b d, edgeBit b e,
             edgeBit c d, edgeBit c e, edgeBit d e] : List Nat).Nodup) :
    let m := k5MaskOfTuple (a, b, c, d, e)
    let x := Nat.land g m
    (if Nat.beq x 0 then 1 else if Nat.beq x m then 1 else 0) =
    if isMono5Mask g a b c d e then 1 else 0 := by
  let S : List Nat := [edgeBit a b, edgeBit a c, edgeBit a d, edgeBit a e,
    edgeBit b c, edgeBit b d, edgeBit b e, edgeBit c d, edgeBit c e, edgeBit d e]
  have hm : k5MaskOfTuple (a, b, c, d, e) = sumListNat S (fun k => 1 <<< k) := by
    unfold k5MaskOfTuple; simp only [S, sumListNat, Nat.add_zero, Nat.add_assoc]
  have hbit : ∀ j, Nat.testBit (k5MaskOfTuple (a, b, c, d, e)) j = S.contains j := fun j => by
    rw [hm]; exact testBit_sumPow2 S j hnd
  have hzero : Nat.land g (k5MaskOfTuple (a, b, c, d, e)) = 0 ↔ ∀ k ∈ S, Nat.testBit g k = false := by
    constructor
    · intro h0 k hk
      have h1 := congrArg (fun n => Nat.testBit n k) h0
      change Nat.testBit (g &&& k5MaskOfTuple (a, b, c, d, e)) k = Nat.testBit 0 k at h1
      rw [Nat.testBit_and, hbit k, List.contains_iff_mem.mpr hk, Bool.and_true, Nat.zero_testBit] at h1
      exact h1
    · intro hall
      apply Nat.eq_of_testBit_eq; intro j
      change Nat.testBit (g &&& k5MaskOfTuple (a, b, c, d, e)) j = Nat.testBit 0 j
      rw [Nat.testBit_and, hbit j, Nat.zero_testBit]
      cases hc : S.contains j
      · simp
      · rw [hall j (List.contains_iff_mem.mp hc)]; rfl
  have hfull : Nat.land g (k5MaskOfTuple (a, b, c, d, e)) = k5MaskOfTuple (a, b, c, d, e) ↔ ∀ k ∈ S, Nat.testBit g k = true := by
    constructor
    · intro hf k hk
      have h1 := congrArg (fun n => Nat.testBit n k) hf
      change Nat.testBit (g &&& k5MaskOfTuple (a, b, c, d, e)) k = Nat.testBit (k5MaskOfTuple (a, b, c, d, e)) k at h1
      rw [Nat.testBit_and, hbit k, List.contains_iff_mem.mpr hk, Bool.and_true] at h1
      exact h1
    · intro hall
      apply Nat.eq_of_testBit_eq; intro j
      change Nat.testBit (g &&& k5MaskOfTuple (a, b, c, d, e)) j = Nat.testBit (k5MaskOfTuple (a, b, c, d, e)) j
      rw [Nat.testBit_and, hbit j]
      cases hc : S.contains j
      · simp
      · rw [hall j (List.contains_iff_mem.mp hc)]; rfl
  have hmono : isMono5Mask g a b c d e = true ↔ (∀ k ∈ S, Nat.testBit g k = false) ∨ (∀ k ∈ S, Nat.testBit g k = true) := by
    unfold isMono5Mask hasEdge
    simp only [S, List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true, beq_iff_eq]
    cases hb0 : Nat.testBit g (edgeBit a b) with
    | false =>
      constructor
      · intro h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
        left; intro k hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro h
        rcases h with hf | ht
        · exact ⟨⟨⟨⟨⟨⟨⟨⟨hf _ (by simp), hf _ (by simp)⟩, hf _ (by simp)⟩, hf _ (by simp)⟩, hf _ (by simp)⟩, hf _ (by simp)⟩, hf _ (by simp)⟩, hf _ (by simp)⟩, hf _ (by simp)⟩
        · have := ht (edgeBit a b) (by simp); rw [hb0] at this; cases this
    | true =>
      constructor
      · intro h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
        right; intro k hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro h
        rcases h with hf | ht
        · have := hf (edgeBit a b) (by simp); rw [hb0] at this; cases this
        · exact ⟨⟨⟨⟨⟨⟨⟨⟨ht _ (by simp), ht _ (by simp)⟩, ht _ (by simp)⟩, ht _ (by simp)⟩, ht _ (by simp)⟩, ht _ (by simp)⟩, ht _ (by simp)⟩, ht _ (by simp)⟩, ht _ (by simp)⟩
  dsimp only
  by_cases hz : Nat.land g (k5MaskOfTuple (a, b, c, d, e)) = 0
  · have hb : Nat.beq (Nat.land g (k5MaskOfTuple (a, b, c, d, e))) 0 = true := (nat_beq_iff _ _).mpr hz
    have hm' : isMono5Mask g a b c d e = true := hmono.mpr (Or.inl (hzero.mp hz))
    simp only [hb, hm', ↓reduceIte]
  · have hbf : Nat.beq (Nat.land g (k5MaskOfTuple (a, b, c, d, e))) 0 = false :=
      Bool.eq_false_iff.mpr (fun h => hz ((nat_beq_iff _ _).mp h))
    by_cases hf : Nat.land g (k5MaskOfTuple (a, b, c, d, e)) = k5MaskOfTuple (a, b, c, d, e)
    · have hfb : Nat.beq (Nat.land g (k5MaskOfTuple (a, b, c, d, e))) (k5MaskOfTuple (a, b, c, d, e)) = true := (nat_beq_iff _ _).mpr hf
      have hm' : isMono5Mask g a b c d e = true := hmono.mpr (Or.inr (hfull.mp hf))
      simp only [hbf, hfb, hm', Bool.false_eq_true, ↓reduceIte]
    · have hfb : Nat.beq (Nat.land g (k5MaskOfTuple (a, b, c, d, e))) (k5MaskOfTuple (a, b, c, d, e)) = false :=
        Bool.eq_false_iff.mpr (fun h => hf ((nat_beq_iff _ _).mp h))
      have hm' : isMono5Mask g a b c d e = false := Bool.eq_false_iff.mpr (fun h => by
        rcases hmono.mp h with h0 | h1
        · exact hz (hzero.mpr h0)
        · exact hf (hfull.mpr h1))
      simp only [hbf, hfb, hm', Bool.false_eq_true, ↓reduceIte]

private theorem k5_tuples_nodup :
    tuples5of8.all (fun (a, b, c, d, e) =>
      decide ([edgeBit a b, edgeBit a c, edgeBit a d, edgeBit a e,
               edgeBit b c, edgeBit b d, edgeBit b e,
               edgeBit c d, edgeBit c e, edgeBit d e] : List Nat).Nodup) = true := by
  decide +kernel

theorem k5LoopP_eq (g : Nat) (k5ms : List Nat) (hk5 : k5ms = tuples5of8.map k5MaskOfTuple) :
    k5LoopP g 0 k5ms = monoCliques5Mask8 g := by
  have haux : ∀ (ts : List (Nat × Nat × Nat × Nat × Nat)) (acc : Nat),
      ts.all (fun (a, b, c, d, e) =>
        decide ([edgeBit a b, edgeBit a c, edgeBit a d, edgeBit a e,
                 edgeBit b c, edgeBit b d, edgeBit b e,
                 edgeBit c d, edgeBit c e, edgeBit d e] : List Nat).Nodup) = true →
      k5LoopP g acc (ts.map k5MaskOfTuple) = acc + sumListNat ts (fun t => if isMono5Mask g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 then 1 else 0) := by
    intro ts; induction ts with
    | nil => intro acc _; simp [k5LoopP, sumListNat]
    | cons hd tl ih =>
      rcases hd with ⟨a, b, c, d, e⟩
      intro acc hnd
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnd
      simp only [List.map_cons, k5LoopP, sumListNat]
      have hst := k5_step_eq g a b c d e hnd.1
      dsimp only at hst
      by_cases hz : Nat.beq (Nat.land g (k5MaskOfTuple (a, b, c, d, e))) 0 = true
      · simp only [hz, ↓reduceIte] at hst ⊢
        rw [ih _ hnd.2, ← hst]; simp only [nat_add_eq]; omega
      · have hzf : Nat.beq (Nat.land g (k5MaskOfTuple (a, b, c, d, e))) 0 = false := Bool.eq_false_iff.mpr hz
        simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hst ⊢
        by_cases hf : Nat.beq (Nat.land g (k5MaskOfTuple (a, b, c, d, e))) (k5MaskOfTuple (a, b, c, d, e)) = true
        · simp only [hf, ↓reduceIte] at hst ⊢
          rw [ih _ hnd.2, ← hst]; simp only [nat_add_eq]; omega
        · have hff : Nat.beq (Nat.land g (k5MaskOfTuple (a, b, c, d, e))) (k5MaskOfTuple (a, b, c, d, e)) = false := Bool.eq_false_iff.mpr hf
          simp only [hff, Bool.false_eq_true, ↓reduceIte] at hst ⊢
          rw [ih _ hnd.2, ← hst]; omega
  rw [hk5, haux tuples5of8 0 k5_tuples_nodup, Nat.zero_add]; rfl

theorem checkOneGraphFused_to_ultra6 (QShift QShiftS QShift6 nAct nRoot6 target scale : Nat)
    (lut4 : Nat → Nat) (lut4P t4CanonP lut23P lut42P perm6P rootMask6P : Nat)
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (q0Row q2SymRow : Nat → Nat) (q4SymRow q6SymRow : Nat → Nat → Nat)
    (t4 : List (List Nat × List Nat)) (t26 : List (Nat × Nat × List Nat))
    (t4h t26f : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (k5ms : List Nat)
    (ht4h_len : t4h.length = 35)
    (ht4h_val : t4h.all tuple8Valid = true)
    (ht4_perm : decide t4.Nodup && decide (t4HalfExpand t4h).Nodup &&
      t4.all ((t4HalfExpand t4h).contains ·) && (t4HalfExpand t4h).all (t4.contains ·) = true)
    (ht26f_val : t26f.all tuple8Valid = true)
    (ht26_eq : t26FlatToList t26f = t26)
    (hk5_eq : k5ms = tuples5of8.map k5MaskOfTuple)
    (hlut4P : ∀ m, m < 64 → Nat.land (Nat.shiftRight lut4P (Nat.mul m 4)) 15 = lut4 m)
    (hlut4_lt : ∀ m, m < 64 → lut4 m < 11)
    (hq0_sym : ∀ i, i < 11 → ∀ j, j < 11 → fastRowCell 64 QShift (q0Row i) j = fastRowCell 64 QShift (q0Row j) i)
    (hperm6 : ∀ pidx, pidx < 720 → perm6Fn pidx ∈ allPerms6)
    (hperm6P : ∀ pidx, pidx < 720 →
      let pc := Nat.land (Nat.shiftRight perm6P (Nat.mul pidx 18)) 262143
      perm6Fn pidx = [Nat.land pc 7, Nat.land (Nat.shiftRight pc 3) 7, Nat.land (Nat.shiftRight pc 6) 7,
        Nat.land (Nat.shiftRight pc 9) 7, Nat.land (Nat.shiftRight pc 12) 7, Nat.land (Nat.shiftRight pc 15) 7])
    (hrm6P : ∀ τ, τ < nRoot6 → Nat.land (Nat.shiftRight rootMask6P (Nat.mul τ 15)) 32767 = rootMask6Fn τ)
    (g : Nat) (wg wc : List Nat)
    (h : checkOneGraphFused QShift QShiftS QShift6 nAct nRoot6 target scale
      lut4P t4CanonP lut23P lut42P perm6P rootMask6P q0Row q2SymRow q4SymRow q6SymRow t4h t26f k5ms g wg wc = true) :
    checkOneGraphUltra6 64 QShift 72 QShiftS 80 QShift6 nAct nRoot6 target scale
      lut4 t4CanonP lut23P lut42P rootMask6Fn perm6Fn q0Row q2SymRow q4SymRow q6SymRow t4 t26 g wg wc = true := by
  unfold checkOneGraphFused at h
  dsimp only at h
  cases h6G : t6LoopP nAct nRoot6 perm6P rootMask6P q6SymRow (packAdj64 g) 0 0 t26f wg with
  | none => rw [h6G] at h; cases h
  | some p6G =>
    cases h6C : t6LoopP nAct nRoot6 perm6P rootMask6P q6SymRow (Nat.xor (packAdj64 g) COMP_ADJ64) 0 0 t26f wc with
    | none => rw [h6G, h6C] at h; cases h
    | some p6C =>
      rw [h6G, h6C] at h
      dsimp only at h
      have hle := (nat_ble_iff _ _).mp h
      rw [k5LoopP_eq g k5ms hk5_eq] at hle
      obtain ⟨_, ht6G⟩ := t6LoopP_eq QShift6 nAct nRoot6 perm6P rootMask6P rootMask6Fn perm6Fn q6SymRow
        hperm6 hperm6P hrm6P g (packAdj64 g) (packAdj64_bit g) t26f wg 0 0 0 p6G ht26f_val h6G
      obtain ⟨_, ht6C⟩ := t6LoopP_eq QShift6 nAct nRoot6 perm6P rootMask6P rootMask6Fn perm6Fn q6SymRow
        hperm6 hperm6P hrm6P (complement8 g) (Nat.xor (packAdj64 g) COMP_ADJ64) (packAdj64_comp_bit g) t26f wc 0 0 0 p6C ht26f_val h6C
      rw [ht26_eq] at ht6G ht6C
      obtain ⟨h0G, h4G, _⟩ := t04LoopP_eq QShift QShiftS lut4P t4CanonP lut42P lut4 q0Row q4SymRow
        g (packAdj64 g) (packAdj64_bit g) hlut4P hlut4_lt hq0_sym t4h 0 0 0 ht4h_val
      obtain ⟨h0C, h4C, _⟩ := t04LoopP_eq QShift QShiftS lut4P t4CanonP lut42P lut4 q0Row q4SymRow
        (complement8 g) (Nat.xor (packAdj64 g) COMP_ADJ64) (packAdj64_comp_bit g) hlut4P hlut4_lt hq0_sym t4h 0 0 0 ht4h_val
      obtain ⟨h2G, _⟩ := t2LoopP_eq QShiftS lut23P q2SymRow g (packAdj64 g) (packAdj64_bit g) t26f 0 0 ht26f_val
      obtain ⟨h2C, _⟩ := t2LoopP_eq QShiftS lut23P q2SymRow (complement8 g) (Nat.xor (packAdj64 g) COMP_ADJ64) (packAdj64_comp_bit g) t26f 0 0 ht26f_val
      rw [ht26_eq] at h2G h2C
      unfold checkOneGraphUltra6
      rw [ht6G, ht6C]
      dsimp only
      apply decide_eq_true
      unfold fastHalfT0 fastHalfT2Ultra fastHalfT4Ultra
      rw [sumListInt_eq_of_permBool t4 (t4HalfExpand t4h) ht4_perm,
          sumListInt_eq_of_permBool t4 (t4HalfExpand t4h) ht4_perm,
          sumListInt_eq_of_permBool t4 (t4HalfExpand t4h) ht4_perm,
          sumListInt_eq_of_permBool t4 (t4HalfExpand t4h) ht4_perm]
      rw [← h0G, ← h0C, ← h4G, ← h4C, ← h2G, ← h2C, ht4h_len]
      simp only [Nat.sub_zero, Int.natCast_zero, Int.sub_zero, Int.zero_add, nat_add_eq, nat_mul_eq] at hle ⊢
      have hS1 : (720 * ((t2LoopP lut23P q2SymRow (packAdj64 g) 0 0 t26f).2 +
            (t2LoopP lut23P q2SymRow (Nat.xor (packAdj64 g) COMP_ADJ64) 0 0 t26f).2) +
            24 * ((t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow (packAdj64 g) 0 0 0 t4h).2.2 +
            (t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow (Nat.xor (packAdj64 g) COMP_ADJ64) 0 0 0 t4h).2.2)) * QShiftS =
          72 * ((t2LoopP lut23P q2SymRow (packAdj64 g) 0 0 t26f).2 * (10 * QShiftS)) +
          72 * ((t2LoopP lut23P q2SymRow (Nat.xor (packAdj64 g) COMP_ADJ64) 0 0 t26f).2 * (10 * QShiftS)) +
          8 * ((t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow (packAdj64 g) 0 0 0 t4h).2.2 * (3 * QShiftS)) +
          8 * ((t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow (Nat.xor (packAdj64 g) COMP_ADJ64) 0 0 0 t4h).2.2 * (3 * QShiftS)) := by
        have h72 : ∀ n, 720 * n * QShiftS = 72 * (n * (10 * QShiftS)) := fun n => by
          rw [show (720 : Nat) = 72 * 10 from rfl, Nat.mul_assoc 72 10 n, Nat.mul_comm 10 n,
              Nat.mul_assoc 72 (n * 10) QShiftS, Nat.mul_assoc n 10 QShiftS]
        have h24 : ∀ n, 24 * n * QShiftS = 8 * (n * (3 * QShiftS)) := fun n => by
          rw [show (24 : Nat) = 8 * 3 from rfl, Nat.mul_assoc 8 3 n, Nat.mul_comm 3 n,
              Nat.mul_assoc 8 (n * 3) QShiftS, Nat.mul_assoc n 3 QShiftS]
        rw [Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.add_mul, h72, h72, h24, h24]; omega
      have hS6 : (2 * (p6G.2 + p6C.2)) * QShift6 = 2 * (p6G.2 * QShift6) + 2 * (p6C.2 * QShift6) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      have hS0 : 80640 * QShift = 1152 * (35 * QShift) + 1152 * (35 * QShift) := by
        rw [← Nat.mul_add, ← Nat.add_mul, ← Nat.mul_assoc]
      rw [hS1, hS6, hS0] at hle
      have hle_i : ((target + (1152 * ((t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow (packAdj64 g) 0 0 0 t4h).1 +
            (t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow (Nat.xor (packAdj64 g) COMP_ADJ64) 0 0 0 t4h).1) +
            (72 * ((t2LoopP lut23P q2SymRow (packAdj64 g) 0 0 t26f).1 +
            (t2LoopP lut23P q2SymRow (Nat.xor (packAdj64 g) COMP_ADJ64) 0 0 t26f).1) +
            (8 * ((t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow (packAdj64 g) 0 0 0 t4h).2.1 +
            (t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow (Nat.xor (packAdj64 g) COMP_ADJ64) 0 0 0 t4h).2.1) +
            2 * (p6G.1 + p6C.1)))) : Nat) : Int) ≤
          ((1152 * (35 * QShift) + 1152 * (35 * QShift) +
            (72 * ((t2LoopP lut23P q2SymRow (packAdj64 g) 0 0 t26f).2 * (10 * QShiftS)) +
             72 * ((t2LoopP lut23P q2SymRow (Nat.xor (packAdj64 g) COMP_ADJ64) 0 0 t26f).2 * (10 * QShiftS)) +
             8 * ((t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow (packAdj64 g) 0 0 0 t4h).2.2 * (3 * QShiftS)) +
             8 * ((t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow (Nat.xor (packAdj64 g) COMP_ADJ64) 0 0 0 t4h).2.2 * (3 * QShiftS)) +
             (2 * (p6G.2 * QShift6) + 2 * (p6C.2 * QShift6))) +
            scale * monoCliques5Mask8 g : Nat) : Int) := Int.ofNat_le.mpr hle
      simp only [Int.natCast_add, Int.natCast_mul] at hle_i
      simp only [Nat.sub_zero, Int.natCast_zero, Int.sub_zero] at h0G h0C h4G h4C h2G h2C
      omega

theorem checkGraphShardFused_to_ultra6 (QShift QShiftS QShift6 nAct nRoot6 target scale : Nat)
    (lut4 : Nat → Nat) (lut4P t4CanonP lut23P lut42P perm6P rootMask6P : Nat)
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (q0Row q2SymRow : Nat → Nat) (q4SymRow q6SymRow : Nat → Nat → Nat)
    (t4 : List (List Nat × List Nat)) (t26 : List (Nat × Nat × List Nat))
    (t4h t26f : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (k5ms : List Nat)
    (ht4h_len : t4h.length = 35)
    (ht4h_val : t4h.all tuple8Valid = true)
    (ht4_perm : decide t4.Nodup && decide (t4HalfExpand t4h).Nodup &&
      t4.all ((t4HalfExpand t4h).contains ·) && (t4HalfExpand t4h).all (t4.contains ·) = true)
    (ht26f_val : t26f.all tuple8Valid = true)
    (ht26_eq : t26FlatToList t26f = t26)
    (hk5_eq : k5ms = tuples5of8.map k5MaskOfTuple)
    (hlut4P : ∀ m, m < 64 → Nat.land (Nat.shiftRight lut4P (Nat.mul m 4)) 15 = lut4 m)
    (hlut4_lt : ∀ m, m < 64 → lut4 m < 11)
    (hq0_sym : ∀ i, i < 11 → ∀ j, j < 11 → fastRowCell 64 QShift (q0Row i) j = fastRowCell 64 QShift (q0Row j) i)
    (hperm6 : ∀ pidx, pidx < 720 → perm6Fn pidx ∈ allPerms6)
    (hperm6P : ∀ pidx, pidx < 720 →
      let pc := Nat.land (Nat.shiftRight perm6P (Nat.mul pidx 18)) 262143
      perm6Fn pidx = [Nat.land pc 7, Nat.land (Nat.shiftRight pc 3) 7, Nat.land (Nat.shiftRight pc 6) 7,
        Nat.land (Nat.shiftRight pc 9) 7, Nat.land (Nat.shiftRight pc 12) 7, Nat.land (Nat.shiftRight pc 15) 7])
    (hrm6P : ∀ τ, τ < nRoot6 → Nat.land (Nat.shiftRight rootMask6P (Nat.mul τ 15)) 32767 = rootMask6Fn τ) :
    ∀ shard,
      checkGraphShardFused QShift QShiftS QShift6 nAct nRoot6 target scale
        lut4P t4CanonP lut23P lut42P perm6P rootMask6P q0Row q2SymRow q4SymRow q6SymRow t4h t26f k5ms shard = true →
      checkGraphShardUltra6 64 QShift 72 QShiftS 80 QShift6 nAct nRoot6 target scale
        lut4 t4CanonP lut23P lut42P rootMask6Fn perm6Fn q0Row q2SymRow q4SymRow q6SymRow t4 t26 shard = true
  | [], _ => rfl
  | (g, wg, wc) :: rest, h => by
    unfold checkGraphShardFused at h
    unfold checkGraphShardUltra6
    split at h
    · rename_i hone
      have hone' := checkOneGraphFused_to_ultra6 QShift QShiftS QShift6 nAct nRoot6 target scale
        lut4 lut4P t4CanonP lut23P lut42P perm6P rootMask6P rootMask6Fn perm6Fn q0Row q2SymRow q4SymRow q6SymRow
        t4 t26 t4h t26f k5ms ht4h_len ht4h_val ht4_perm ht26f_val ht26_eq hk5_eq
        hlut4P hlut4_lt hq0_sym hperm6 hperm6P hrm6P g wg wc hone
      rw [hone']
      exact checkGraphShardFused_to_ultra6 QShift QShiftS QShift6 nAct nRoot6 target scale
        lut4 lut4P t4CanonP lut23P lut42P perm6P rootMask6P rootMask6Fn perm6Fn q0Row q2SymRow q4SymRow q6SymRow
        t4 t26 t4h t26f k5ms ht4h_len ht4h_val ht4_perm ht26f_val ht26_eq hk5_eq
        hlut4P hlut4_lt hq0_sym hperm6 hperm6P hrm6P rest h
    · cases h

end C89bRamseyK5
