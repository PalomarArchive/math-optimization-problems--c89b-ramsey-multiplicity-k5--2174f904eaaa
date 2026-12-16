module

public import RamseyK5.TableVerify


@[expose] public section

namespace C89bRamseyK5


def cellRaw (Qbits row j : Nat) : Nat :=
  (row >>> (j * Qbits)) &&& ((1 <<< Qbits) - 1)

theorem fastRowCell_eq_cellRaw (Qbits QShift row j : Nat) :
    fastRowCell Qbits QShift row j = (cellRaw Qbits row j : Int) - (QShift : Int) := rfl

private theorem cellRaw_shiftRight (Qbits row j : Nat) :
    cellRaw Qbits (row >>> Qbits) j = cellRaw Qbits row (j + 1) := by
  unfold cellRaw
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have h : Qbits + j * Qbits = (j + 1) * Qbits := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [h]

private theorem cellRaw_zero (Qbits row : Nat) :
    cellRaw Qbits row 0 = row &&& ((1 <<< Qbits) - 1) := by
  unfold cellRaw; simp

def checkSymMatCols (nf Qbits : Nat) (rowFn : Nat → Nat) (i rI : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, j =>
    if j < nf then
      if cellRaw Qbits rI j == cellRaw Qbits (rowFn j) i then
        checkSymMatCols nf Qbits rowFn i rI fuel (j + 1)
      else false
    else true

def checkSymMatRows (nf Qbits : Nat) (rowFn : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if i < nf then
      if checkSymMatCols nf Qbits rowFn i (rowFn i) nf (i + 1) then
        checkSymMatRows nf Qbits rowFn fuel (i + 1)
      else false
    else true

def checkSymMat (nf Qbits : Nat) (rowFn : Nat → Nat) : Bool :=
  checkSymMatRows nf Qbits rowFn nf 0

private theorem checkSymMatCols_sound (nf Qbits : Nat) (rowFn : Nat → Nat) (i rI : Nat) :
    ∀ fuel j, nf ≤ j + fuel →
      checkSymMatCols nf Qbits rowFn i rI fuel j = true →
      ∀ k, j ≤ k → k < nf → cellRaw Qbits rI k = cellRaw Qbits (rowFn k) i
  | 0, j, hlen, _, k, hjk, hkn => by omega
  | fuel + 1, j, hlen, h, k, hjk, hkn => by
    unfold checkSymMatCols at h
    have hj : j < nf := by omega
    simp only [hj, ↓reduceIte] at h
    split at h
    · rename_i heq
      by_cases hkj : k = j
      · subst hkj; exact beq_iff_eq.mp heq
      · exact checkSymMatCols_sound nf Qbits rowFn i rI fuel (j + 1) (by omega) h k (by omega) hkn
    · cases h

private theorem checkSymMatRows_sound (nf Qbits : Nat) (rowFn : Nat → Nat) :
    ∀ fuel i, nf ≤ i + fuel →
      checkSymMatRows nf Qbits rowFn fuel i = true →
      ∀ a b, i ≤ a → a < b → b < nf → cellRaw Qbits (rowFn a) b = cellRaw Qbits (rowFn b) a
  | 0, i, hlen, _, a, b, ha, hab, hb => by omega
  | fuel + 1, i, hlen, h, a, b, ha, hab, hb => by
    unfold checkSymMatRows at h
    have hi : i < nf := by omega
    simp only [hi, ↓reduceIte] at h
    split at h
    · rename_i hcol
      by_cases hai : a = i
      · subst hai
        exact checkSymMatCols_sound nf Qbits rowFn a (rowFn a) nf (a + 1) (by omega) hcol b (by omega) hb
      · exact checkSymMatRows_sound nf Qbits rowFn fuel (i + 1) (by omega) h a b (by omega) hab hb
    · cases h

theorem checkSymMat_sound (nf Qbits QShift : Nat) (rowFn : Nat → Nat)
    (h : checkSymMat nf Qbits rowFn = true) :
    ∀ i, i < nf → ∀ j, j < nf →
      fastRowCell Qbits QShift (rowFn i) j = fastRowCell Qbits QShift (rowFn j) i := by
  have hlt := checkSymMatRows_sound nf Qbits rowFn nf 0 (by omega) h
  intro i hi j hj
  simp only [fastRowCell_eq_cellRaw]
  by_cases h1 : i < j
  · rw [hlt i j (by omega) h1 hj]
  · by_cases h2 : j < i
    · rw [hlt j i (by omega) h2 hi]
    · have heq : i = j := by omega
      subst heq; rfl

def checkSymStep2Cols (nf QbitsA QShiftA QbitsB QShiftB maskA maskB : Nat) (p : Nat → Nat)
    (rAp : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | fuel + 1, j, rB, rA =>
    let bRaw := rB &&& maskB
    let aRaw := rA &&& maskA
    let apRaw := (rAp >>> (p j * QbitsA)) &&& maskA
    if bRaw + 2 * QShiftA == aRaw + apRaw + QShiftB then
      checkSymStep2Cols nf QbitsA QShiftA QbitsB QShiftB maskA maskB p rAp
        fuel (j + 1) (rB >>> QbitsB) (rA >>> QbitsA)
    else false

def checkSymStep2Rows (nf QbitsA QShiftA QbitsB QShiftB maskA maskB : Nat) (p : Nat → Nat)
    (rowA rowB : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if checkSymStep2Cols nf QbitsA QShiftA QbitsB QShiftB maskA maskB p
         (rowA (p i)) nf 0 (rowB i) (rowA i) then
      checkSymStep2Rows nf QbitsA QShiftA QbitsB QShiftB maskA maskB p rowA rowB fuel (i + 1)
    else false

def checkSymStep2 (nf QbitsA QShiftA QbitsB QShiftB : Nat) (p : Nat → Nat)
    (rowA rowB : Nat → Nat) : Bool :=
  checkSymStep2Rows nf QbitsA QShiftA QbitsB QShiftB
    ((1 <<< QbitsA) - 1) ((1 <<< QbitsB) - 1) p rowA rowB nf 0

private theorem checkSymStep2Cols_sound (nf QbitsA QShiftA QbitsB QShiftB : Nat) (p : Nat → Nat)
    (rAp : Nat) :
    ∀ fuel j rB rA,
      checkSymStep2Cols nf QbitsA QShiftA QbitsB QShiftB
        ((1 <<< QbitsA) - 1) ((1 <<< QbitsB) - 1) p rAp fuel j rB rA = true →
      ∀ off, off < fuel →
        fastRowCell QbitsB QShiftB rB off =
          fastRowCell QbitsA QShiftA rA off + fastRowCell QbitsA QShiftA rAp (p (j + off))
  | 0, _, _, _, _, _, hoff => by omega
  | fuel + 1, j, rB, rA, h, off, hoff => by
    unfold checkSymStep2Cols at h
    dsimp only at h
    split at h
    · rename_i heq
      cases off with
      | zero =>
        have hnat := beq_iff_eq.mp heq
        simp only [Nat.add_zero, fastRowCell_eq_cellRaw, cellRaw_zero]
        change ((rB &&& ((1 <<< QbitsB) - 1) : Nat) : Int) - (QShiftB : Int) =
          (((rA &&& ((1 <<< QbitsA) - 1) : Nat) : Int) - (QShiftA : Int)) +
          (((rAp >>> (p j * QbitsA) &&& ((1 <<< QbitsA) - 1) : Nat) : Int) - (QShiftA : Int))
        omega
      | succ off' =>
        have ih := checkSymStep2Cols_sound nf QbitsA QShiftA QbitsB QShiftB p rAp
          fuel (j + 1) (rB >>> QbitsB) (rA >>> QbitsA) h off' (by omega)
        simp only [fastRowCell_eq_cellRaw, cellRaw_shiftRight] at ih ⊢
        have hidx : j + 1 + off' = j + (off' + 1) := by omega
        rw [hidx] at ih
        exact ih
    · cases h

private theorem checkSymStep2Rows_sound (nf QbitsA QShiftA QbitsB QShiftB : Nat) (p : Nat → Nat)
    (rowA rowB : Nat → Nat) :
    ∀ fuel i,
      checkSymStep2Rows nf QbitsA QShiftA QbitsB QShiftB
        ((1 <<< QbitsA) - 1) ((1 <<< QbitsB) - 1) p rowA rowB fuel i = true →
      ∀ off, off < fuel → ∀ j, j < nf →
        fastRowCell QbitsB QShiftB (rowB (i + off)) j =
          fastRowCell QbitsA QShiftA (rowA (i + off)) j +
          fastRowCell QbitsA QShiftA (rowA (p (i + off))) (p j)
  | 0, _, _, _, hoff => by omega
  | fuel + 1, i, h, off, hoff => by
    unfold checkSymStep2Rows at h
    split at h
    · rename_i hrow
      cases off with
      | zero =>
        intro j hj
        have h1 := checkSymStep2Cols_sound nf QbitsA QShiftA QbitsB QShiftB p (rowA (p i))
          nf 0 (rowB i) (rowA i) hrow j hj
        simpa using h1
      | succ off' =>
        have ih := checkSymStep2Rows_sound nf QbitsA QShiftA QbitsB QShiftB p rowA rowB
          fuel (i + 1) h off' (by omega)
        have hidx : i + 1 + off' = i + (off' + 1) := by omega
        rw [hidx] at ih; exact ih
    · cases h

theorem checkSymStep2_sound (nf QbitsA QShiftA QbitsB QShiftB : Nat) (p : Nat → Nat)
    (rowA rowB : Nat → Nat)
    (h : checkSymStep2 nf QbitsA QShiftA QbitsB QShiftB p rowA rowB = true) :
    ∀ i, i < nf → ∀ j, j < nf →
      fastRowCell QbitsB QShiftB (rowB i) j =
        fastRowCell QbitsA QShiftA (rowA i) j +
        fastRowCell QbitsA QShiftA (rowA (p i)) (p j) := by
  intro i hi j hj
  have := checkSymStep2Rows_sound nf QbitsA QShiftA QbitsB QShiftB p rowA rowB nf 0 h i hi j hj
  simpa using this

def checkSymStep3Cols (nf QbitsA QShiftA QbitsB QShiftB maskA maskB : Nat) (p : Nat → Nat)
    (rAp rAp2 : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | fuel + 1, j, rB, rA =>
    let pj := p j
    let bRaw := rB &&& maskB
    let aRaw := rA &&& maskA
    let apRaw := (rAp >>> (pj * QbitsA)) &&& maskA
    let ap2Raw := (rAp2 >>> (p pj * QbitsA)) &&& maskA
    if bRaw + 3 * QShiftA == aRaw + apRaw + ap2Raw + QShiftB then
      checkSymStep3Cols nf QbitsA QShiftA QbitsB QShiftB maskA maskB p rAp rAp2
        fuel (j + 1) (rB >>> QbitsB) (rA >>> QbitsA)
    else false

def checkSymStep3Rows (nf QbitsA QShiftA QbitsB QShiftB maskA maskB : Nat) (p : Nat → Nat)
    (rowA rowB : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    let pi := p i
    if checkSymStep3Cols nf QbitsA QShiftA QbitsB QShiftB maskA maskB p
         (rowA pi) (rowA (p pi)) nf 0 (rowB i) (rowA i) then
      checkSymStep3Rows nf QbitsA QShiftA QbitsB QShiftB maskA maskB p rowA rowB fuel (i + 1)
    else false

def checkSymStep3 (nf QbitsA QShiftA QbitsB QShiftB : Nat) (p : Nat → Nat)
    (rowA rowB : Nat → Nat) : Bool :=
  checkSymStep3Rows nf QbitsA QShiftA QbitsB QShiftB
    ((1 <<< QbitsA) - 1) ((1 <<< QbitsB) - 1) p rowA rowB nf 0

private theorem checkSymStep3Cols_sound (nf QbitsA QShiftA QbitsB QShiftB : Nat) (p : Nat → Nat)
    (rAp rAp2 : Nat) :
    ∀ fuel j rB rA,
      checkSymStep3Cols nf QbitsA QShiftA QbitsB QShiftB
        ((1 <<< QbitsA) - 1) ((1 <<< QbitsB) - 1) p rAp rAp2 fuel j rB rA = true →
      ∀ off, off < fuel →
        fastRowCell QbitsB QShiftB rB off =
          fastRowCell QbitsA QShiftA rA off +
          fastRowCell QbitsA QShiftA rAp (p (j + off)) +
          fastRowCell QbitsA QShiftA rAp2 (p (p (j + off)))
  | 0, _, _, _, _, _, hoff => by omega
  | fuel + 1, j, rB, rA, h, off, hoff => by
    unfold checkSymStep3Cols at h
    dsimp only at h
    split at h
    · rename_i heq
      cases off with
      | zero =>
        have hnat := beq_iff_eq.mp heq
        simp only [Nat.add_zero, fastRowCell_eq_cellRaw, cellRaw_zero]
        change ((rB &&& ((1 <<< QbitsB) - 1) : Nat) : Int) - (QShiftB : Int) =
          (((rA &&& ((1 <<< QbitsA) - 1) : Nat) : Int) - (QShiftA : Int)) +
          (((rAp >>> (p j * QbitsA) &&& ((1 <<< QbitsA) - 1) : Nat) : Int) - (QShiftA : Int)) +
          (((rAp2 >>> (p (p j) * QbitsA) &&& ((1 <<< QbitsA) - 1) : Nat) : Int) - (QShiftA : Int))
        omega
      | succ off' =>
        have ih := checkSymStep3Cols_sound nf QbitsA QShiftA QbitsB QShiftB p rAp rAp2
          fuel (j + 1) (rB >>> QbitsB) (rA >>> QbitsA) h off' (by omega)
        simp only [fastRowCell_eq_cellRaw, cellRaw_shiftRight] at ih ⊢
        have hidx : j + 1 + off' = j + (off' + 1) := by omega
        rw [hidx] at ih
        exact ih
    · cases h

private theorem checkSymStep3Rows_sound (nf QbitsA QShiftA QbitsB QShiftB : Nat) (p : Nat → Nat)
    (rowA rowB : Nat → Nat) :
    ∀ fuel i,
      checkSymStep3Rows nf QbitsA QShiftA QbitsB QShiftB
        ((1 <<< QbitsA) - 1) ((1 <<< QbitsB) - 1) p rowA rowB fuel i = true →
      ∀ off, off < fuel → ∀ j, j < nf →
        fastRowCell QbitsB QShiftB (rowB (i + off)) j =
          fastRowCell QbitsA QShiftA (rowA (i + off)) j +
          fastRowCell QbitsA QShiftA (rowA (p (i + off))) (p j) +
          fastRowCell QbitsA QShiftA (rowA (p (p (i + off)))) (p (p j))
  | 0, _, _, _, hoff => by omega
  | fuel + 1, i, h, off, hoff => by
    unfold checkSymStep3Rows at h
    dsimp only at h
    split at h
    · rename_i hrow
      cases off with
      | zero =>
        intro j hj
        have h1 := checkSymStep3Cols_sound nf QbitsA QShiftA QbitsB QShiftB p
          (rowA (p i)) (rowA (p (p i))) nf 0 (rowB i) (rowA i) hrow j hj
        simpa using h1
      | succ off' =>
        have ih := checkSymStep3Rows_sound nf QbitsA QShiftA QbitsB QShiftB p rowA rowB
          fuel (i + 1) h off' (by omega)
        have hidx : i + 1 + off' = i + (off' + 1) := by omega
        rw [hidx] at ih; exact ih
    · cases h

theorem checkSymStep3_sound (nf QbitsA QShiftA QbitsB QShiftB : Nat) (p : Nat → Nat)
    (rowA rowB : Nat → Nat)
    (h : checkSymStep3 nf QbitsA QShiftA QbitsB QShiftB p rowA rowB = true) :
    ∀ i, i < nf → ∀ j, j < nf →
      fastRowCell QbitsB QShiftB (rowB i) j =
        fastRowCell QbitsA QShiftA (rowA i) j +
        fastRowCell QbitsA QShiftA (rowA (p i)) (p j) +
        fastRowCell QbitsA QShiftA (rowA (p (p i))) (p (p j)) := by
  intro i hi j hj
  have := checkSymStep3Rows_sound nf QbitsA QShiftA QbitsB QShiftB p rowA rowB nf 0 h i hi j hj
  simpa using this


theorem sumListInt_eq_of_nodup_same_mem {α : Type} [DecidableEq α]
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (h12 : ∀ x ∈ l1, x ∈ l2) (h21 : ∀ x ∈ l2, x ∈ l1) (f : α → Int) :
    sumListInt l1 f = sumListInt l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y _ => exact absurd (h21 y (List.mem_cons_self ..)) (by simp)
  | cons a t ih =>
    have ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp h1
    have ha_in : a ∈ l2 := h12 a (List.mem_cons_self ..)
    rw [sumListInt_eq_add_erase ha_in]
    simp only [sumListInt]
    congr 1
    apply ih (l2.erase a) ht_nd (List.Nodup.erase a h2)
    · intro x hx
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (h12 x (List.mem_cons_of_mem a hx))
    · intro x hx
      have hne : x ≠ a := fun heq => not_mem_erase_of_nodup h2 a (heq ▸ hx)
      have hx2 : x ∈ l2 := List.mem_of_mem_erase hx
      rcases List.mem_cons.mp (h21 x hx2) with rfl | hxt
      · exact absurd rfl hne
      · exact hxt

theorem sumListInt_eq_of_permBool {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (l1 l2 : List α)
    (h : decide l1.Nodup && decide l2.Nodup && l1.all (l2.contains ·) && l2.all (l1.contains ·) = true)
    (f : α → Int) :
    sumListInt l1 f = sumListInt l2 f := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at h
  exact sumListInt_eq_of_nodup_same_mem l1 l2 h.1.1.1 h.1.1.2 h.1.2 h.2 f


def swapRoot2Mask (m : Nat) : Nat :=
  (m % 2) + ((m / 4) % 2) * 2 + ((m / 2) % 2) * 4 +
  ((m / 16) % 2) * 8 + ((m / 8) % 2) * 16 + ((m / 32) % 2) * 32 +
  ((m / 128) % 2) * 64 + ((m / 64) % 2) * 128 + ((m / 256) % 2) * 256 + ((m / 512) % 2) * 512

private theorem subMask5_lt_1024 (g v0 v1 v2 v3 v4 : Nat) : subMask5 g v0 v1 v2 v3 v4 < 1024 := by
  unfold subMask5 subMask4
  have h0 : (if hasEdge g v0 v1 then 1 else 0) ≤ 1 := by split <;> omega
  have h1 : (if hasEdge g v0 v2 then 2 else 0) ≤ 2 := by split <;> omega
  have h2 : (if hasEdge g v1 v2 then 4 else 0) ≤ 4 := by split <;> omega
  have h3 : (if hasEdge g v0 v3 then 8 else 0) ≤ 8 := by split <;> omega
  have h4 : (if hasEdge g v1 v3 then 16 else 0) ≤ 16 := by split <;> omega
  have h5 : (if hasEdge g v2 v3 then 32 else 0) ≤ 32 := by split <;> omega
  have h6 : (if hasEdge g v0 v4 then 64 else 0) ≤ 64 := by split <;> omega
  have h7 : (if hasEdge g v1 v4 then 128 else 0) ≤ 128 := by split <;> omega
  have h8 : (if hasEdge g v2 v4 then 256 else 0) ≤ 256 := by split <;> omega
  have h9 : (if hasEdge g v3 v4 then 512 else 0) ≤ 512 := by split <;> omega
  omega

theorem maskOf23_swapRoot (g u v a0 a1 a2 : Nat) :
    maskOf23 g [v, u] [a0, a1, a2] = swapRoot2Mask (maskOf23 g [u, v] [a0, a1, a2]) := by
  have hmod2 : ∀ b y : Nat, b < 2 → (b + 2 * y) % 2 = b := fun b y hb => by omega
  have hdiv2 : ∀ b y : Nat, b < 2 → (b + 2 * y) / 2 = y := fun b y hb => by omega
  have hdivStep : ∀ x k : Nat, x / (2 * k) = (x / 2) / k := fun x k => by
    rw [Nat.div_div_eq_div_mul]
  have hsw : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat,
      b0 < 2 → b1 < 2 → b2 < 2 → b3 < 2 → b4 < 2 →
      b5 < 2 → b6 < 2 → b7 < 2 → b8 < 2 → b9 < 2 →
      swapRoot2Mask (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 +
                     32 * b5 + 64 * b6 + 128 * b7 + 256 * b8 + 512 * b9) =
        b0 + 2 * b2 + 4 * b1 + 8 * b4 + 16 * b3 +
        32 * b5 + 64 * b7 + 128 * b6 + 256 * b8 + 512 * b9 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    let m9 := b9
    let m8 := b8 + 2 * m9
    let m7 := b7 + 2 * m8
    let m6 := b6 + 2 * m7
    let m5 := b5 + 2 * m6
    let m4 := b4 + 2 * m5
    let m3 := b3 + 2 * m4
    let m2 := b2 + 2 * m3
    let m1 := b1 + 2 * m2
    let m0 := b0 + 2 * m1
    have hm_eq : b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 +
                 32 * b5 + 64 * b6 + 128 * b7 + 256 * b8 + 512 * b9 = m0 := by
      dsimp only [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9]; omega
    rw [hm_eq]
    have hd1 : m0 / 2 = m1 := hdiv2 b0 m1 h0
    have hd2 : m0 / 4 = m2 := by rw [show (4 : Nat) = 2 * 2 by rfl, hdivStep, hd1]; exact hdiv2 b1 m2 h1
    have hd3 : m0 / 8 = m3 := by rw [show (8 : Nat) = 2 * 4 by rfl, hdivStep, hd1]; rw [show (4 : Nat) = 2 * 2 by rfl, hdivStep, hdiv2 b1 m2 h1]; exact hdiv2 b2 m3 h2
    have hd4 : m0 / 16 = m4 := by rw [show (16 : Nat) = 8 * 2 by rfl, ← Nat.div_div_eq_div_mul, hd3]; exact hdiv2 b3 m4 h3
    have hd5 : m0 / 32 = m5 := by rw [show (32 : Nat) = 16 * 2 by rfl, ← Nat.div_div_eq_div_mul, hd4]; exact hdiv2 b4 m5 h4
    have hd6 : m0 / 64 = m6 := by rw [show (64 : Nat) = 32 * 2 by rfl, ← Nat.div_div_eq_div_mul, hd5]; exact hdiv2 b5 m6 h5
    have hd7 : m0 / 128 = m7 := by rw [show (128 : Nat) = 64 * 2 by rfl, ← Nat.div_div_eq_div_mul, hd6]; exact hdiv2 b6 m7 h6
    have hd8 : m0 / 256 = m8 := by rw [show (256 : Nat) = 128 * 2 by rfl, ← Nat.div_div_eq_div_mul, hd7]; exact hdiv2 b7 m8 h7
    have hd9 : m0 / 512 = m9 := by rw [show (512 : Nat) = 256 * 2 by rfl, ← Nat.div_div_eq_div_mul, hd8]; exact hdiv2 b8 m9 h8
    unfold swapRoot2Mask
    rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9,
        hmod2 b0 m1 h0, hmod2 b1 m2 h1, hmod2 b2 m3 h2, hmod2 b3 m4 h3, hmod2 b4 m5 h4,
        hmod2 b5 m6 h5, hmod2 b6 m7 h6, hmod2 b7 m8 h7, hmod2 b8 m9 h8,
        show m9 % 2 = b9 from Nat.mod_eq_of_lt h9]
    omega
  have hconv : ∀ (b : Bool) (c : Nat), (if b then c else 0) = c * (if b then 1 else 0) := by
    intro b c; cases b <;> simp
  have hlt2 : ∀ (b : Bool), (if b then 1 else 0) < 2 := by intro b; cases b <;> decide
  unfold maskOf23 subMask5 subMask4
  simp only [List.getD_cons_zero, List.getD_cons_succ, hasEdge_comm g v u]
  simp only [hconv _ 2, hconv _ 4, hconv _ 8, hconv _ 16, hconv _ 32,
             hconv _ 64, hconv _ 128, hconv _ 256, hconv _ 512]
  exact (hsw _ _ _ _ _ _ _ _ _ _ (hlt2 _) (hlt2 _) (hlt2 _) (hlt2 _) (hlt2 _)
             (hlt2 _) (hlt2 _) (hlt2 _) (hlt2 _) (hlt2 _)).symm

def evalT2Pair (Qbits QShift : Nat) (lut23P : Nat) (q2SymRow : Nat → Nat)
    (g u v r0 r1 r2 r3 r4 r5 : Nat) : Int :=
  if hasEdge g u v then 0 else
    let maskQ := (1 <<< Qbits) - 1
    let nb (r : Nat) : Nat := (if hasEdge g u r then 2 else 0) + (if hasEdge g v r then 4 else 0)
    let n0 := nb r0; let n1 := nb r1; let n2 := nb r2
    let n3 := nb r3; let n4 := nb r4; let n5 := nb r5
    let e01 := if hasEdge g r0 r1 then 1 else 0; let e02 := if hasEdge g r0 r2 then 1 else 0
    let e03 := if hasEdge g r0 r3 then 1 else 0; let e04 := if hasEdge g r0 r4 then 1 else 0
    let e05 := if hasEdge g r0 r5 then 1 else 0; let e12 := if hasEdge g r1 r2 then 1 else 0
    let e13 := if hasEdge g r1 r3 then 1 else 0; let e14 := if hasEdge g r1 r4 then 1 else 0
    let e15 := if hasEdge g r1 r5 then 1 else 0; let e23 := if hasEdge g r2 r3 then 1 else 0
    let e24 := if hasEdge g r2 r4 then 1 else 0; let e25 := if hasEdge g r2 r5 then 1 else 0
    let e34 := if hasEdge g r3 r4 then 1 else 0; let e35 := if hasEdge g r3 r5 then 1 else 0
    let e45 := if hasEdge g r4 r5 then 1 else 0
    let mk3 (na nb_ nc eab eac ebc : Nat) : Nat :=
      (lut23P >>> ((na + nb_ * 4 + eab * 32 + nc * 32 + eac * 256 + ebc * 512) * 7)) &&& 127
    let c (i j : Nat) : Nat := (q2SymRow i >>> (j * Qbits)) &&& maskQ
    let f012 := mk3 n0 n1 n2 e01 e02 e12; let f345 := mk3 n3 n4 n5 e34 e35 e45
    let f013 := mk3 n0 n1 n3 e01 e03 e13; let f245 := mk3 n2 n4 n5 e24 e25 e45
    let f014 := mk3 n0 n1 n4 e01 e04 e14; let f235 := mk3 n2 n3 n5 e23 e25 e35
    let f015 := mk3 n0 n1 n5 e01 e05 e15; let f234 := mk3 n2 n3 n4 e23 e24 e34
    let f023 := mk3 n0 n2 n3 e02 e03 e23; let f145 := mk3 n1 n4 n5 e14 e15 e45
    let f024 := mk3 n0 n2 n4 e02 e04 e24; let f135 := mk3 n1 n3 n5 e13 e15 e35
    let f025 := mk3 n0 n2 n5 e02 e05 e25; let f134 := mk3 n1 n3 n4 e13 e14 e34
    let f034 := mk3 n0 n3 n4 e03 e04 e34; let f125 := mk3 n1 n2 n5 e12 e15 e25
    let f035 := mk3 n0 n3 n5 e03 e05 e35; let f124 := mk3 n1 n2 n4 e12 e14 e24
    let f045 := mk3 n0 n4 n5 e04 e05 e45; let f123 := mk3 n1 n2 n3 e12 e13 e23
    let rawSum :=
      c f012 f345 + c f013 f245 + c f014 f235 + c f015 f234 + c f023 f145 +
      c f024 f135 + c f025 f134 + c f034 f125 + c f035 f124 + c f045 f123
    (rawSum : Int) - (10 * QShift : Int)

def fastHalfT2Ultra (Qbits QShift : Nat) (lut23P : Nat) (q2SymRow : Nat → Nat)
    (t26 : List (Nat × Nat × List Nat)) (g : Nat) : Int :=
  72 * sumListInt t26 (fun e =>
    let r := e.2.2
    evalT2Pair Qbits QShift lut23P q2SymRow g e.1 e.2.1
      (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0) (r.getD 4 0) (r.getD 5 0))

private def tbl2_3_paired : List (List Nat × List (List Nat × List Nat)) :=
  tbl2_6.flatMap fun e =>
    let r := e.2.2
    let splits := (sublistsInc 3 r).map fun a => (a, eraseList r a)
    [([e.1, e.2.1], splits), ([e.2.1, e.1], splits)]

private theorem tbl2_3_perm_paired :
    decide tbl2_3.Nodup && decide tbl2_3_paired.Nodup &&
    tbl2_3.all (tbl2_3_paired.contains ·) && tbl2_3_paired.all (tbl2_3.contains ·) = true := by
  decide +kernel

private def splits3Of6 (r : List Nat) : List (List Nat × List Nat) :=
  let r0 := r.getD 0 0; let r1 := r.getD 1 0; let r2 := r.getD 2 0
  let r3 := r.getD 3 0; let r4 := r.getD 4 0; let r5 := r.getD 5 0
  [([r0, r1, r2], [r3, r4, r5]), ([r3, r4, r5], [r0, r1, r2]),
   ([r0, r1, r3], [r2, r4, r5]), ([r2, r4, r5], [r0, r1, r3]),
   ([r0, r1, r4], [r2, r3, r5]), ([r2, r3, r5], [r0, r1, r4]),
   ([r0, r1, r5], [r2, r3, r4]), ([r2, r3, r4], [r0, r1, r5]),
   ([r0, r2, r3], [r1, r4, r5]), ([r1, r4, r5], [r0, r2, r3]),
   ([r0, r2, r4], [r1, r3, r5]), ([r1, r3, r5], [r0, r2, r4]),
   ([r0, r2, r5], [r1, r3, r4]), ([r1, r3, r4], [r0, r2, r5]),
   ([r0, r3, r4], [r1, r2, r5]), ([r1, r2, r5], [r0, r3, r4]),
   ([r0, r3, r5], [r1, r2, r4]), ([r1, r2, r4], [r0, r3, r5]),
   ([r0, r4, r5], [r1, r2, r3]), ([r1, r2, r3], [r0, r4, r5])]

private theorem tbl2_6_splits_perm :
    tbl2_6.all (fun e =>
      let r := e.2.2
      let s1 := (sublistsInc 3 r).map fun a => (a, eraseList r a)
      let s2 := splits3Of6 r
      decide s1.Nodup && decide s2.Nodup && s1.all (s2.contains ·) && s2.all (s1.contains ·)) = true := by
  decide +kernel

private theorem maskOf23_eq_mk3 (g u v a b c : Nat) (huv : hasEdge g u v = false) :
    maskOf23 g [u, v] [a, b, c] =
      ((if hasEdge g u a then 2 else 0) + (if hasEdge g v a then 4 else 0)) +
      ((if hasEdge g u b then 2 else 0) + (if hasEdge g v b then 4 else 0)) * 4 +
      (if hasEdge g a b then 1 else 0) * 32 +
      ((if hasEdge g u c then 2 else 0) + (if hasEdge g v c then 4 else 0)) * 32 +
      (if hasEdge g a c then 1 else 0) * 256 +
      (if hasEdge g b c then 1 else 0) * 512 := by
  unfold maskOf23 subMask5 subMask4
  simp only [List.getD_cons_zero, List.getD_cons_succ, huv, Bool.false_eq_true, ↓reduceIte]
  have h1 : (if hasEdge g u a then 2 else 0) ≤ 2 := by split <;> omega
  have h2 : (if hasEdge g v a then 4 else 0) ≤ 4 := by split <;> omega
  have h3 : (if hasEdge g u b then 2 else 0) ≤ 2 := by split <;> omega
  have h4 : (if hasEdge g v b then 4 else 0) ≤ 4 := by split <;> omega
  have h5 : (if hasEdge g u c then 2 else 0) ≤ 2 := by split <;> omega
  have h6 : (if hasEdge g v c then 4 else 0) ≤ 4 := by split <;> omega
  cases hasEdge g u b <;> cases hasEdge g v b <;> cases hasEdge g a b <;>
  cases hasEdge g u c <;> cases hasEdge g v c <;> cases hasEdge g a c <;>
  cases hasEdge g b c <;> simp <;> omega

private theorem maskOf23_mod2_of_false (g u v a b c : Nat) (huv : hasEdge g u v = false) :
    maskOf23 g [u, v] [a, b, c] % 2 = 0 := by
  rw [maskOf23_eq_mk3 g u v a b c huv]
  cases hasEdge g u a <;> cases hasEdge g v a <;>
  cases hasEdge g u b <;> cases hasEdge g v b <;>
  cases hasEdge g a b <;> cases hasEdge g u c <;>
  cases hasEdge g v c <;> cases hasEdge g a c <;>
  cases hasEdge g b c <;> decide

theorem fastHalfT2Ultra_eq (Qbits QShift QbitsS QShiftS : Nat)
    (lut23 : Nat → Nat) (lut23P : Nat) (act23Swap : Nat → Nat)
    (q2Row q2SymRow : Nat → Nat)
    (t23 : List (List Nat × List (List Nat × List Nat))) (ht23 : t23 = tbl2_3)
    (t26 : List (Nat × Nat × List Nat)) (ht26 : t26 = tbl2_6)
    (hlut23P : ∀ m, m < 1024 → (lut23P >>> (m * 7)) &&& 127 = lut23 m)
    (hlut23_lt : ∀ m, m < 1024 → m % 2 = 0 → lut23 m < 120)
    (hswap23 : ∀ m, m < 1024 → lut23 (swapRoot2Mask m) = act23Swap (lut23 m))
    (hact23_lt : ∀ i, i < 120 → act23Swap i < 120)
    (hq2_sym : ∀ i, i < 120 → ∀ j, j < 120 →
      fastRowCell Qbits QShift (q2Row i) j = fastRowCell Qbits QShift (q2Row j) i)
    (hq2Sym_eq : ∀ i, i < 120 → ∀ j, j < 120 →
      fastRowCell QbitsS QShiftS (q2SymRow i) j =
        fastRowCell Qbits QShift (q2Row i) j +
        fastRowCell Qbits QShift (q2Row (act23Swap i)) (act23Swap j))
    (g : Nat) :
    fastHalfT2 Qbits QShift lut23 q2Row t23 g =
      fastHalfT2Ultra QbitsS QShiftS lut23P q2SymRow t26 g := by
  unfold fastHalfT2 fastHalfT2Ultra
  rw [ht23, ht26]
  rw [sumListInt_eq_of_permBool tbl2_3 tbl2_3_paired tbl2_3_perm_paired]
  unfold tbl2_3_paired
  rw [sumListInt_flatMap]
  have hmul2 : ∀ xs (F : Nat × Nat × List Nat → Int),
      36 * sumListInt xs (fun e => 2 * F e) = 72 * sumListInt xs F := by
    intro xs F
    have hpull : sumListInt xs (fun e => 2 * F e) = 2 * sumListInt xs F := by
      induction xs with
      | nil => simp [sumListInt]
      | cons hd tl ih => simp only [sumListInt, ih, Int.mul_add]
    rw [hpull]; omega
  rw [← hmul2]
  congr 1
  apply sumListInt_congr
  intro e he
  simp only [sumListInt, Int.add_zero, List.getD_cons_zero, List.getD_cons_succ, hasEdge_comm g e.2.1 e.1]
  cases huv : hasEdge g e.1 e.2.1 with
  | true =>
    unfold evalT2Pair
    simp [huv]
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hperm := List.all_eq_true.mp tbl2_6_splits_perm e he
    rw [sumListInt_eq_of_permBool _ (splits3Of6 e.2.2) hperm,
        sumListInt_eq_of_permBool _ (splits3Of6 e.2.2) hperm]
    have hpair : ∀ a0 a1 a2 b0 b1 b2 : Nat,
        let a := [a0, a1, a2]; let b := [b0, b1, b2]
        let t (θ x y : List Nat) : Int :=
          let i := lut23 (maskOf23 g θ x); let j := lut23 (maskOf23 g θ y)
          if i < 120 && j < 120 then fastRowCell Qbits QShift (q2Row i) j else 0
        (t [e.1, e.2.1] a b + t [e.1, e.2.1] b a) + (t [e.2.1, e.1] a b + t [e.2.1, e.1] b a) =
          2 * fastRowCell QbitsS QShiftS (q2SymRow (lut23 (maskOf23 g [e.1, e.2.1] a)))
                (lut23 (maskOf23 g [e.1, e.2.1] b)) := by
      intro a0 a1 a2 b0 b1 b2
      dsimp only
      have hma_lt : maskOf23 g [e.1, e.2.1] [a0, a1, a2] < 1024 := subMask5_lt_1024 g _ _ _ _ _
      have hmb_lt : maskOf23 g [e.1, e.2.1] [b0, b1, b2] < 1024 := subMask5_lt_1024 g _ _ _ _ _
      have hi : lut23 (maskOf23 g [e.1, e.2.1] [a0, a1, a2]) < 120 :=
        hlut23_lt _ hma_lt (maskOf23_mod2_of_false g e.1 e.2.1 a0 a1 a2 huv)
      have hj : lut23 (maskOf23 g [e.1, e.2.1] [b0, b1, b2]) < 120 :=
        hlut23_lt _ hmb_lt (maskOf23_mod2_of_false g e.1 e.2.1 b0 b1 b2 huv)
      rw [maskOf23_swapRoot g e.1 e.2.1 a0 a1 a2, maskOf23_swapRoot g e.1 e.2.1 b0 b1 b2,
          hswap23 _ hma_lt, hswap23 _ hmb_lt]
      have his : act23Swap (lut23 (maskOf23 g [e.1, e.2.1] [a0, a1, a2])) < 120 := hact23_lt _ hi
      have hjs : act23Swap (lut23 (maskOf23 g [e.1, e.2.1] [b0, b1, b2])) < 120 := hact23_lt _ hj
      simp only [hi, hj, his, hjs, decide_true, Bool.and_self, ↓reduceIte]
      rw [hq2_sym _ hj _ hi, hq2_sym _ hjs _ his, hq2Sym_eq _ hi _ hj]
      omega
    have hmk : ∀ a b c : Nat,
        (lut23P >>> ((((if hasEdge g e.1 a then 2 else 0) + (if hasEdge g e.2.1 a then 4 else 0)) +
          ((if hasEdge g e.1 b then 2 else 0) + (if hasEdge g e.2.1 b then 4 else 0)) * 4 +
          (if hasEdge g a b then 1 else 0) * 32 +
          ((if hasEdge g e.1 c then 2 else 0) + (if hasEdge g e.2.1 c then 4 else 0)) * 32 +
          (if hasEdge g a c then 1 else 0) * 256 +
          (if hasEdge g b c then 1 else 0) * 512) * 7)) &&& 127 =
        lut23 (maskOf23 g [e.1, e.2.1] [a, b, c]) := by
      intro a b c
      rw [← maskOf23_eq_mk3 g e.1 e.2.1 a b c huv]
      exact hlut23P _ (subMask5_lt_1024 g _ _ _ _ _)
    unfold splits3Of6 evalT2Pair
    simp only [huv, Bool.false_eq_true, ↓reduceIte, sumListInt, Int.add_zero]
    simp only [hmk]
    have h1 := hpair (e.2.2.getD 0 0) (e.2.2.getD 1 0) (e.2.2.getD 2 0) (e.2.2.getD 3 0) (e.2.2.getD 4 0) (e.2.2.getD 5 0)
    have h2 := hpair (e.2.2.getD 0 0) (e.2.2.getD 1 0) (e.2.2.getD 3 0) (e.2.2.getD 2 0) (e.2.2.getD 4 0) (e.2.2.getD 5 0)
    have h3 := hpair (e.2.2.getD 0 0) (e.2.2.getD 1 0) (e.2.2.getD 4 0) (e.2.2.getD 2 0) (e.2.2.getD 3 0) (e.2.2.getD 5 0)
    have h4 := hpair (e.2.2.getD 0 0) (e.2.2.getD 1 0) (e.2.2.getD 5 0) (e.2.2.getD 2 0) (e.2.2.getD 3 0) (e.2.2.getD 4 0)
    have h5 := hpair (e.2.2.getD 0 0) (e.2.2.getD 2 0) (e.2.2.getD 3 0) (e.2.2.getD 1 0) (e.2.2.getD 4 0) (e.2.2.getD 5 0)
    have h6 := hpair (e.2.2.getD 0 0) (e.2.2.getD 2 0) (e.2.2.getD 4 0) (e.2.2.getD 1 0) (e.2.2.getD 3 0) (e.2.2.getD 5 0)
    have h7 := hpair (e.2.2.getD 0 0) (e.2.2.getD 2 0) (e.2.2.getD 5 0) (e.2.2.getD 1 0) (e.2.2.getD 3 0) (e.2.2.getD 4 0)
    have h8 := hpair (e.2.2.getD 0 0) (e.2.2.getD 3 0) (e.2.2.getD 4 0) (e.2.2.getD 1 0) (e.2.2.getD 2 0) (e.2.2.getD 5 0)
    have h9 := hpair (e.2.2.getD 0 0) (e.2.2.getD 3 0) (e.2.2.getD 5 0) (e.2.2.getD 1 0) (e.2.2.getD 2 0) (e.2.2.getD 4 0)
    have h10 := hpair (e.2.2.getD 0 0) (e.2.2.getD 4 0) (e.2.2.getD 5 0) (e.2.2.getD 1 0) (e.2.2.getD 2 0) (e.2.2.getD 3 0)
    simp only [fastRowCell, Int.natCast_add] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
    omega


def bit4 (n k : Nat) : Nat := (n / (2 ^ k)) % 2

def permAtt42 (ρ : List Nat) (att : Nat) : Nat :=
  let p0 := ρ.getD 0 0; let p1 := ρ.getD 1 0; let p2 := ρ.getD 2 0; let p3 := ρ.getD 3 0
  let lo := att % 16; let hi := (att / 16) % 16; let top := (att / 256) % 2
  (bit4 lo p0 + 2 * bit4 lo p1 + 4 * bit4 lo p2 + 8 * bit4 lo p3) +
  16 * (bit4 hi p0 + 2 * bit4 hi p1 + 4 * bit4 hi p2 + 8 * bit4 hi p3) +
  256 * top

def nb4 (g t0 t1 t2 t3 r : Nat) : Nat :=
  (if hasEdge g t0 r then 1 else 0) + (if hasEdge g t1 r then 2 else 0) +
  (if hasEdge g t2 r then 4 else 0) + (if hasEdge g t3 r then 8 else 0)

private theorem nb4_lt_16 (g t0 t1 t2 t3 r : Nat) : nb4 g t0 t1 t2 t3 r < 16 := by
  unfold nb4
  have h1 : (if hasEdge g t0 r then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if hasEdge g t1 r then 2 else 0) ≤ 2 := by split <;> omega
  have h3 : (if hasEdge g t2 r then 4 else 0) ≤ 4 := by split <;> omega
  have h4 : (if hasEdge g t3 r then 8 else 0) ≤ 8 := by split <;> omega
  omega

private theorem subMask4_lt_64_u (g v0 v1 v2 v3 : Nat) : subMask4 g v0 v1 v2 v3 < 64 := by
  unfold subMask4
  have h1 : (if hasEdge g v0 v1 then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if hasEdge g v0 v2 then 2 else 0) ≤ 2 := by split <;> omega
  have h3 : (if hasEdge g v1 v2 then 4 else 0) ≤ 4 := by split <;> omega
  have h4 : (if hasEdge g v0 v3 then 8 else 0) ≤ 8 := by split <;> omega
  have h5 : (if hasEdge g v1 v3 then 16 else 0) ≤ 16 := by split <;> omega
  have h6 : (if hasEdge g v2 v3 then 32 else 0) ≤ 32 := by split <;> omega
  omega

theorem maskOf42_div64_eq (g : Nat) (θ a : List Nat) :
    maskOf42 g θ a / 64 =
      nb4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 0 0) +
      16 * nb4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 1 0) +
      (if hasEdge g (a.getD 0 0) (a.getD 1 0) then 256 else 0) := by
  unfold maskOf42 subMask6 subMask5 nb4
  have h4 := subMask4_lt_64_u g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0)
  have hconv : ∀ (b : Bool) (c : Nat), (if b then c else 0) = c * (if b then 1 else 0) := by
    intro b c; cases b <;> simp
  have h0 : (if hasEdge g (θ.getD 0 0) (a.getD 0 0) then 1 else 0) ≤ 1 := by split <;> omega
  have h1 : (if hasEdge g (θ.getD 1 0) (a.getD 0 0) then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if hasEdge g (θ.getD 2 0) (a.getD 0 0) then 1 else 0) ≤ 1 := by split <;> omega
  have h3 : (if hasEdge g (θ.getD 3 0) (a.getD 0 0) then 1 else 0) ≤ 1 := by split <;> omega
  have h5 : (if hasEdge g (θ.getD 0 0) (a.getD 1 0) then 1 else 0) ≤ 1 := by split <;> omega
  have h6 : (if hasEdge g (θ.getD 1 0) (a.getD 1 0) then 1 else 0) ≤ 1 := by split <;> omega
  have h7 : (if hasEdge g (θ.getD 2 0) (a.getD 1 0) then 1 else 0) ≤ 1 := by split <;> omega
  have h8 : (if hasEdge g (θ.getD 3 0) (a.getD 1 0) then 1 else 0) ≤ 1 := by split <;> omega
  have h9 : (if hasEdge g (a.getD 0 0) (a.getD 1 0) then 1 else 0) ≤ 1 := by split <;> omega
  simp only [hconv _ 2, hconv _ 4, hconv _ 8, hconv _ 64, hconv _ 128, hconv _ 256,
             hconv _ 512, hconv _ 1024, hconv _ 2048, hconv _ 4096, hconv _ 8192, hconv _ 16384]
  omega

private theorem maskOf42_div64_lt_512 (g : Nat) (θ a : List Nat) :
    maskOf42 g θ a / 64 < 512 := by
  rw [maskOf42_div64_eq]
  have h0 := nb4_lt_16 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 0 0)
  have h1 := nb4_lt_16 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 1 0)
  have h2 : (if hasEdge g (a.getD 0 0) (a.getD 1 0) then 256 else 0) ≤ 256 := by split <;> omega
  omega

private theorem bit4_nb4 (g : Nat) (θ : List Nat) (r k : Nat) (hk : k < 4) :
    bit4 (nb4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) r) k =
      if hasEdge g (θ.getD k 0) r then 1 else 0 := by
  unfold bit4 nb4
  have h0 : (if hasEdge g (θ.getD 0 0) r then 1 else 0) ≤ 1 := by split <;> omega
  have h1 : (if hasEdge g (θ.getD 1 0) r then 2 else 0) ≤ 2 := by split <;> omega
  have h2 : (if hasEdge g (θ.getD 2 0) r then 4 else 0) ≤ 4 := by split <;> omega
  have h3 : (if hasEdge g (θ.getD 3 0) r then 8 else 0) ≤ 8 := by split <;> omega
  match k, hk with
  | 0, _ => cases hasEdge g (θ.getD 0 0) r <;> cases hasEdge g (θ.getD 1 0) r <;>
            cases hasEdge g (θ.getD 2 0) r <;> cases hasEdge g (θ.getD 3 0) r <;> decide
  | 1, _ => cases hasEdge g (θ.getD 0 0) r <;> cases hasEdge g (θ.getD 1 0) r <;>
            cases hasEdge g (θ.getD 2 0) r <;> cases hasEdge g (θ.getD 3 0) r <;> decide
  | 2, _ => cases hasEdge g (θ.getD 0 0) r <;> cases hasEdge g (θ.getD 1 0) r <;>
            cases hasEdge g (θ.getD 2 0) r <;> cases hasEdge g (θ.getD 3 0) r <;> decide
  | 3, _ => cases hasEdge g (θ.getD 0 0) r <;> cases hasEdge g (θ.getD 1 0) r <;>
            cases hasEdge g (θ.getD 2 0) r <;> cases hasEdge g (θ.getD 3 0) r <;> decide
  | _ + 4, hk => omega

theorem maskOf42_applyPermRoot (g : Nat) (θ ρ a : List Nat)
    (hρ_len : ρ.length = 4) (hρ_lt : ∀ k, k < 4 → ρ.getD k 0 < 4) :
    maskOf42 g (applyPermList θ ρ) a / 64 = permAtt42 ρ (maskOf42 g θ a / 64) := by
  have hget (k : Nat) (hk : k < 4) : (applyPermList θ ρ).getD k 0 = θ.getD (ρ.getD k 0) 0 := by
    have hk1 : k < (applyPermList θ ρ).length := by simp [applyPermList, hρ_len, hk]
    rw [list_getD_eq_getElem _ k hk1]; simp only [applyPermList, List.getElem_map]
    rw [← list_getD_eq_getElem ρ k (by omega) 0]
  rw [maskOf42_div64_eq, maskOf42_div64_eq]
  unfold permAtt42
  have h0 := nb4_lt_16 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 0 0)
  have h1 := nb4_lt_16 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 1 0)
  have he : (if hasEdge g (a.getD 0 0) (a.getD 1 0) then 256 else 0) =
            256 * (if hasEdge g (a.getD 0 0) (a.getD 1 0) then 1 else 0) := by
    cases hasEdge g (a.getD 0 0) (a.getD 1 0) <;> rfl
  have hlo : (nb4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 0 0) +
              16 * nb4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 1 0) +
              (if hasEdge g (a.getD 0 0) (a.getD 1 0) then 256 else 0)) % 16 =
             nb4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 0 0) := by
    rw [he]; omega
  have hhi : ((nb4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 0 0) +
               16 * nb4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 1 0) +
               (if hasEdge g (a.getD 0 0) (a.getD 1 0) then 256 else 0)) / 16) % 16 =
             nb4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 1 0) := by
    rw [he]; omega
  have htop : ((nb4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 0 0) +
                16 * nb4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (a.getD 1 0) +
                (if hasEdge g (a.getD 0 0) (a.getD 1 0) then 256 else 0)) / 256) % 2 =
              (if hasEdge g (a.getD 0 0) (a.getD 1 0) then 1 else 0) := by
    rw [he]; cases hasEdge g (a.getD 0 0) (a.getD 1 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega
  dsimp only
  rw [hlo, hhi, htop,
      bit4_nb4 g θ (a.getD 0 0) _ (hρ_lt 0 (by omega)),
      bit4_nb4 g θ (a.getD 0 0) _ (hρ_lt 1 (by omega)),
      bit4_nb4 g θ (a.getD 0 0) _ (hρ_lt 2 (by omega)),
      bit4_nb4 g θ (a.getD 0 0) _ (hρ_lt 3 (by omega)),
      bit4_nb4 g θ (a.getD 1 0) _ (hρ_lt 0 (by omega)),
      bit4_nb4 g θ (a.getD 1 0) _ (hρ_lt 1 (by omega)),
      bit4_nb4 g θ (a.getD 1 0) _ (hρ_lt 2 (by omega)),
      bit4_nb4 g θ (a.getD 1 0) _ (hρ_lt 3 (by omega)),
      hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
  unfold nb4
  have hconv : ∀ (b : Bool) (c : Nat), (if b then c else 0) = c * (if b then 1 else 0) := by
    intro b c; cases b <;> simp
  simp only [hconv _ 2, hconv _ 4, hconv _ 8, hconv _ 256]

theorem applyPermList_comp (s σ ρ : List Nat)
    (hσ : σ.length = 4) (hρ : ∀ x ∈ ρ, x < 4) :
    applyPermList s (applyPermList σ ρ) = applyPermList (applyPermList s σ) ρ := by
  unfold applyPermList
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  have hxlt : x < 4 := hρ x hx
  have hxσ : x < (σ.map fun idx => s.getD idx 0).length := by simp [hσ, hxlt]
  rw [list_getD_eq_getElem _ x hxσ, List.getElem_map, ← list_getD_eq_getElem σ x (by omega) 0]
  rfl

def decodeT4Perm (t4CanonP m4 : Nat) : List Nat :=
  let code := (t4CanonP >>> (m4 * 11)) &&& 2047
  [(code >>> 3) &&& 3, (code >>> 5) &&& 3, (code >>> 7) &&& 3, (code >>> 9) &&& 3]

def decodeT4Tau (t4CanonP m4 : Nat) : Nat :=
  ((t4CanonP >>> (m4 * 11)) &&& 2047) &&& 7

def evalT4Quad (Qbits QShift : Nat) (t4CanonP lut42P : Nat) (q4SymRow : Nat → Nat → Nat)
    (g s0 s1 s2 s3 r0 r1 r2 r3 : Nat) : Int :=
  let m4 := subMask4 g s0 s1 s2 s3
  let code := (t4CanonP >>> (m4 * 11)) &&& 2047
  let τ := code &&& 7
  if τ < 7 then
    let getS (idx : Nat) : Nat := match idx with | 0 => s0 | 1 => s1 | 2 => s2 | _ => s3
    let t0 := getS ((code >>> 3) &&& 3)
    let t1 := getS ((code >>> 5) &&& 3)
    let t2 := getS ((code >>> 7) &&& 3)
    let t3 := getS ((code >>> 9) &&& 3)
    let n0 := nb4 g t0 t1 t2 t3 r0
    let n1 := nb4 g t0 t1 t2 t3 r1
    let n2 := nb4 g t0 t1 t2 t3 r2
    let n3 := nb4 g t0 t1 t2 t3 r3
    let fL (att : Nat) : Nat := (lut42P >>> (att * 9)) &&& 511
    let a01 := fL (n0 + 16 * n1 + if hasEdge g r0 r1 then 256 else 0)
    let a23 := fL (n2 + 16 * n3 + if hasEdge g r2 r3 then 256 else 0)
    let a02 := fL (n0 + 16 * n2 + if hasEdge g r0 r2 then 256 else 0)
    let a13 := fL (n1 + 16 * n3 + if hasEdge g r1 r3 then 256 else 0)
    let a03 := fL (n0 + 16 * n3 + if hasEdge g r0 r3 then 256 else 0)
    let a12 := fL (n1 + 16 * n2 + if hasEdge g r1 r2 then 256 else 0)
    let maskQ := (1 <<< Qbits) - 1
    let c (i j : Nat) : Nat := (q4SymRow τ i >>> (j * Qbits)) &&& maskQ
    ((c a01 a23 + c a02 a13 + c a03 a12 : Nat) : Int) - (3 * QShift : Int)
  else 0

def fastHalfT4Ultra (Qbits QShift : Nat) (t4CanonP lut42P : Nat) (q4SymRow : Nat → Nat → Nat)
    (t4 : List (List Nat × List Nat)) (g : Nat) : Int :=
  8 * sumListInt t4 (fun sr =>
    let s := sr.1; let r := sr.2
    evalT4Quad Qbits QShift t4CanonP lut42P q4SymRow g
      (s.getD 0 0) (s.getD 1 0) (s.getD 2 0) (s.getD 3 0)
      (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0))

private def splits2Of4 (r : List Nat) : List (List Nat × List Nat) :=
  let r0 := r.getD 0 0; let r1 := r.getD 1 0; let r2 := r.getD 2 0; let r3 := r.getD 3 0
  [([r0, r1], [r2, r3]), ([r2, r3], [r0, r1]),
   ([r0, r2], [r1, r3]), ([r1, r3], [r0, r2]),
   ([r0, r3], [r1, r2]), ([r1, r2], [r0, r3])]

private theorem tbl4_splits_perm :
    tbl4.all (fun sr =>
      let r := sr.2
      let s1 := (sublistsInc 2 r).map fun a => (a, eraseList r a)
      let s2 := splits2Of4 r
      decide s1.Nodup && decide s2.Nodup && s1.all (s2.contains ·) && s2.all (s1.contains ·)) = true := by
  decide +kernel

theorem fastHalfT4Ultra_eq (Qbits QShift QbitsS QShiftS : Nat)
    (canon4Active : Nat → List (List Nat))
    (blockOfRoot4 : Nat → Nat) (lut42 : Nat → Nat)
    (q4Row q4SymRow : Nat → Nat → Nat)
    (t4CanonP lut42P : Nat)
    (aut4Fn : Nat → List (List Nat))
    (act42Fn : List Nat → Nat → Nat)
    (t42 : List (List Nat × List (List Nat × List Nat))) (ht42 : t42 = tbl4_2)
    (t4 : List (List Nat × List Nat)) (ht4 : t4 = tbl4)
    (hlut42P : ∀ att, att < 512 → (lut42P >>> (att * 9)) &&& 511 = lut42 att)
    (hlut42_lt : ∀ att, att < 512 → lut42 att < 272)
    (hcanon_inact : ∀ m4, m4 < 64 → decodeT4Tau t4CanonP m4 ≥ 7 → canon4Active m4 = [])
    (hcanon_act : ∀ m4, m4 < 64 → decodeT4Tau t4CanonP m4 < 7 →
      let τ := decodeT4Tau t4CanonP m4
      let σ0 := decodeT4Perm t4CanonP m4
      let expanded := (aut4Fn τ).map (applyPermList σ0)
      (decide (canon4Active m4).Nodup && decide expanded.Nodup &&
       (canon4Active m4).all (expanded.contains ·) && expanded.all ((canon4Active m4).contains ·)) = true ∧
      σ0 ∈ injFrom 4 [0, 1, 2, 3] ∧
      ∀ ρ ∈ aut4Fn τ, applyPermList σ0 ρ ∈ injFrom 4 [0, 1, 2, 3] ∧
        blockOfRoot4 (relabel4 m4 (applyPermList σ0 ρ)) = τ)
    (haut4_mem : ∀ τ, τ < 7 → ∀ ρ ∈ aut4Fn τ, ρ ∈ injFrom 4 [0, 1, 2, 3])
    (hact42_eq : ∀ τ, τ < 7 → ∀ ρ ∈ aut4Fn τ, ∀ att, att < 512 →
      lut42 (permAtt42 ρ att) = act42Fn ρ (lut42 att))
    (hact42_lt : ∀ τ, τ < 7 → ∀ ρ ∈ aut4Fn τ, ∀ i, i < 272 → act42Fn ρ i < 272)
    (hq4_sym : ∀ τ, τ < 7 → ∀ i, i < 272 → ∀ j, j < 272 →
      fastRowCell Qbits QShift (q4Row τ i) j = fastRowCell Qbits QShift (q4Row τ j) i)
    (hq4Sym_eq : ∀ τ, τ < 7 → ∀ i, i < 272 → ∀ j, j < 272 →
      fastRowCell QbitsS QShiftS (q4SymRow τ i) j =
        sumListInt (aut4Fn τ) (fun ρ =>
          fastRowCell Qbits QShift (q4Row τ (act42Fn ρ i)) (act42Fn ρ j)))
    (g : Nat) :
    fastHalfT4 Qbits QShift canon4Active blockOfRoot4 lut42 q4Row t42 g =
      fastHalfT4Ultra QbitsS QShiftS t4CanonP lut42P q4SymRow t4 g := by
  unfold fastHalfT4 fastHalfT4Ultra
  rw [ht42, ht4, tbl4_2, tbl4, sumListInt_map, sumListInt_map]
  have hmul2 : ∀ xs (F : List Nat → Int),
      4 * sumListInt xs (fun s => 2 * F s) = 8 * sumListInt xs F := by
    intro xs F
    have hpull : sumListInt xs (fun s => 2 * F s) = 2 * sumListInt xs F := by
      induction xs with
      | nil => simp [sumListInt]
      | cons hd tl ih => simp only [sumListInt, ih, Int.mul_add]
    rw [hpull]; omega
  rw [← hmul2]
  congr 1
  apply sumListInt_congr
  intro s hs
  dsimp only
  let r := eraseList (List.range 8) s
  let m4 := maskOf4 g s
  have hm4_lt : m4 < 64 := subMask4_lt_64_u g _ _ _ _
  have hm4_eq : subMask4 g (s.getD 0 0) (s.getD 1 0) (s.getD 2 0) (s.getD 3 0) = m4 := rfl
  unfold evalT4Quad
  rw [hm4_eq]
  change _ = 2 * (if decodeT4Tau t4CanonP m4 < 7 then _ else 0)
  by_cases hτ : decodeT4Tau t4CanonP m4 < 7
  · simp only [hτ, ↓reduceIte]
    let τ := decodeT4Tau t4CanonP m4
    let σ0 := decodeT4Perm t4CanonP m4
    obtain ⟨hperm_act, hσ0_inj, hblk⟩ := hcanon_act m4 hm4_lt hτ
    have hnd04 : ([0, 1, 2, 3] : List Nat).Nodup := by decide
    obtain ⟨hσ0_len, _, hσ0_sub⟩ := (injFrom_mem_iff 4 hnd04 σ0).mp hσ0_inj
    rw [sumListInt_eq_of_permBool _ ((aut4Fn τ).map (applyPermList σ0)) hperm_act, sumListInt_map]
    have hperm_sr : (s, r) ∈ tbl4 := by
      unfold tbl4; exact List.mem_map.mpr ⟨s, hs, rfl⟩
    have hperm_splits := List.all_eq_true.mp tbl4_splits_perm (s, r) hperm_sr
    dsimp only at hperm_splits
    let θ0 := applyPermList s σ0
    have hθ0_get : ∀ k, k < 4 →
        θ0.getD k 0 = match σ0.getD k 0 with
          | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0 := by
      intro k hk
      have hk1 : k < θ0.length := by simp [θ0, applyPermList, hσ0_len, hk]
      rw [list_getD_eq_getElem _ k hk1]; simp only [θ0, applyPermList, List.getElem_map]
      rw [← list_getD_eq_getElem σ0 k (by omega) 0]
      have hmem := hσ0_sub (σ0[k]'(by omega)) (List.getElem_mem (by omega))
      rw [← list_getD_eq_getElem σ0 k (by omega) 0] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h <;> rw [h] <;> rfl
    have hstep_ρ : ∀ ρ ∈ aut4Fn τ,
        (let θ := applyPermList s (applyPermList σ0 ρ)
         let τ' := blockOfRoot4 (maskOf4 g θ)
         if τ' < 7 then
           sumListInt ((sublistsInc 2 r).map fun a => (a, eraseList r a)) (fun ab =>
             let i := lut42 (maskOf42 g θ ab.1 / 64)
             let j := lut42 (maskOf42 g θ ab.2 / 64)
             if i < 272 && j < 272 then fastRowCell Qbits QShift (q4Row τ' i) j else 0)
         else 0) =
        2 * (fastRowCell Qbits QShift (q4Row τ (act42Fn ρ (lut42 (maskOf42 g θ0 [r.getD 0 0, r.getD 1 0] / 64))))
               (act42Fn ρ (lut42 (maskOf42 g θ0 [r.getD 2 0, r.getD 3 0] / 64))) +
             fastRowCell Qbits QShift (q4Row τ (act42Fn ρ (lut42 (maskOf42 g θ0 [r.getD 0 0, r.getD 2 0] / 64))))
               (act42Fn ρ (lut42 (maskOf42 g θ0 [r.getD 1 0, r.getD 3 0] / 64))) +
             fastRowCell Qbits QShift (q4Row τ (act42Fn ρ (lut42 (maskOf42 g θ0 [r.getD 0 0, r.getD 3 0] / 64))))
               (act42Fn ρ (lut42 (maskOf42 g θ0 [r.getD 1 0, r.getD 2 0] / 64)))) := by
      intro ρ hρ
      have hρ_inj := haut4_mem τ hτ ρ hρ
      obtain ⟨hρ_len, _, hρ_sub⟩ := (injFrom_mem_iff 4 hnd04 ρ).mp hρ_inj
      have hρ_lt_mem : ∀ x ∈ ρ, x < 4 := by
        intro x hx; have := hρ_sub x hx; simp at this; omega
      have hρ_lt : ∀ k, k < 4 → ρ.getD k 0 < 4 := by
        intro k hk; rw [list_getD_eq_getElem ρ k (by omega)]
        exact hρ_lt_mem _ (List.getElem_mem (by omega))
      have hcomp_inj : applyPermList σ0 ρ ∈ injFrom 4 [0, 1, 2, 3] := (hblk ρ hρ).1
      have hτ_eq : blockOfRoot4 (maskOf4 g (applyPermList s (applyPermList σ0 ρ))) = τ := by
        rw [maskOf4_applyPermList g s (applyPermList σ0 ρ) hcomp_inj]
        exact (hblk ρ hρ).2
      dsimp only
      rw [hτ_eq, ite_eq_left_of_eq_true _ _ (eq_true hτ)]
      rw [sumListInt_eq_of_permBool _ (splits2Of4 r) hperm_splits]
      have hθ_eq : applyPermList s (applyPermList σ0 ρ) = applyPermList θ0 ρ :=
        applyPermList_comp s σ0 ρ hσ0_len hρ_lt_mem
      rw [hθ_eq]
      have hpair4 : ∀ a b : List Nat,
          let ia := lut42 (maskOf42 g (applyPermList θ0 ρ) a / 64)
          let ib := lut42 (maskOf42 g (applyPermList θ0 ρ) b / 64)
          (if ia < 272 && ib < 272 then fastRowCell Qbits QShift (q4Row τ ia) ib else 0) +
          (if ib < 272 && ia < 272 then fastRowCell Qbits QShift (q4Row τ ib) ia else 0) =
          2 * fastRowCell Qbits QShift
                (q4Row τ (act42Fn ρ (lut42 (maskOf42 g θ0 a / 64))))
                (act42Fn ρ (lut42 (maskOf42 g θ0 b / 64))) := by
        intro a b
        dsimp only
        rw [maskOf42_applyPermRoot g θ0 ρ a hρ_len hρ_lt,
            maskOf42_applyPermRoot g θ0 ρ b hρ_len hρ_lt,
            hact42_eq τ hτ ρ hρ _ (maskOf42_div64_lt_512 g θ0 a),
            hact42_eq τ hτ ρ hρ _ (maskOf42_div64_lt_512 g θ0 b)]
        have hia : act42Fn ρ (lut42 (maskOf42 g θ0 a / 64)) < 272 :=
          hact42_lt τ hτ ρ hρ _ (hlut42_lt _ (maskOf42_div64_lt_512 g θ0 a))
        have hib : act42Fn ρ (lut42 (maskOf42 g θ0 b / 64)) < 272 :=
          hact42_lt τ hτ ρ hρ _ (hlut42_lt _ (maskOf42_div64_lt_512 g θ0 b))
        simp only [hia, hib, decide_true, Bool.and_self, ↓reduceIte]
        rw [hq4_sym τ hτ _ hib _ hia]
        omega
      unfold splits2Of4
      simp only [sumListInt, Int.add_zero]
      have hp1 := hpair4 [r.getD 0 0, r.getD 1 0] [r.getD 2 0, r.getD 3 0]
      have hp2 := hpair4 [r.getD 0 0, r.getD 2 0] [r.getD 1 0, r.getD 3 0]
      have hp3 := hpair4 [r.getD 0 0, r.getD 3 0] [r.getD 1 0, r.getD 2 0]
      dsimp only at hp1 hp2 hp3
      omega
    rw [sumListInt_congr _ _ _ hstep_ρ]
    have hpull2 : ∀ xs (F : List Nat → Int),
        sumListInt xs (fun ρ => 2 * F ρ) = 2 * sumListInt xs F := by
      intro xs F
      induction xs with
      | nil => simp [sumListInt]
      | cons hd tl ih => simp only [sumListInt, ih, Int.mul_add]
    rw [hpull2]
    congr 1
    rw [sumListInt_add, sumListInt_add,
        ← hq4Sym_eq τ hτ _ (hlut42_lt _ (maskOf42_div64_lt_512 g θ0 [r.getD 0 0, r.getD 1 0]))
                         _ (hlut42_lt _ (maskOf42_div64_lt_512 g θ0 [r.getD 2 0, r.getD 3 0])),
        ← hq4Sym_eq τ hτ _ (hlut42_lt _ (maskOf42_div64_lt_512 g θ0 [r.getD 0 0, r.getD 2 0]))
                         _ (hlut42_lt _ (maskOf42_div64_lt_512 g θ0 [r.getD 1 0, r.getD 3 0])),
        ← hq4Sym_eq τ hτ _ (hlut42_lt _ (maskOf42_div64_lt_512 g θ0 [r.getD 0 0, r.getD 3 0]))
                         _ (hlut42_lt _ (maskOf42_div64_lt_512 g θ0 [r.getD 1 0, r.getD 2 0]))]
    have hfL : ∀ x y : Nat,
        (lut42P >>> ((nb4 g
          (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 3) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0)
          (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 5) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0)
          (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 7) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0)
          (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 9) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0) x +
          16 * nb4 g
          (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 3) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0)
          (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 5) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0)
          (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 7) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0)
          (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 9) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0) y +
          if hasEdge g x y then 256 else 0) * 9)) &&& 511 =
        lut42 (maskOf42 g θ0 [x, y] / 64) := by
      intro x y
      have h0' : (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 3) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0) = θ0.getD 0 0 := (hθ0_get 0 (by omega)).symm
      have h1' : (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 5) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0) = θ0.getD 1 0 := (hθ0_get 1 (by omega)).symm
      have h2' : (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 7) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0) = θ0.getD 2 0 := (hθ0_get 2 (by omega)).symm
      have h3' : (match ((t4CanonP >>> (m4 * 11) &&& 2047) >>> 9) &&& 3 with | 0 => s.getD 0 0 | 1 => s.getD 1 0 | 2 => s.getD 2 0 | _ => s.getD 3 0) = θ0.getD 3 0 := (hθ0_get 3 (by omega)).symm
      rw [h0', h1', h2', h3']
      have hdiv := maskOf42_div64_eq g θ0 [x, y]
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hdiv
      rw [← hdiv]
      exact hlut42P _ (maskOf42_div64_lt_512 g θ0 [x, y])
    simp only [hfL, fastRowCell, Int.natCast_add]
    dsimp only [τ, r, decodeT4Tau]
    omega
  · simp only [hτ, ↓reduceIte, Int.mul_zero]
    rw [hcanon_inact m4 hm4_lt (by omega)]
    rfl


def checkOneGraphUltra (Qbits QShift QbitsS QShiftS nAct nRoot6 target scale : Nat)
    (lut4 : Nat → Nat) (t4CanonP lut23P lut42P : Nat)
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (aut6Fn : Nat → List (List Nat))
    (q0Row q2SymRow : Nat → Nat) (q4SymRow q6Row : Nat → Nat → Nat)
    (t4 : List (List Nat × List Nat))
    (t26 : List (Nat × Nat × List Nat))
    (g : Nat) (witsG witsC : List Nat) : Bool :=
  match fastHalfT6Aux Qbits QShift nAct nRoot6 rootMask6Fn perm6Fn aut6Fn q6Row g t26 witsG 0,
        fastHalfT6Aux Qbits QShift nAct nRoot6 rootMask6Fn perm6Fn aut6Fn q6Row (complement8 g) t26 witsC 0 with
  | some s6G, some s6C =>
    let gc := complement8 g
    let sG := fastHalfT0 Qbits QShift lut4 q0Row t4 g +
              fastHalfT2Ultra QbitsS QShiftS lut23P q2SymRow t26 g +
              fastHalfT4Ultra QbitsS QShiftS t4CanonP lut42P q4SymRow t4 g + s6G
    let sC := fastHalfT0 Qbits QShift lut4 q0Row t4 gc +
              fastHalfT2Ultra QbitsS QShiftS lut23P q2SymRow t26 gc +
              fastHalfT4Ultra QbitsS QShiftS t4CanonP lut42P q4SymRow t4 gc + s6C
    decide ((target : Int) + (sG + sC) ≤ (scale : Int) * (monoCliques5Mask8 g : Int))
  | _, _ => false

def checkGraphShardUltra (Qbits QShift QbitsS QShiftS nAct nRoot6 target scale : Nat)
    (lut4 : Nat → Nat) (t4CanonP lut23P lut42P : Nat)
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (aut6Fn : Nat → List (List Nat))
    (q0Row q2SymRow : Nat → Nat) (q4SymRow q6Row : Nat → Nat → Nat)
    (t4 : List (List Nat × List Nat))
    (t26 : List (Nat × Nat × List Nat)) :
    List (Nat × List Nat × List Nat) → Bool
  | [] => true
  | (g, witsG, witsC) :: rest =>
    if checkOneGraphUltra Qbits QShift QbitsS QShiftS nAct nRoot6 target scale
         lut4 t4CanonP lut23P lut42P rootMask6Fn perm6Fn aut6Fn q0Row q2SymRow q4SymRow q6Row t4 t26 g witsG witsC then
      checkGraphShardUltra Qbits QShift QbitsS QShiftS nAct nRoot6 target scale
        lut4 t4CanonP lut23P lut42P rootMask6Fn perm6Fn aut6Fn q0Row q2SymRow q4SymRow q6Row t4 t26 rest
    else false

theorem checkGraphShardUltra_sound (Qbits QShift QbitsS QShiftS nAct nRoot6 target scale : Nat)
    (lut4 lut23 lut42 blockOfRoot4 : Nat → Nat)
    (rootMask4 : Array Nat) (canon4Active : Nat → List (List Nat))
    (rootMask6 : Array Nat) (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (aut6 : Array (List (List Nat))) (aut6Fn : Nat → List (List Nat))
    (q0Rows q2Rows : List Nat) (q4Rows q6Rows : Array (List Nat))
    (q0Row q2Row q2SymRow : Nat → Nat) (q4Row q4SymRow q6Row : Nat → Nat → Nat)
    (t4CanonP lut23P lut42P : Nat)
    (act23Swap : Nat → Nat) (aut4Fn : Nat → List (List Nat)) (act42Fn : List Nat → Nat → Nat)
    (t4 : List (List Nat × List Nat)) (t26 : List (Nat × Nat × List Nat))
    (ht4 : t4 = tbl4) (ht26 : t26 = tbl2_6)
    (hq0_len : q0Rows.length = 11) (hq0_fn : ∀ i, i < 11 → q0Row i = q0Rows.getD i 0)
    (hinv0 : ∀ g (a u : List Nat), IsStrictIncNat a → a.length = 4 →
      u ∈ injFrom 4 a → lut4 (maskOf4 g u) = lut4 (maskOf4 g a))
    (hq2_len : q2Rows.length = 120) (hq2_fn : ∀ i, i < 120 → q2Row i = q2Rows.getD i 0)
    (hinv2 : ∀ g θ (a u : List Nat), IsStrictIncNat a → a.length = 3 →
      u ∈ injFrom 3 a → lut23 (maskOf23 g θ u) = lut23 (maskOf23 g θ a))
    (hskip2 : ∀ m, m % 2 = 1 → lut23 m = 120)
    (hlut23P : ∀ m, m < 1024 → (lut23P >>> (m * 7)) &&& 127 = lut23 m)
    (hlut23_lt : ∀ m, m < 1024 → m % 2 = 0 → lut23 m < 120)
    (hswap23 : ∀ m, m < 1024 → lut23 (swapRoot2Mask m) = act23Swap (lut23 m))
    (hact23_lt : ∀ i, i < 120 → act23Swap i < 120)
    (hq2_sym : ∀ i, i < 120 → ∀ j, j < 120 →
      fastRowCell Qbits QShift (q2Row i) j = fastRowCell Qbits QShift (q2Row j) i)
    (hq2Sym_eq : ∀ i, i < 120 → ∀ j, j < 120 →
      fastRowCell QbitsS QShiftS (q2SymRow i) j =
        fastRowCell Qbits QShift (q2Row i) j +
        fastRowCell Qbits QShift (q2Row (act23Swap i)) (act23Swap j))
    (hrm4_uniq : ∀ m6, m6 < 64 → ∀ τ, τ < 7 →
      (m6 == rootMask4.getD τ 0) = (blockOfRoot4 m6 == τ))
    (hq4_len : ∀ τ, τ < 7 → (q4Rows.getD τ []).length = 272)
    (hq4_fn : ∀ τ, τ < 7 → ∀ i, i < 272 → q4Row τ i = (q4Rows.getD τ []).getD i 0)
    (hinv4 : ∀ g θ (a u : List Nat), IsStrictIncNat a → a.length = 2 →
      u ∈ injFrom 2 a → lut42 (maskOf42 g θ u / 64) = lut42 (maskOf42 g θ a / 64))
    (hact4_nd : ∀ m6, m6 < 64 → (canon4Active m6).Nodup)
    (hact4_sub : ∀ m6, m6 < 64 → ∀ σ ∈ canon4Active m6, σ ∈ injFrom 4 [0, 1, 2, 3])
    (hact4_zero : ∀ g (s : List Nat) (σ : List Nat), IsStrictIncNat s → s.length = 4 →
      σ ∈ injFrom 4 [0, 1, 2, 3] → σ ∉ canon4Active (maskOf4 g s) →
      blockOfRoot4 (maskOf4 g (applyPermList s σ)) ≥ 7)
    (hlut42P : ∀ att, att < 512 → (lut42P >>> (att * 9)) &&& 511 = lut42 att)
    (hlut42_lt : ∀ att, att < 512 → lut42 att < 272)
    (hcanon_inact : ∀ m4, m4 < 64 → decodeT4Tau t4CanonP m4 ≥ 7 → canon4Active m4 = [])
    (hcanon_act : ∀ m4, m4 < 64 → decodeT4Tau t4CanonP m4 < 7 →
      let τ := decodeT4Tau t4CanonP m4
      let σ0 := decodeT4Perm t4CanonP m4
      let expanded := (aut4Fn τ).map (applyPermList σ0)
      (decide (canon4Active m4).Nodup && decide expanded.Nodup &&
       (canon4Active m4).all (expanded.contains ·) && expanded.all ((canon4Active m4).contains ·)) = true ∧
      σ0 ∈ injFrom 4 [0, 1, 2, 3] ∧
      ∀ ρ ∈ aut4Fn τ, applyPermList σ0 ρ ∈ injFrom 4 [0, 1, 2, 3] ∧
        blockOfRoot4 (relabel4 m4 (applyPermList σ0 ρ)) = τ)
    (haut4_mem : ∀ τ, τ < 7 → ∀ ρ ∈ aut4Fn τ, ρ ∈ injFrom 4 [0, 1, 2, 3])
    (hact42_eq : ∀ τ, τ < 7 → ∀ ρ ∈ aut4Fn τ, ∀ att, att < 512 →
      lut42 (permAtt42 ρ att) = act42Fn ρ (lut42 att))
    (hact42_lt : ∀ τ, τ < 7 → ∀ ρ ∈ aut4Fn τ, ∀ i, i < 272 → act42Fn ρ i < 272)
    (hq4_sym : ∀ τ, τ < 7 → ∀ i, i < 272 → ∀ j, j < 272 →
      fastRowCell Qbits QShift (q4Row τ i) j = fastRowCell Qbits QShift (q4Row τ j) i)
    (hq4Sym_eq : ∀ τ, τ < 7 → ∀ i, i < 272 → ∀ j, j < 272 →
      fastRowCell QbitsS QShiftS (q4SymRow τ i) j =
        sumListInt (aut4Fn τ) (fun ρ =>
          fastRowCell Qbits QShift (q4Row τ (act42Fn ρ i)) (act42Fn ρ j)))
    (hrm6_sz : rootMask6.size = nRoot6)
    (hrm6_fn : ∀ τ, τ < nRoot6 → rootMask6Fn τ = rootMask6.getD τ 0)
    (hperm6 : ∀ pidx, pidx < 720 → perm6Fn pidx ∈ allPerms6)
    (haut6_fn : ∀ τ, τ < nAct → aut6Fn τ = aut6.getD τ [])
    (haut6_nd : ∀ τ, τ < rootMask6.size → (aut6.getD τ []).Nodup)
    (haut6_sub : ∀ τ, τ < rootMask6.size → ∀ ρ ∈ aut6.getD τ [], ρ ∈ allPerms6)
    (haut6_fix : ∀ τ, τ < rootMask6.size → ∀ ρ ∈ aut6.getD τ [],
      relabel6 (rootMask6.getD τ 0) ρ = rootMask6.getD τ 0)
    (haut6_disj : ∀ τ, τ < rootMask6.size → ∀ ρ ∈ allPerms6, ∀ τ', τ' < nAct →
      relabel6 (rootMask6.getD τ 0) ρ = rootMask6.getD τ' 0 → τ' = τ ∧ ρ ∈ aut6.getD τ [])
    (hq6_len : ∀ τ, τ < nAct → (q6Rows.getD τ []).length = 64)
    (hq6_fn : ∀ τ, τ < nAct → ∀ i, i < 64 → q6Row τ i = (q6Rows.getD τ []).getD i 0)
    (shard : List (Nat × List Nat × List Nat))
    (hchk : checkGraphShardUltra Qbits QShift QbitsS QShiftS nAct nRoot6 target scale
      lut4 t4CanonP lut23P lut42P rootMask6Fn perm6Fn aut6Fn q0Row q2SymRow q4SymRow q6Row t4 t26 shard = true) :
    let b0 : FlagBlock := ⟨0, 11, lut4, packedMatToArray Qbits QShift 11 q0Rows⟩
    let b2 : FlagBlock := ⟨2, 120, lut23, packedMatToArray Qbits QShift 120 q2Rows⟩
    let bs4 := (List.range 7).map fun τ =>
      mkBlock4 (rootMask4.getD τ 0) lut42 (packedMatToArray Qbits QShift 272 (q4Rows.getD τ []))
    let bs6 := (List.range nAct).map fun τ =>
      mkBlock6 (rootMask6.getD τ 0) (packedMatToArray Qbits QShift 64 (q6Rows.getD τ []))
    let F : Nat → Int := fun g => evalBlock b0 g + evalBlock b2 g + evalBlockList bs4 g + evalBlockList bs6 g
    ∀ g_c ∈ shard.map Prod.fst,
      (target : Int) + sym8 F g_c ≤ (scale : Int) * (monoCliques5Mask8 g_c : Int) := by
  intro b0 b2 bs4 bs6 F
  induction shard with
  | nil => intro g hg; simp at hg
  | cons hd tl ih =>
    rcases hd with ⟨g, witsG, witsC⟩
    unfold checkGraphShardUltra at hchk
    split at hchk
    · rename_i hone
      intro g_c hgc
      simp only [List.map_cons, List.mem_cons] at hgc
      rcases hgc with rfl | htl
      · unfold checkOneGraphUltra at hone
        cases h6G : fastHalfT6Aux Qbits QShift nAct nRoot6 rootMask6Fn perm6Fn aut6Fn q6Row g_c t26 witsG 0 with
        | none => rw [h6G] at hone; cases hone
        | some s6G =>
          cases h6C : fastHalfT6Aux Qbits QShift nAct nRoot6 rootMask6Fn perm6Fn aut6Fn q6Row (complement8 g_c) t26 witsC 0 with
          | none => rw [h6G, h6C] at hone; cases hone
          | some s6C =>
            rw [h6G, h6C] at hone
            dsimp only at hone
            have hineq := of_decide_eq_true hone
            have hhalf (x : Nat) (wx : List Nat) (s6x : Int)
                (h6x : fastHalfT6Aux Qbits QShift nAct nRoot6 rootMask6Fn perm6Fn aut6Fn q6Row x t26 wx 0 = some s6x) :
                halfSym8 F x =
                  fastHalfT0 Qbits QShift lut4 q0Row t4 x +
                  fastHalfT2Ultra QbitsS QShiftS lut23P q2SymRow t26 x +
                  fastHalfT4Ultra QbitsS QShiftS t4CanonP lut42P q4SymRow t4 x + s6x := by
              change halfSym8 (fun m => (evalBlock b0 m + evalBlock b2 m + evalBlockList bs4 m) + evalBlockList bs6 m) x = _
              rw [halfSym8_add, halfSym8_add, halfSym8_add]
              rw [fastHalfT0_eq Qbits QShift lut4 q0Rows q0Row hq0_len hq0_fn hinv0 t4 ht4 x,
                  fastHalfT2_eq Qbits QShift lut23 q2Rows q2Row hq2_len hq2_fn hinv2 hskip2 tbl2_3 rfl x,
                  fastHalfT2Ultra_eq Qbits QShift QbitsS QShiftS lut23 lut23P act23Swap q2Row q2SymRow
                    tbl2_3 rfl t26 ht26 hlut23P hlut23_lt hswap23 hact23_lt hq2_sym hq2Sym_eq x,
                  fastHalfT4_eq Qbits QShift rootMask4 blockOfRoot4 lut42 q4Rows q4Row canon4Active
                    hrm4_uniq hq4_len hq4_fn hinv4 hact4_nd hact4_sub hact4_zero tbl4_2 rfl x,
                  fastHalfT4Ultra_eq Qbits QShift QbitsS QShiftS canon4Active blockOfRoot4 lut42
                    q4Row q4SymRow t4CanonP lut42P aut4Fn act42Fn tbl4_2 rfl t4 ht4
                    hlut42P hlut42_lt hcanon_inact hcanon_act haut4_mem hact42_eq hact42_lt hq4_sym hq4Sym_eq x,
                  fastHalfT6_sound Qbits QShift nAct nRoot6 rootMask6 rootMask6Fn perm6Fn aut6 aut6Fn
                    q6Rows q6Row hrm6_sz hrm6_fn hperm6 haut6_fn haut6_nd haut6_sub haut6_fix haut6_disj
                    hq6_len hq6_fn t26 ht26 x wx s6x h6x]
            rw [sym8_eq_halfSym8_add_comp F g_c, hhalf g_c witsG s6G h6G, hhalf (complement8 g_c) witsC s6C h6C]
            exact hineq
      · exact ih hchk g_c htl
    · cases hchk

end C89bRamseyK5
end
