module

public import RamseyK5.UltraEval


@[expose] public section

namespace C89bRamseyK5


def perm6At (p i : Nat) : Nat := (p >>> (i * 6)) &&& 63

def sumCosetRaw6 (QbitsA maskA j : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (p, rAp) :: rest =>
    ((rAp >>> (perm6At p j * QbitsA)) &&& maskA) + sumCosetRaw6 QbitsA maskA j rest

private theorem sumCosetRaw6_eq (QbitsA QShiftA j : Nat) (rowA : Nat → Nat) (i : Nat) (ps : List Nat) :
    ((sumCosetRaw6 QbitsA ((1 <<< QbitsA) - 1) j (ps.map fun p => (p, rowA (perm6At p i))) : Nat) : Int) -
      ((ps.length * QShiftA : Nat) : Int) =
    sumListInt ps (fun p => fastRowCell QbitsA QShiftA (rowA (perm6At p i)) (perm6At p j)) := by
  induction ps with
  | nil => simp [sumCosetRaw6, sumListInt]
  | cons p rest ih =>
    simp only [List.map_cons, sumCosetRaw6, List.length_cons, sumListInt]
    have hmul : ((rest.length + 1) * QShiftA : Nat) = QShiftA + rest.length * QShiftA := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul]
    simp only [Int.natCast_add]
    have hhead : fastRowCell QbitsA QShiftA (rowA (perm6At p i)) (perm6At p j) =
        (((rowA (perm6At p i) >>> (perm6At p j * QbitsA)) &&& ((1 <<< QbitsA) - 1) : Nat) : Int) - (QShiftA : Int) := rfl
    rw [hhead]; omega

def checkSymStepList6Cols (QbitsA QShiftA QbitsB QShiftB maskA maskB nCos : Nat)
    (rowPairs : List (Nat × Nat)) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, j, rB =>
    let bRaw := rB &&& maskB
    let aSum := sumCosetRaw6 QbitsA maskA j rowPairs
    if bRaw + nCos * QShiftA == aSum + QShiftB then
      checkSymStepList6Cols QbitsA QShiftA QbitsB QShiftB maskA maskB nCos rowPairs
        fuel (j + 1) (rB >>> QbitsB)
    else false

def checkSymStepList6Rows (QbitsA QShiftA QbitsB QShiftB maskA maskB : Nat)
    (ps : List Nat) (rowA rowB : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    let rowPairs := ps.map fun p => (p, rowA (perm6At p i))
    if checkSymStepList6Cols QbitsA QShiftA QbitsB QShiftB maskA maskB ps.length rowPairs 64 0 (rowB i) then
      checkSymStepList6Rows QbitsA QShiftA QbitsB QShiftB maskA maskB ps rowA rowB fuel (i + 1)
    else false

def checkSymStepList6 (QbitsA QShiftA QbitsB QShiftB : Nat)
    (ps : List Nat) (rowA rowB : Nat → Nat) : Bool :=
  checkSymStepList6Rows QbitsA QShiftA QbitsB QShiftB
    ((1 <<< QbitsA) - 1) ((1 <<< QbitsB) - 1) ps rowA rowB 64 0

private theorem cellRaw_shiftRight6 (Qbits row j : Nat) :
    cellRaw Qbits (row >>> Qbits) j = cellRaw Qbits row (j + 1) := by
  unfold cellRaw
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have h : Qbits + j * Qbits = (j + 1) * Qbits := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [h]

private theorem checkSymStepList6Cols_sound (QbitsA QShiftA QbitsB QShiftB : Nat)
    (ps : List Nat) (rowA : Nat → Nat) (i : Nat) :
    ∀ fuel j rB,
      checkSymStepList6Cols QbitsA QShiftA QbitsB QShiftB
        ((1 <<< QbitsA) - 1) ((1 <<< QbitsB) - 1) ps.length
        (ps.map fun p => (p, rowA (perm6At p i))) fuel j rB = true →
      ∀ off, off < fuel →
        fastRowCell QbitsB QShiftB rB off =
          sumListInt ps (fun p => fastRowCell QbitsA QShiftA (rowA (perm6At p i)) (perm6At p (j + off)))
  | 0, _, _, _, _, hoff => by omega
  | fuel + 1, j, rB, h, off, hoff => by
    unfold checkSymStepList6Cols at h
    dsimp only at h
    split at h
    · rename_i heq
      cases off with
      | zero =>
        have hnat := beq_iff_eq.mp heq
        simp only [Nat.add_zero]
        rw [← sumCosetRaw6_eq QbitsA QShiftA j rowA i ps]
        simp only [fastRowCell_eq_cellRaw, cellRaw]
        have h0 : rB >>> (0 * QbitsB) = rB := by simp
        rw [h0]
        omega
      | succ off' =>
        have ih := checkSymStepList6Cols_sound QbitsA QShiftA QbitsB QShiftB ps rowA i
          fuel (j + 1) (rB >>> QbitsB) h off' (by omega)
        simp only [fastRowCell_eq_cellRaw, cellRaw_shiftRight6] at ih ⊢
        have hidx : j + 1 + off' = j + (off' + 1) := by omega
        rw [hidx] at ih
        exact ih
    · cases h

private theorem checkSymStepList6Rows_sound (QbitsA QShiftA QbitsB QShiftB : Nat)
    (ps : List Nat) (rowA rowB : Nat → Nat) :
    ∀ fuel i,
      checkSymStepList6Rows QbitsA QShiftA QbitsB QShiftB
        ((1 <<< QbitsA) - 1) ((1 <<< QbitsB) - 1) ps rowA rowB fuel i = true →
      ∀ off, off < fuel → ∀ j, j < 64 →
        fastRowCell QbitsB QShiftB (rowB (i + off)) j =
          sumListInt ps (fun p => fastRowCell QbitsA QShiftA (rowA (perm6At p (i + off))) (perm6At p j))
  | 0, _, _, _, hoff => by omega
  | fuel + 1, i, h, off, hoff => by
    unfold checkSymStepList6Rows at h
    dsimp only at h
    split at h
    · rename_i hrow
      cases off with
      | zero =>
        intro j hj
        have h1 := checkSymStepList6Cols_sound QbitsA QShiftA QbitsB QShiftB ps rowA i 64 0 (rowB i) hrow j hj
        simpa using h1
      | succ off' =>
        have ih := checkSymStepList6Rows_sound QbitsA QShiftA QbitsB QShiftB ps rowA rowB
          fuel (i + 1) h off' (by omega)
        have hidx : i + 1 + off' = i + (off' + 1) := by omega
        rw [hidx] at ih; exact ih
    · cases h

theorem checkSymStepList6_sound (QbitsA QShiftA QbitsB QShiftB : Nat)
    (ps : List Nat) (rowA rowB : Nat → Nat)
    (h : checkSymStepList6 QbitsA QShiftA QbitsB QShiftB ps rowA rowB = true) :
    ∀ i, i < 64 → ∀ j, j < 64 →
      fastRowCell QbitsB QShiftB (rowB i) j =
        sumListInt ps (fun p => fastRowCell QbitsA QShiftA (rowA (perm6At p i)) (perm6At p j)) := by
  intro i hi j hj
  have := checkSymStepList6Rows_sound QbitsA QShiftA QbitsB QShiftB ps rowA rowB 64 0 h i hi j hj
  simpa using this


def bit6 (n k : Nat) : Nat := (n / (2 ^ k)) % 2

def permNbhd6 (ρ : List Nat) (nb : Nat) : Nat :=
  bit6 nb (ρ.getD 0 0) + 2 * bit6 nb (ρ.getD 1 0) + 4 * bit6 nb (ρ.getD 2 0) +
  8 * bit6 nb (ρ.getD 3 0) + 16 * bit6 nb (ρ.getD 4 0) + 32 * bit6 nb (ρ.getD 5 0)

theorem nbhdMask6_lt_64 (g v0 v1 v2 v3 v4 v5 u : Nat) :
    nbhdMask6 g v0 v1 v2 v3 v4 v5 u < 64 := by
  unfold nbhdMask6
  have h0 : (if hasEdge g v0 u then 1 else 0) ≤ 1 := by split <;> omega
  have h1 : (if hasEdge g v1 u then 2 else 0) ≤ 2 := by split <;> omega
  have h2 : (if hasEdge g v2 u then 4 else 0) ≤ 4 := by split <;> omega
  have h3 : (if hasEdge g v3 u then 8 else 0) ≤ 8 := by split <;> omega
  have h4 : (if hasEdge g v4 u then 16 else 0) ≤ 16 := by split <;> omega
  have h5 : (if hasEdge g v5 u then 32 else 0) ≤ 32 := by split <;> omega
  omega

theorem permNbhd6_lt_64 (ρ : List Nat) (nb : Nat) : permNbhd6 ρ nb < 64 := by
  unfold permNbhd6 bit6
  have h0 : nb / 2 ^ ρ.getD 0 0 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h1 : nb / 2 ^ ρ.getD 1 0 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h2 : nb / 2 ^ ρ.getD 2 0 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : nb / 2 ^ ρ.getD 3 0 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h4 : nb / 2 ^ ρ.getD 4 0 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h5 : nb / 2 ^ ρ.getD 5 0 % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

private theorem bit6_nbhdMask6 (g : Nat) (S : List Nat) (u k : Nat) (hk : k < 6) :
    bit6 (nbhdMask6 g (S.getD 0 0) (S.getD 1 0) (S.getD 2 0) (S.getD 3 0) (S.getD 4 0) (S.getD 5 0) u) k =
      if hasEdge g (S.getD k 0) u then 1 else 0 := by
  have hmod2 : ∀ b y : Nat, b < 2 → (b + 2 * y) % 2 = b := fun b y hb => by omega
  have hdiv2 : ∀ b y : Nat, b < 2 → (b + 2 * y) / 2 = y := fun b y hb => by omega
  have hconv : ∀ (b : Bool) (c : Nat), (if b then c else 0) = c * (if b then 1 else 0) := by
    intro b c; cases b <;> simp
  have hlt2 : ∀ (b : Bool), (if b then 1 else 0) < 2 := by intro b; cases b <;> decide
  let b0 := if hasEdge g (S.getD 0 0) u then 1 else 0
  let b1 := if hasEdge g (S.getD 1 0) u then 1 else 0
  let b2 := if hasEdge g (S.getD 2 0) u then 1 else 0
  let b3 := if hasEdge g (S.getD 3 0) u then 1 else 0
  let b4 := if hasEdge g (S.getD 4 0) u then 1 else 0
  let b5 := if hasEdge g (S.getD 5 0) u then 1 else 0
  have hb0 : b0 < 2 := hlt2 _; have hb1 : b1 < 2 := hlt2 _; have hb2 : b2 < 2 := hlt2 _
  have hb3 : b3 < 2 := hlt2 _; have hb4 : b4 < 2 := hlt2 _; have hb5 : b5 < 2 := hlt2 _
  let m5 := b5
  let m4 := b4 + 2 * m5
  let m3 := b3 + 2 * m4
  let m2 := b2 + 2 * m3
  let m1 := b1 + 2 * m2
  let m0 := b0 + 2 * m1
  have hm_eq : nbhdMask6 g (S.getD 0 0) (S.getD 1 0) (S.getD 2 0) (S.getD 3 0) (S.getD 4 0) (S.getD 5 0) u = m0 := by
    unfold nbhdMask6
    simp only [hconv _ 2, hconv _ 4, hconv _ 8, hconv _ 16, hconv _ 32]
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

theorem nbhdMask6_applyPerm6 (g : Nat) (S0 ρ : List Nat) (u : Nat) (hρ : ρ ∈ allPerms6) :
    let θ := applyPermList S0 ρ
    nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) u =
      permNbhd6 ρ (nbhdMask6 g (S0.getD 0 0) (S0.getD 1 0) (S0.getD 2 0) (S0.getD 3 0) (S0.getD 4 0) (S0.getD 5 0) u) := by
  have hnd05 : ([0, 1, 2, 3, 4, 5] : List Nat).Nodup := by decide
  obtain ⟨hρ_len, _, hρ_sub⟩ := (injFrom_mem_iff 6 hnd05 ρ).mp hρ
  have hlt (k : Nat) (hk : k < 6) : ρ.getD k 0 < 6 := by
    rw [list_getD_eq_getElem ρ k (by omega)]
    have := hρ_sub (ρ[k]'(by omega)) (List.getElem_mem (by omega))
    simp at this; omega
  have hget (k : Nat) (hk : k < 6) : (applyPermList S0 ρ).getD k 0 = S0.getD (ρ.getD k 0) 0 := by
    have hk1 : k < (applyPermList S0 ρ).length := by simp [applyPermList, hρ_len, hk]
    rw [list_getD_eq_getElem _ k hk1]; simp only [applyPermList, List.getElem_map]
    rw [← list_getD_eq_getElem ρ k (by omega) 0]
  dsimp only
  unfold permNbhd6
  rw [bit6_nbhdMask6 g S0 u _ (hlt 0 (by omega)),
      bit6_nbhdMask6 g S0 u _ (hlt 1 (by omega)),
      bit6_nbhdMask6 g S0 u _ (hlt 2 (by omega)),
      bit6_nbhdMask6 g S0 u _ (hlt 3 (by omega)),
      bit6_nbhdMask6 g S0 u _ (hlt 4 (by omega)),
      bit6_nbhdMask6 g S0 u _ (hlt 5 (by omega)),
      hget 0 (by omega), hget 1 (by omega), hget 2 (by omega),
      hget 3 (by omega), hget 4 (by omega), hget 5 (by omega)]
  unfold nbhdMask6
  have hconv : ∀ (b : Bool) (c : Nat), (if b then c else 0) = c * (if b then 1 else 0) := by
    intro b c; cases b <;> simp
  simp only [hconv _ 2, hconv _ 4, hconv _ 8, hconv _ 16, hconv _ 32]

def fastHalfT6AuxUltra (Qbits6 QShift6 nAct nRoot6 : Nat)
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (q6SymRow : Nat → Nat → Nat) (g : Nat) :
    List (Nat × Nat × List Nat) → List Nat → Int → Option Int
  | [], [], acc => some acc
  | (u, v, S) :: rest, w :: ws, acc =>
    let τ := w / 720
    let pidx := w % 720
    if τ < nRoot6 && pidx < 720 then
      let π0 := perm6Fn pidx
      if relabel6 (maskOf6 g S) π0 == rootMask6Fn τ then
        let term : Int :=
          if τ < nAct then
            let S0 := applyPermList S π0
            let nu := nbhdMask6 g (S0.getD 0 0) (S0.getD 1 0) (S0.getD 2 0) (S0.getD 3 0) (S0.getD 4 0) (S0.getD 5 0) u
            let nv := nbhdMask6 g (S0.getD 0 0) (S0.getD 1 0) (S0.getD 2 0) (S0.getD 3 0) (S0.getD 4 0) (S0.getD 5 0) v
            2 * fastRowCell Qbits6 QShift6 (q6SymRow τ nu) nv
          else 0
        fastHalfT6AuxUltra Qbits6 QShift6 nAct nRoot6 rootMask6Fn perm6Fn q6SymRow g rest ws (acc + term)
      else none
    else none
  | _, _, _ => none

theorem fastHalfT6AuxUltra_eq (Qbits QShift Qbits6 QShift6 nAct nRoot6 : Nat)
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (aut6Fn : Nat → List (List Nat))
    (q6Row q6SymRow : Nat → Nat → Nat)
    (haut6_sub_fn : ∀ τ, τ < nAct → ∀ ρ ∈ aut6Fn τ, ρ ∈ allPerms6)
    (hq6_sym : ∀ τ, τ < nAct → ∀ i, i < 64 → ∀ j, j < 64 →
      fastRowCell Qbits QShift (q6Row τ i) j = fastRowCell Qbits QShift (q6Row τ j) i)
    (hq6Sym_eq : ∀ τ, τ < nAct → ∀ i, i < 64 → ∀ j, j < 64 →
      fastRowCell Qbits6 QShift6 (q6SymRow τ i) j =
        sumListInt (aut6Fn τ) (fun ρ =>
          fastRowCell Qbits QShift (q6Row τ (permNbhd6 ρ i)) (permNbhd6 ρ j)))
    (g : Nat) :
    ∀ t26 wits acc val,
      fastHalfT6AuxUltra Qbits6 QShift6 nAct nRoot6 rootMask6Fn perm6Fn q6SymRow g t26 wits acc = some val →
      fastHalfT6Aux Qbits QShift nAct nRoot6 rootMask6Fn perm6Fn aut6Fn q6Row g t26 wits acc = some val
  | [], [], acc, val, h => h
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | (u, v, S) :: rest, w :: ws, acc, val, h => by
    unfold fastHalfT6AuxUltra at h
    unfold fastHalfT6Aux
    dsimp only at h ⊢
    split at h
    · rename_i hcond
      simp only [hcond, ↓reduceIte]
      split at h
      · rename_i hrel
        simp only [hrel, ↓reduceIte]
        have hterm :
            (if w / 720 < nAct then
              let S0 := applyPermList S (perm6Fn (w % 720))
              let nu := nbhdMask6 g (S0.getD 0 0) (S0.getD 1 0) (S0.getD 2 0) (S0.getD 3 0) (S0.getD 4 0) (S0.getD 5 0) u
              let nv := nbhdMask6 g (S0.getD 0 0) (S0.getD 1 0) (S0.getD 2 0) (S0.getD 3 0) (S0.getD 4 0) (S0.getD 5 0) v
              2 * fastRowCell Qbits6 QShift6 (q6SymRow (w / 720) nu) nv
             else 0) =
            (if w / 720 < nAct then
              let S0 := applyPermList S (perm6Fn (w % 720))
              sumListInt (aut6Fn (w / 720)) (fun ρ =>
                let θ := applyPermList S0 ρ
                let nu := nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) u
                let nv := nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) v
                fastRowCell Qbits QShift (q6Row (w / 720) nu) nv + fastRowCell Qbits QShift (q6Row (w / 720) nv) nu)
             else 0) := by
          by_cases hact : w / 720 < nAct
          · simp only [hact, ↓reduceIte]
            let S0 := applyPermList S (perm6Fn (w % 720))
            let nu := nbhdMask6 g (S0.getD 0 0) (S0.getD 1 0) (S0.getD 2 0) (S0.getD 3 0) (S0.getD 4 0) (S0.getD 5 0) u
            let nv := nbhdMask6 g (S0.getD 0 0) (S0.getD 1 0) (S0.getD 2 0) (S0.getD 3 0) (S0.getD 4 0) (S0.getD 5 0) v
            have hnu : nu < 64 := nbhdMask6_lt_64 g _ _ _ _ _ _ u
            have hnv : nv < 64 := nbhdMask6_lt_64 g _ _ _ _ _ _ v
            rw [hq6Sym_eq (w / 720) hact nu hnu nv hnv]
            have hpull2 : ∀ xs (F : List Nat → Int),
                2 * sumListInt xs F = sumListInt xs (fun ρ => F ρ + F ρ) := by
              intro xs F
              induction xs with
              | nil => simp [sumListInt]
              | cons hd tl ih => simp only [sumListInt]; omega
            rw [hpull2]
            apply sumListInt_congr
            intro ρ hρ
            have hρ6 := haut6_sub_fn (w / 720) hact ρ hρ
            rw [nbhdMask6_applyPerm6 g S0 ρ u hρ6, nbhdMask6_applyPerm6 g S0 ρ v hρ6]
            rw [hq6_sym (w / 720) hact _ (permNbhd6_lt_64 ρ nv) _ (permNbhd6_lt_64 ρ nu)]
          · simp only [hact, ↓reduceIte]
        rw [hterm] at h
        exact fastHalfT6AuxUltra_eq Qbits QShift Qbits6 QShift6 nAct nRoot6 rootMask6Fn perm6Fn aut6Fn
          q6Row q6SymRow haut6_sub_fn hq6_sym hq6Sym_eq g rest ws _ val h
      · cases h
    · cases h


def checkOneGraphUltra6 (Qbits QShift QbitsS QShiftS Qbits6 QShift6 nAct nRoot6 target scale : Nat)
    (lut4 : Nat → Nat) (t4CanonP lut23P lut42P : Nat)
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (q0Row q2SymRow : Nat → Nat) (q4SymRow q6SymRow : Nat → Nat → Nat)
    (t4 : List (List Nat × List Nat))
    (t26 : List (Nat × Nat × List Nat))
    (g : Nat) (witsG witsC : List Nat) : Bool :=
  match fastHalfT6AuxUltra Qbits6 QShift6 nAct nRoot6 rootMask6Fn perm6Fn q6SymRow g t26 witsG 0,
        fastHalfT6AuxUltra Qbits6 QShift6 nAct nRoot6 rootMask6Fn perm6Fn q6SymRow (complement8 g) t26 witsC 0 with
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

def checkGraphShardUltra6 (Qbits QShift QbitsS QShiftS Qbits6 QShift6 nAct nRoot6 target scale : Nat)
    (lut4 : Nat → Nat) (t4CanonP lut23P lut42P : Nat)
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (q0Row q2SymRow : Nat → Nat) (q4SymRow q6SymRow : Nat → Nat → Nat)
    (t4 : List (List Nat × List Nat))
    (t26 : List (Nat × Nat × List Nat)) :
    List (Nat × List Nat × List Nat) → Bool
  | [] => true
  | (g, witsG, witsC) :: rest =>
    if checkOneGraphUltra6 Qbits QShift QbitsS QShiftS Qbits6 QShift6 nAct nRoot6 target scale
         lut4 t4CanonP lut23P lut42P rootMask6Fn perm6Fn q0Row q2SymRow q4SymRow q6SymRow t4 t26 g witsG witsC then
      checkGraphShardUltra6 Qbits QShift QbitsS QShiftS Qbits6 QShift6 nAct nRoot6 target scale
        lut4 t4CanonP lut23P lut42P rootMask6Fn perm6Fn q0Row q2SymRow q4SymRow q6SymRow t4 t26 rest
    else false

theorem checkGraphShardUltra6_sound (Qbits QShift QbitsS QShiftS Qbits6 QShift6 nAct nRoot6 target scale : Nat)
    (lut4 lut23 lut42 blockOfRoot4 : Nat → Nat)
    (rootMask4 : Array Nat) (canon4Active : Nat → List (List Nat))
    (rootMask6 : Array Nat) (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (aut6 : Array (List (List Nat))) (aut6Fn : Nat → List (List Nat))
    (q0Rows q2Rows : List Nat) (q4Rows q6Rows : Array (List Nat))
    (q0Row q2Row q2SymRow : Nat → Nat) (q4Row q4SymRow q6Row q6SymRow : Nat → Nat → Nat)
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
    (haut6_sub_fn : ∀ τ, τ < nAct → ∀ ρ ∈ aut6Fn τ, ρ ∈ allPerms6)
    (hq6_sym : ∀ τ, τ < nAct → ∀ i, i < 64 → ∀ j, j < 64 →
      fastRowCell Qbits QShift (q6Row τ i) j = fastRowCell Qbits QShift (q6Row τ j) i)
    (hq6Sym_eq : ∀ τ, τ < nAct → ∀ i, i < 64 → ∀ j, j < 64 →
      fastRowCell Qbits6 QShift6 (q6SymRow τ i) j =
        sumListInt (aut6Fn τ) (fun ρ =>
          fastRowCell Qbits QShift (q6Row τ (permNbhd6 ρ i)) (permNbhd6 ρ j)))
    (shard : List (Nat × List Nat × List Nat))
    (hchk : checkGraphShardUltra6 Qbits QShift QbitsS QShiftS Qbits6 QShift6 nAct nRoot6 target scale
      lut4 t4CanonP lut23P lut42P rootMask6Fn perm6Fn q0Row q2SymRow q4SymRow q6SymRow t4 t26 shard = true) :
    let b0 : FlagBlock := ⟨0, 11, lut4, packedMatToArray Qbits QShift 11 q0Rows⟩
    let b2 : FlagBlock := ⟨2, 120, lut23, packedMatToArray Qbits QShift 120 q2Rows⟩
    let bs4 := (List.range 7).map fun τ =>
      mkBlock4 (rootMask4.getD τ 0) lut42 (packedMatToArray Qbits QShift 272 (q4Rows.getD τ []))
    let bs6 := (List.range nAct).map fun τ =>
      mkBlock6 (rootMask6.getD τ 0) (packedMatToArray Qbits QShift 64 (q6Rows.getD τ []))
    let F : Nat → Int := fun g => evalBlock b0 g + evalBlock b2 g + evalBlockList bs4 g + evalBlockList bs6 g
    ∀ g_c ∈ shard.map Prod.fst,
      (target : Int) + sym8 F g_c ≤ (scale : Int) * (monoCliques5Mask8 g_c : Int) := by
  have hchk_orig : checkGraphShardUltra Qbits QShift QbitsS QShiftS nAct nRoot6 target scale
      lut4 t4CanonP lut23P lut42P rootMask6Fn perm6Fn aut6Fn q0Row q2SymRow q4SymRow q6Row t4 t26 shard = true := by
    induction shard with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨g, witsG, witsC⟩
      unfold checkGraphShardUltra6 at hchk
      unfold checkGraphShardUltra
      split at hchk
      · rename_i hone
        have hone' : checkOneGraphUltra Qbits QShift QbitsS QShiftS nAct nRoot6 target scale
            lut4 t4CanonP lut23P lut42P rootMask6Fn perm6Fn aut6Fn q0Row q2SymRow q4SymRow q6Row t4 t26 g witsG witsC = true := by
          unfold checkOneGraphUltra6 at hone
          unfold checkOneGraphUltra
          cases h6G : fastHalfT6AuxUltra Qbits6 QShift6 nAct nRoot6 rootMask6Fn perm6Fn q6SymRow g t26 witsG 0 with
          | none => rw [h6G] at hone; cases hone
          | some s6G =>
            cases h6C : fastHalfT6AuxUltra Qbits6 QShift6 nAct nRoot6 rootMask6Fn perm6Fn q6SymRow (complement8 g) t26 witsC 0 with
            | none => rw [h6G, h6C] at hone; cases hone
            | some s6C =>
              rw [h6G, h6C] at hone
              have h6G' := fastHalfT6AuxUltra_eq Qbits QShift Qbits6 QShift6 nAct nRoot6
                rootMask6Fn perm6Fn aut6Fn q6Row q6SymRow haut6_sub_fn hq6_sym hq6Sym_eq g t26 witsG 0 s6G h6G
              have h6C' := fastHalfT6AuxUltra_eq Qbits QShift Qbits6 QShift6 nAct nRoot6
                rootMask6Fn perm6Fn aut6Fn q6Row q6SymRow haut6_sub_fn hq6_sym hq6Sym_eq (complement8 g) t26 witsC 0 s6C h6C
              rw [h6G', h6C']
              exact hone
        rw [hone']; exact ih hchk
      · cases hchk
  exact checkGraphShardUltra_sound Qbits QShift QbitsS QShiftS nAct nRoot6 target scale
    lut4 lut23 lut42 blockOfRoot4 rootMask4 canon4Active rootMask6 rootMask6Fn perm6Fn aut6 aut6Fn
    q0Rows q2Rows q4Rows q6Rows q0Row q2Row q2SymRow q4Row q4SymRow q6Row
    t4CanonP lut23P lut42P act23Swap aut4Fn act42Fn t4 t26 ht4 ht26
    hq0_len hq0_fn hinv0 hq2_len hq2_fn hinv2 hskip2 hlut23P hlut23_lt hswap23 hact23_lt hq2_sym hq2Sym_eq
    hrm4_uniq hq4_len hq4_fn hinv4 hact4_nd hact4_sub hact4_zero hlut42P hlut42_lt hcanon_inact hcanon_act
    haut4_mem hact42_eq hact42_lt hq4_sym hq4Sym_eq hrm6_sz hrm6_fn hperm6 haut6_fn haut6_nd haut6_sub
    haut6_fix haut6_disj hq6_len hq6_fn shard hchk_orig

end C89bRamseyK5
end
