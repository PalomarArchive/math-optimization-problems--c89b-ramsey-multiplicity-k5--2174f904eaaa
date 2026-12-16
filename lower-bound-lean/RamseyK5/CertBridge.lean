module

public import RamseyK5.PackedQ


@[expose] public section

namespace C89bRamseyK5


def unpackP3 (p i : Nat) : Nat :=
  (p >>> (3 * i)) &&& 7

def checkPermInv (k pFwd pInv : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let y := unpackP3 pFwd i
    let z := unpackP3 pInv i
    if y < k && z < k && unpackP3 pInv y == i && unpackP3 pFwd z == i then
      checkPermInv k pFwd pInv i
    else false

def checkEdgesJ (g1 g2 pFwd : Nat) (sw : Bool) (j : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    if hasEdge g2 i j == Bool.xor sw (hasEdge g1 (unpackP3 pFwd i) (unpackP3 pFwd j)) then
      checkEdgesJ g1 g2 pFwd sw j i
    else false

def checkEdgesAll (g1 g2 pFwd : Nat) (sw : Bool) : Nat → Bool
  | 0 => true
  | j + 1 =>
    if checkEdgesJ g1 g2 pFwd sw j j then
      checkEdgesAll g1 g2 pFwd sw j
    else false

def checkIsoPacked (k g1 g2 pFwd pInv : Nat) (sw : Bool) : Bool :=
  checkPermInv k pFwd pInv k && checkEdgesAll g1 g2 pFwd sw k

private theorem checkPermInv_sound (k pFwd pInv m : Nat)
    (h : checkPermInv k pFwd pInv m = true) :
    ∀ i, i < m →
      unpackP3 pFwd i < k ∧ unpackP3 pInv i < k ∧
      unpackP3 pInv (unpackP3 pFwd i) = i ∧ unpackP3 pFwd (unpackP3 pInv i) = i := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    unfold checkPermInv at h
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      intro i hi
      by_cases him : i < m
      · exact ih h i him
      · have heq : i = m := by omega
        subst heq
        exact ⟨hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2⟩
    · cases h

private theorem checkEdgesJ_sound (g1 g2 pFwd : Nat) (sw : Bool) (j m : Nat)
    (h : checkEdgesJ g1 g2 pFwd sw j m = true) :
    ∀ i, i < m → hasEdge g2 i j = Bool.xor sw (hasEdge g1 (unpackP3 pFwd i) (unpackP3 pFwd j)) := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    unfold checkEdgesJ at h
    split at h
    · rename_i hcond
      intro i hi
      by_cases him : i < m
      · exact ih h i him
      · have heq : i = m := by omega
        subst heq; exact beq_iff_eq.mp hcond
    · cases h

private theorem checkEdgesAll_sound (g1 g2 pFwd : Nat) (sw : Bool) (m : Nat)
    (h : checkEdgesAll g1 g2 pFwd sw m = true) :
    ∀ i j, i < j → j < m →
      hasEdge g2 i j = Bool.xor sw (hasEdge g1 (unpackP3 pFwd i) (unpackP3 pFwd j)) := by
  induction m with
  | zero => intro i j _ hj; omega
  | succ m ih =>
    unfold checkEdgesAll at h
    split at h
    · rename_i hrow
      intro i j hij hj
      by_cases hjm : j < m
      · exact ih h i j hij hjm
      · have heq : j = m := by omega
        subst heq; exact checkEdgesJ_sound g1 g2 pFwd sw j j hrow i hij
    · cases h

theorem checkIsoPacked_sound {k g1 g2 pFwd pInv : Nat} {sw : Bool}
    (h : checkIsoPacked k g1 g2 pFwd pInv sw = true) :
    GraphIso k g1 g2 := by
  unfold checkIsoPacked at h
  simp only [Bool.and_eq_true] at h
  have hp := checkPermInv_sound k pFwd pInv k h.1
  have he := checkEdgesAll_sound g1 g2 pFwd sw k h.2
  refine ⟨fun i => ⟨unpackP3 pFwd i.val, (hp i.val i.isLt).1⟩,
          fun i => ⟨unpackP3 pInv i.val, (hp i.val i.isLt).2.1⟩, sw, ?_, ?_, ?_⟩
  · intro i; exact Fin.ext (hp i.val i.isLt).2.2.1
  · intro i; exact Fin.ext (hp i.val i.isLt).2.2.2
  · intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hlt : i.val < j.val
    · exact he i.val j.val hlt j.isLt
    · have hgt : j.val < i.val := by omega
      rw [hasEdge_comm g2 i.val j.val, hasEdge_comm g1 (unpackP3 pFwd i.val) (unpackP3 pFwd j.val)]
      exact he j.val i.val hgt i.isLt

def checkOneExtWit (k g_c mask w : Nat) (nextLen : Nat) (nextAt : Nat → Nat) : Bool :=
  let sw := (w &&& 1) == 1
  let pFwd := (w >>> 1) &&& 16777215
  let pInv := (w >>> 25) &&& 16777215
  let idx := w >>> 49
  idx < nextLen && checkIsoPacked (k + 1) (extendGraph k g_c mask) (nextAt idx) pFwd pInv sw

def checkMasksAux (k g_c nextLen : Nat) (nextAt : Nat → Nat) : Nat → List Nat → Bool
  | _, [] => true
  | mask, w :: ws =>
    if checkOneExtWit k g_c mask w nextLen nextAt then
      checkMasksAux k g_c nextLen nextAt (mask + 1) ws
    else false

def checkExtForGraph (k g_c nextLen : Nat) (nextAt : Nat → Nat) (wits : List Nat) : Bool :=
  (wits.length == 2 ^ k) && checkMasksAux k g_c nextLen nextAt 0 wits

def checkExtShard (k nextLen : Nat) (nextAt : Nat → Nat) : List (Nat × List Nat) → Bool
  | [] => true
  | (g_c, wits) :: rest =>
    if checkExtForGraph k g_c nextLen nextAt wits then
      checkExtShard k nextLen nextAt rest
    else false

private theorem checkMasksAux_sound (k g_c nextLen : Nat) (nextAt : Nat → Nat)
    (next : List Nat) (hnext : ∀ idx, idx < nextLen → nextAt idx ∈ next)
    (base : Nat) (wits : List Nat)
    (h : checkMasksAux k g_c nextLen nextAt base wits = true) :
    ∀ offset, offset < wits.length →
      ∃ g_n ∈ next, GraphIso (k + 1) (extendGraph k g_c (base + offset)) g_n := by
  induction wits generalizing base with
  | nil => intro off hoff; simp at hoff
  | cons w ws ih =>
    unfold checkMasksAux at h
    split at h
    · rename_i hw
      intro off hoff
      cases off with
      | zero =>
        unfold checkOneExtWit at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact ⟨nextAt (w >>> 49), hnext _ hw.1, checkIsoPacked_sound hw.2⟩
      | succ off' =>
        have h1 := ih (base + 1) h off' (by simp at hoff; omega)
        have hidx : base + (off' + 1) = base + 1 + off' := by omega
        rw [hidx]; exact h1
    · cases h

theorem checkExtShard_sound (k nextLen : Nat) (nextAt : Nat → Nat) (next : List Nat)
    (hnext : ∀ idx, idx < nextLen → nextAt idx ∈ next)
    (shard : List (Nat × List Nat))
    (h : checkExtShard k nextLen nextAt shard = true) :
    ∀ g_c ∈ shard.map Prod.fst, ∀ mask, mask < 2 ^ k →
      ∃ g_n ∈ next, GraphIso (k + 1) (extendGraph k g_c mask) g_n := by
  induction shard with
  | nil => intro g hg; simp at hg
  | cons hd tl ih =>
    rcases hd with ⟨g_c, wits⟩
    unfold checkExtShard at h
    split at h
    · rename_i hhd
      intro g hg mask hmask
      simp only [List.map_cons, List.mem_cons] at hg
      rcases hg with rfl | htl
      · unfold checkExtForGraph at hhd
        simp only [Bool.and_eq_true, beq_iff_eq] at hhd
        have := checkMasksAux_sound k g nextLen nextAt next hnext 0 wits hhd.2 mask (by omega)
        simpa using this
      · exact ih h g htl mask hmask
    · cases h

def checkListFnAux (f : Nat → Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: xs => if f i == x then checkListFnAux f (i + 1) xs else false

theorem checkListFnAux_sound (f : Nat → Nat) (xs : List Nat) (base : Nat)
    (h : checkListFnAux f base xs = true) :
    ∀ k, k < xs.length → f (base + k) ∈ xs := by
  induction xs generalizing base with
  | nil => intro k hk; simp at hk
  | cons x rest ih =>
    unfold checkListFnAux at h
    split at h
    · rename_i hx
      intro k hk
      cases k with
      | zero => simp [beq_iff_eq.mp hx]
      | succ k' =>
        have h1 := ih (base + 1) h k' (by simp at hk; omega)
        have hidx : base + (k' + 1) = base + 1 + k' := by omega
        rw [hidx]; exact List.mem_cons_of_mem x h1
    · cases h

theorem checkListFn_mem (f : Nat → Nat) (xs : List Nat)
    (h : checkListFnAux f 0 xs = true) :
    ∀ idx, idx < xs.length → f idx ∈ xs := by
  intro idx hidx
  have := checkListFnAux_sound f xs 0 h idx hidx
  simpa using this


def tbl4 : List (List Nat × List Nat) :=
  (sublistsInc 4 (List.range 8)).map fun s => (s, eraseList (List.range 8) s)

def tbl4_2 : List (List Nat × List (List Nat × List Nat)) :=
  (sublistsInc 4 (List.range 8)).map fun s =>
    let rem4 := eraseList (List.range 8) s
    (s, (sublistsInc 2 rem4).map fun a => (a, eraseList rem4 a))

def tbl2_3 : List (List Nat × List (List Nat × List Nat)) :=
  (injFrom 2 (List.range 8)).map fun θ =>
    let rem6 := eraseList (List.range 8) θ
    (θ, (sublistsInc 3 rem6).map fun a => (a, eraseList rem6 a))

def tbl2_6 : List (Nat × Nat × List Nat) :=
  (sublistsInc 2 (List.range 8)).map fun uv =>
    (uv.getD 0 0, uv.getD 1 0, eraseList (List.range 8) uv)

def fastHalfT0 (Qbits QShift : Nat) (lut4 : Nat → Nat) (q0Row : Nat → Nat)
    (t4 : List (List Nat × List Nat)) (g : Nat) : Int :=
  576 * sumListInt t4 (fun sr =>
    let i := lut4 (maskOf4 g sr.1)
    let j := lut4 (maskOf4 g sr.2)
    if i < 11 && j < 11 then fastRowCell Qbits QShift (q0Row i) j else 0)

theorem fastHalfT0_eq (Qbits QShift : Nat) (lut4 : Nat → Nat)
    (q0Rows : List Nat) (q0Row : Nat → Nat)
    (hq0_len : q0Rows.length = 11)
    (hq0_fn : ∀ i, i < 11 → q0Row i = q0Rows.getD i 0)
    (hinv0 : ∀ g (a u : List Nat), IsStrictIncNat a → a.length = 4 →
      u ∈ injFrom 4 a → lut4 (maskOf4 g u) = lut4 (maskOf4 g a))
    (t4 : List (List Nat × List Nat)) (ht4 : t4 = tbl4) (g : Nat) :
    halfSym8 (evalBlock ⟨0, 11, lut4, packedMatToArray Qbits QShift 11 q0Rows⟩) g =
      fastHalfT0 Qbits QShift lut4 q0Row t4 g := by
  rw [halfSym8_t0_eq _ rfl hinv0 g]
  unfold fastHalfT0
  rw [ht4, tbl4, sumListInt_map]
  congr 1
  apply sumListInt_congr; intro s _
  dsimp only
  by_cases hi : lut4 (maskOf4 g s) < 11
  · by_cases hj : lut4 (maskOf4 g (eraseList (List.range 8) s)) < 11
    · simp only [hi, hj, decide_true, Bool.and_self, ↓reduceIte]
      exact packedMat_getD_eq Qbits QShift 11 q0Rows q0Row hq0_len hq0_fn _ _ hi hj
    · simp only [hi, hj, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [hi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

def fastHalfT2 (Qbits QShift : Nat) (lut23 : Nat → Nat) (q2Row : Nat → Nat)
    (t23 : List (List Nat × List (List Nat × List Nat))) (g : Nat) : Int :=
  36 * sumListInt t23 (fun entry =>
    let θ := entry.1
    if !hasEdge g (θ.getD 0 0) (θ.getD 1 0) then
      sumListInt entry.2 (fun ab =>
        let i := lut23 (maskOf23 g θ ab.1)
        let j := lut23 (maskOf23 g θ ab.2)
        if i < 120 && j < 120 then fastRowCell Qbits QShift (q2Row i) j else 0)
    else 0)

theorem fastHalfT2_eq (Qbits QShift : Nat) (lut23 : Nat → Nat)
    (q2Rows : List Nat) (q2Row : Nat → Nat)
    (hq2_len : q2Rows.length = 120)
    (hq2_fn : ∀ i, i < 120 → q2Row i = q2Rows.getD i 0)
    (hinv2 : ∀ g θ (a u : List Nat), IsStrictIncNat a → a.length = 3 →
      u ∈ injFrom 3 a → lut23 (maskOf23 g θ u) = lut23 (maskOf23 g θ a))
    (hskip2 : ∀ m, m % 2 = 1 → lut23 m = 120)
    (t23 : List (List Nat × List (List Nat × List Nat))) (ht23 : t23 = tbl2_3) (g : Nat) :
    halfSym8 (evalBlock ⟨2, 120, lut23, packedMatToArray Qbits QShift 120 q2Rows⟩) g =
      fastHalfT2 Qbits QShift lut23 q2Row t23 g := by
  rw [halfSym8_t2_eq _ rfl hinv2 g]
  unfold fastHalfT2
  rw [ht23, tbl2_3, sumListInt_map]
  congr 1
  apply sumListInt_congr; intro θ _
  dsimp only
  cases he : hasEdge g (θ.getD 0 0) (θ.getD 1 0)
  · simp only [Bool.not_false, ↓reduceIte, sumListInt_map]
    apply sumListInt_congr; intro a _
    by_cases hi : lut23 (maskOf23 g θ a) < 120
    · by_cases hj : lut23 (maskOf23 g θ (eraseList (eraseList (List.range 8) θ) a)) < 120
      · simp only [hi, hj, decide_true, Bool.and_self, ↓reduceIte]
        exact packedMat_getD_eq Qbits QShift 120 q2Rows q2Row hq2_len hq2_fn _ _ hi hj
      · simp only [hi, hj, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [hi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hz : ∀ a ∈ sublistsInc 3 (eraseList (List.range 8) θ),
        (let i := lut23 (maskOf23 g θ a)
         let j := lut23 (maskOf23 g θ (eraseList (eraseList (List.range 8) θ) a))
         if i < 120 && j < 120 then
           ((packedMatToArray Qbits QShift 120 q2Rows).getD i #[]).getD j 0
         else 0) = 0 := by
      intro a _
      have hmod : maskOf23 g θ a % 2 = 1 := by
        have hm2 (x k : Nat) (b : Bool) (hk : k % 2 = 0) : (x + if b then k else 0) % 2 = x % 2 := by
          cases b
          · simp
          · simp only [↓reduceIte]; rw [Nat.add_mod, hk, Nat.add_zero, Nat.mod_mod]
        unfold maskOf23 subMask5 subMask4
        rw [he]
        simp only [↓reduceIte]
        rw [hm2 _ 512 _ rfl, hm2 _ 256 _ rfl, hm2 _ 128 _ rfl, hm2 _ 64 _ rfl,
            hm2 _ 32 _ rfl, hm2 _ 16 _ rfl, hm2 _ 8 _ rfl, hm2 _ 4 _ rfl, hm2 _ 2 _ rfl]
      have hi120 : lut23 (maskOf23 g θ a) = 120 := hskip2 _ hmod
      dsimp only; rw [hi120]; simp
    rw [sumListInt_congr _ _ _ hz, sumListInt_zero_fn]

def mkBlock4 (rm : Nat) (lut42 : Nat → Nat) (Q : Array (Array Int)) : FlagBlock :=
  ⟨4, 272, fun m => if m % 64 == rm then lut42 (m / 64) else 272, Q⟩

def fastHalfT4 (Qbits QShift : Nat) (canon4Active : Nat → List (List Nat))
    (blockOfRoot4 : Nat → Nat) (lut42 : Nat → Nat) (q4Row : Nat → Nat → Nat)
    (t42 : List (List Nat × List (List Nat × List Nat))) (g : Nat) : Int :=
  4 * sumListInt t42 (fun entry =>
    let s := entry.1
    sumListInt (canon4Active (maskOf4 g s)) (fun σ =>
      let θ := applyPermList s σ
      let τ := blockOfRoot4 (maskOf4 g θ)
      if τ < 7 then
        sumListInt entry.2 (fun ab =>
          let i := lut42 (maskOf42 g θ ab.1 / 64)
          let j := lut42 (maskOf42 g θ ab.2 / 64)
          if i < 272 && j < 272 then fastRowCell Qbits QShift (q4Row τ i) j else 0)
      else 0))

private theorem subMask4_lt_64 (g v0 v1 v2 v3 : Nat) : subMask4 g v0 v1 v2 v3 < 64 := by
  unfold subMask4
  have h1 : (if hasEdge g v0 v1 then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if hasEdge g v0 v2 then 2 else 0) ≤ 2 := by split <;> omega
  have h3 : (if hasEdge g v1 v2 then 4 else 0) ≤ 4 := by split <;> omega
  have h4 : (if hasEdge g v0 v3 then 8 else 0) ≤ 8 := by split <;> omega
  have h5 : (if hasEdge g v1 v3 then 16 else 0) ≤ 16 := by split <;> omega
  have h6 : (if hasEdge g v2 v3 then 32 else 0) ≤ 32 := by split <;> omega
  omega

private theorem maskOf42_mod_64 (g : Nat) (θ a : List Nat) :
    maskOf42 g θ a % 64 = maskOf4 g θ := by
  have hm64 (x k : Nat) (b : Bool) (hk : k % 64 = 0) : (x + if b then k else 0) % 64 = x % 64 := by
    cases b
    · simp
    · simp only [↓reduceIte]; rw [Nat.add_mod, hk, Nat.add_zero, Nat.mod_mod]
  unfold maskOf42 maskOf4 subMask6 subMask5
  have hlt := subMask4_lt_64 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0)
  rw [hm64 _ 16384 _ rfl, hm64 _ 8192 _ rfl, hm64 _ 4096 _ rfl, hm64 _ 2048 _ rfl,
      hm64 _ 1024 _ rfl, hm64 _ 512 _ rfl, hm64 _ 256 _ rfl, hm64 _ 128 _ rfl,
      hm64 _ 64 _ rfl, Nat.mod_eq_of_lt hlt]

theorem fastHalfT4_eq (Qbits QShift : Nat)
    (rootMask4 : Array Nat) (blockOfRoot4 : Nat → Nat) (lut42 : Nat → Nat)
    (q4Rows : Array (List Nat)) (q4Row : Nat → Nat → Nat)
    (canon4Active : Nat → List (List Nat))
    (hrm_uniq : ∀ m6, m6 < 64 → ∀ τ, τ < 7 →
      (m6 == rootMask4.getD τ 0) = (blockOfRoot4 m6 == τ))
    (hq4_len : ∀ τ, τ < 7 → (q4Rows.getD τ []).length = 272)
    (hq4_fn : ∀ τ, τ < 7 → ∀ i, i < 272 → q4Row τ i = (q4Rows.getD τ []).getD i 0)
    (hinv4 : ∀ g θ (a u : List Nat), IsStrictIncNat a → a.length = 2 →
      u ∈ injFrom 2 a → lut42 (maskOf42 g θ u / 64) = lut42 (maskOf42 g θ a / 64))
    (hact_nd : ∀ m6, m6 < 64 → (canon4Active m6).Nodup)
    (hact_sub : ∀ m6, m6 < 64 → ∀ σ ∈ canon4Active m6, σ ∈ injFrom 4 [0, 1, 2, 3])
    (hact_zero : ∀ g (s : List Nat) (σ : List Nat), IsStrictIncNat s → s.length = 4 →
      σ ∈ injFrom 4 [0, 1, 2, 3] → σ ∉ canon4Active (maskOf4 g s) →
      blockOfRoot4 (maskOf4 g (applyPermList s σ)) ≥ 7)
    (t42 : List (List Nat × List (List Nat × List Nat))) (ht42 : t42 = tbl4_2) (g : Nat) :
    let bs4 := (List.range 7).map fun τ =>
      mkBlock4 (rootMask4.getD τ 0) lut42 (packedMatToArray Qbits QShift 272 (q4Rows.getD τ []))
    halfSym8 (evalBlockList bs4) g =
      fastHalfT4 Qbits QShift canon4Active blockOfRoot4 lut42 q4Row t42 g := by
  intro bs4
  have hfam : ∀ b ∈ bs4, b.fam = 4 := by
    intro b hb; simp only [bs4, List.mem_map] at hb; rcases hb with ⟨_, _, rfl⟩; rfl
  have hinv_bs : ∀ b ∈ bs4, ∀ g θ (a u : List Nat), IsStrictIncNat a → a.length = 2 →
      u ∈ injFrom 2 a → b.idx (maskOf42 g θ u) = b.idx (maskOf42 g θ a) := by
    intro b hb g' θ a u ha hl hu
    simp only [bs4, List.mem_map] at hb; rcases hb with ⟨τ, _, rfl⟩
    dsimp only [mkBlock4]
    rw [maskOf42_mod_64 g' θ u, maskOf42_mod_64 g' θ a, hinv4 g' θ a u ha hl hu]
  have heval_at : ∀ g' θ a b2,
      evalT4ListAt bs4 g' θ a b2 =
        if blockOfRoot4 (maskOf4 g' θ) < 7 then
          let τ := blockOfRoot4 (maskOf4 g' θ)
          let i := lut42 (maskOf42 g' θ a / 64)
          let j := lut42 (maskOf42 g' θ b2 / 64)
          if i < 272 && j < 272 then fastRowCell Qbits QShift (q4Row τ i) j else 0
        else 0 := by
    intro g' θ a b2
    unfold evalT4ListAt
    simp only [bs4, sumListInt_map]
    have hm_lt : maskOf4 g' θ < 64 := subMask4_lt_64 g' _ _ _ _
    have hterm : ∀ τ ∈ List.range 7,
        (let b := mkBlock4 (rootMask4.getD τ 0) lut42 (packedMatToArray Qbits QShift 272 (q4Rows.getD τ []))
         let i := b.idx (maskOf42 g' θ a)
         let j := b.idx (maskOf42 g' θ b2)
         if i < b.nf && j < b.nf then (b.Q.getD i #[]).getD j 0 else 0) =
        (if blockOfRoot4 (maskOf4 g' θ) == τ then
          let i := lut42 (maskOf42 g' θ a / 64)
          let j := lut42 (maskOf42 g' θ b2 / 64)
          if i < 272 && j < 272 then fastRowCell Qbits QShift (q4Row τ i) j else 0
         else 0) := by
      intro τ hτ
      have hτ7 : τ < 7 := List.mem_range.mp hτ
      dsimp only [mkBlock4]
      simp only [maskOf42_mod_64, hrm_uniq _ hm_lt τ hτ7]
      cases hc : (blockOfRoot4 (maskOf4 g' θ) == τ)
      · simp
      · simp only [↓reduceIte]
        by_cases hi : lut42 (maskOf42 g' θ a / 64) < 272
        · by_cases hj : lut42 (maskOf42 g' θ b2 / 64) < 272
          · simp only [hi, hj, decide_true, Bool.and_self, ↓reduceIte]
            exact packedMat_getD_eq Qbits QShift 272 (q4Rows.getD τ []) (q4Row τ)
              (hq4_len τ hτ7) (hq4_fn τ hτ7) _ _ hi hj
          · simp only [hi, hj, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [hi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [sumListInt_congr _ _ _ hterm]
    by_cases hlt7 : blockOfRoot4 (maskOf4 g' θ) < 7
    · simp only [hlt7, ↓reduceIte]
      have hmem : blockOfRoot4 (maskOf4 g' θ) ∈ List.range 7 := List.mem_range.mpr hlt7
      rw [sumListInt_eq_add_erase hmem]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hz : ∀ τ ∈ (List.range 7).erase (blockOfRoot4 (maskOf4 g' θ)),
          (if blockOfRoot4 (maskOf4 g' θ) == τ then
            let i := lut42 (maskOf42 g' θ a / 64)
            let j := lut42 (maskOf42 g' θ b2 / 64)
            if i < 272 && j < 272 then fastRowCell Qbits QShift (q4Row τ i) j else 0
           else 0) = 0 := by
        intro τ hτ
        have hne : τ ≠ blockOfRoot4 (maskOf4 g' θ) :=
          fun heq => not_mem_erase_of_nodup List.nodup_range (blockOfRoot4 (maskOf4 g' θ)) (by rw [heq] at hτ; exact hτ)
        have hbf : (blockOfRoot4 (maskOf4 g' θ) == τ) = false := by
          cases hc : (blockOfRoot4 (maskOf4 g' θ) == τ) with
          | false => rfl | true => exact absurd (beq_iff_eq.mp hc).symm hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [sumListInt_congr _ _ _ hz, sumListInt_zero_fn, Int.add_zero]
    · simp only [hlt7, ↓reduceIte]
      have hz : ∀ τ ∈ List.range 7,
          (if blockOfRoot4 (maskOf4 g' θ) == τ then
            let i := lut42 (maskOf42 g' θ a / 64)
            let j := lut42 (maskOf42 g' θ b2 / 64)
            if i < 272 && j < 272 then fastRowCell Qbits QShift (q4Row τ i) j else 0
           else 0) = 0 := by
        intro τ hτ
        have hτ7 : τ < 7 := List.mem_range.mp hτ
        have hbf : (blockOfRoot4 (maskOf4 g' θ) == τ) = false := by
          cases hc : (blockOfRoot4 (maskOf4 g' θ) == τ) with
          | false => rfl | true => have := beq_iff_eq.mp hc; omega
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [sumListInt_congr _ _ _ hz, sumListInt_zero_fn]
  have hzero : ∀ g' (s : List Nat) (σ : List Nat), IsStrictIncNat s → s.length = 4 →
      σ ∈ injFrom 4 [0, 1, 2, 3] → σ ∉ canon4Active (maskOf4 g' s) →
      ∀ a b2, evalT4ListAt bs4 g' (applyPermList s σ) a b2 = 0 := by
    intro g' s σ hsi hsl hσ hnot a b2
    rw [heval_at]
    have hge := hact_zero g' s σ hsi hsl hσ hnot
    have hnl : ¬ blockOfRoot4 (maskOf4 g' (applyPermList s σ)) < 7 := by omega
    simp only [hnl, ↓reduceIte]
  rw [halfSym8_t4_eq bs4 hfam hinv_bs canon4Active hact_nd hact_sub hzero g]
  unfold fastHalfT4
  rw [ht42, tbl4_2, sumListInt_map]
  congr 1
  apply sumListInt_congr; intro s _
  dsimp only
  apply sumListInt_congr; intro σ _
  by_cases hlt7 : blockOfRoot4 (maskOf4 g (applyPermList s σ)) < 7
  · simp only [hlt7, ↓reduceIte, sumListInt_map]
    apply sumListInt_congr; intro a _
    rw [heval_at]
    simp only [hlt7, ↓reduceIte]
  · simp only [hlt7, ↓reduceIte]
    have hz : ∀ a ∈ sublistsInc 2 (eraseList (List.range 8) s),
        evalT4ListAt bs4 g (applyPermList s σ) a (eraseList (eraseList (List.range 8) s) a) = 0 := by
      intro a _; rw [heval_at]; simp only [hlt7, ↓reduceIte]
    rw [sumListInt_congr _ _ _ hz, sumListInt_zero_fn]

def fastHalfT6Aux (Qbits QShift nAct nRoot6 : Nat)
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (aut6Fn : Nat → List (List Nat)) (q6Row : Nat → Nat → Nat) (g : Nat) :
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
            sumListInt (aut6Fn τ) (fun ρ =>
              let θ := applyPermList S0 ρ
              let nu := nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) u
              let nv := nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) v
              fastRowCell Qbits QShift (q6Row τ nu) nv + fastRowCell Qbits QShift (q6Row τ nv) nu)
          else 0
        fastHalfT6Aux Qbits QShift nAct nRoot6 rootMask6Fn perm6Fn aut6Fn q6Row g rest ws (acc + term)
      else none
    else none
  | _, _, _ => none

private theorem fastHalfT6Aux_spec (Qbits QShift nAct nRoot6 : Nat)
    (rootMask6 : Array Nat) (rootMask6Fn : Nat → Nat)
    (perm6Fn : Nat → List Nat)
    (aut6 : Array (List (List Nat))) (aut6Fn : Nat → List (List Nat))
    (q6Rows : Array (List Nat)) (q6Row : Nat → Nat → Nat)
    (hrm_sz : rootMask6.size = nRoot6)
    (hrm_fn : ∀ τ, τ < nRoot6 → rootMask6Fn τ = rootMask6.getD τ 0)
    (hperm6 : ∀ pidx, pidx < 720 → perm6Fn pidx ∈ allPerms6)
    (haut_fn : ∀ τ, τ < nAct → aut6Fn τ = aut6.getD τ [])
    (hq6_len : ∀ τ, τ < nAct → (q6Rows.getD τ []).length = 64)
    (hq6_fn : ∀ τ, τ < nAct → ∀ i, i < 64 → q6Row τ i = (q6Rows.getD τ []).getD i 0)
    (g : Nat) (uvs : List (List Nat)) (wits : List Nat) (acc val : Int)
    (hnd : uvs.Nodup)
    (hinj : ∀ uv1 ∈ uvs, ∀ uv2 ∈ uvs,
      eraseList (List.range 8) uv1 = eraseList (List.range 8) uv2 → uv1 = uv2)
    (hrun : fastHalfT6Aux Qbits QShift nAct nRoot6 rootMask6Fn perm6Fn aut6Fn q6Row g
      (uvs.map fun uv => (uv.getD 0 0, uv.getD 1 0, eraseList (List.range 8) uv)) wits acc = some val) :
    ∃ wit : List Nat → Nat × List Nat,
      (∀ uv ∈ uvs,
        let S := eraseList (List.range 8) uv
        let (τ, π0) := wit S
        τ < rootMask6.size ∧ π0 ∈ allPerms6 ∧ relabel6 (maskOf6 g S) π0 = rootMask6.getD τ 0) ∧
      val = acc + sumListInt uvs (fun uv =>
        let u := uv.getD 0 0
        let v := uv.getD 1 0
        let S := eraseList (List.range 8) uv
        let (τ, π0) := wit S
        if τ < nAct then
          sumListInt (aut6.getD τ []) (fun ρ =>
            let θ := applyPermList (applyPermList S π0) ρ
            evalT6At (packedMatToArray Qbits QShift 64 (q6Rows.getD τ [])) g θ u v +
            evalT6At (packedMatToArray Qbits QShift 64 (q6Rows.getD τ [])) g θ v u)
        else 0) := by
  induction uvs generalizing wits acc with
  | nil =>
    cases wits with
    | nil =>
      simp only [List.map_nil, fastHalfT6Aux] at hrun
      cases hrun
      exact ⟨fun _ => (0, []), fun _ h => by simp at h, by simp [sumListInt]⟩
    | cons _ _ => simp [fastHalfT6Aux] at hrun
  | cons uv0 rest ih =>
    cases wits with
    | nil => simp [fastHalfT6Aux] at hrun
    | cons w ws =>
      simp only [List.map_cons] at hrun
      unfold fastHalfT6Aux at hrun
      dsimp only at hrun
      split at hrun
      · rename_i hlt_cond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt_cond
        split at hrun
        · rename_i hrel_eq
          have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
          have huv0_not : uv0 ∉ rest := (List.nodup_cons.mp hnd).1
          have hinj_rest : ∀ a ∈ rest, ∀ b ∈ rest,
              eraseList (List.range 8) a = eraseList (List.range 8) b → a = b :=
            fun a ha b hb => hinj a (List.mem_cons_of_mem uv0 ha) b (List.mem_cons_of_mem uv0 hb)
          obtain ⟨wit_rest, hwr_ok, hwr_val⟩ := ih ws _ hnd_rest hinj_rest hrun
          let S0 := eraseList (List.range 8) uv0
          let τ0 := w / 720
          let π0 := perm6Fn (w % 720)
          let wit : List Nat → Nat × List Nat := fun S => if S == S0 then (τ0, π0) else wit_rest S
          have hwit_S0 : wit S0 = (τ0, π0) := by simp [wit]
          have hwit_ne : ∀ uv ∈ rest, wit (eraseList (List.range 8) uv) = wit_rest (eraseList (List.range 8) uv) := by
            intro uv huv
            have hne : eraseList (List.range 8) uv ≠ S0 := fun heq =>
              huv0_not (by
                have := hinj uv (List.mem_cons_of_mem uv0 huv) uv0 (List.mem_cons_self ..) heq
                rw [this] at huv; exact huv)
            have hbf : (eraseList (List.range 8) uv == S0) = false := by
              cases hc : (eraseList (List.range 8) uv == S0) with
              | false => rfl | true => exact absurd (beq_iff_eq.mp hc) hne
            simp only [wit, hbf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨wit, ?_, ?_⟩
          · intro uv huv
            simp only [List.mem_cons] at huv
            rcases huv with rfl | huv'
            · dsimp only; rw [hwit_S0]
              have hrm := hrm_fn τ0 hlt_cond.1
              have hrel' := beq_iff_eq.mp hrel_eq
              rw [hrm] at hrel'
              exact ⟨by omega, hperm6 _ hlt_cond.2, hrel'⟩
            · dsimp only; rw [hwit_ne uv huv']; exact hwr_ok uv huv'
          · rw [hwr_val]
            simp only [sumListInt]
            have hrest_eq : sumListInt rest (fun uv =>
                let u := uv.getD 0 0; let v := uv.getD 1 0; let S := eraseList (List.range 8) uv
                let (τ, π) := wit_rest S
                if τ < nAct then
                  sumListInt (aut6.getD τ []) (fun ρ =>
                    let θ := applyPermList (applyPermList S π) ρ
                    evalT6At (packedMatToArray Qbits QShift 64 (q6Rows.getD τ [])) g θ u v +
                    evalT6At (packedMatToArray Qbits QShift 64 (q6Rows.getD τ [])) g θ v u)
                else 0) =
              sumListInt rest (fun uv =>
                let u := uv.getD 0 0; let v := uv.getD 1 0; let S := eraseList (List.range 8) uv
                let (τ, π) := wit S
                if τ < nAct then
                  sumListInt (aut6.getD τ []) (fun ρ =>
                    let θ := applyPermList (applyPermList S π) ρ
                    evalT6At (packedMatToArray Qbits QShift 64 (q6Rows.getD τ [])) g θ u v +
                    evalT6At (packedMatToArray Qbits QShift 64 (q6Rows.getD τ [])) g θ v u)
                else 0) := by
              apply sumListInt_congr; intro uv huv; dsimp only; rw [hwit_ne uv huv]
            rw [hrest_eq, Int.add_assoc]
            congr 1; congr 1
            change (if τ0 < nAct then _ else 0) = _
            rw [hwit_S0]
            by_cases hact : τ0 < nAct
            · simp only [hact, ↓reduceIte]
              rw [haut_fn (w / 720) hact]
              apply sumListInt_congr; intro ρ _
              unfold evalT6At
              have hnu := nbhdMask6_lt g
                ((applyPermList (applyPermList S0 π0) ρ).getD 0 0)
                ((applyPermList (applyPermList S0 π0) ρ).getD 1 0)
                ((applyPermList (applyPermList S0 π0) ρ).getD 2 0)
                ((applyPermList (applyPermList S0 π0) ρ).getD 3 0)
                ((applyPermList (applyPermList S0 π0) ρ).getD 4 0)
                ((applyPermList (applyPermList S0 π0) ρ).getD 5 0) (uv0.getD 0 0)
              have hnv := nbhdMask6_lt g
                ((applyPermList (applyPermList S0 π0) ρ).getD 0 0)
                ((applyPermList (applyPermList S0 π0) ρ).getD 1 0)
                ((applyPermList (applyPermList S0 π0) ρ).getD 2 0)
                ((applyPermList (applyPermList S0 π0) ρ).getD 3 0)
                ((applyPermList (applyPermList S0 π0) ρ).getD 4 0)
                ((applyPermList (applyPermList S0 π0) ρ).getD 5 0) (uv0.getD 1 0)
              rw [packedMat_getD_eq Qbits QShift 64 (q6Rows.getD τ0 []) (q6Row τ0)
                    (hq6_len τ0 hact) (hq6_fn τ0 hact) _ _ hnu hnv,
                  packedMat_getD_eq Qbits QShift 64 (q6Rows.getD τ0 []) (q6Row τ0)
                    (hq6_len τ0 hact) (hq6_fn τ0 hact) _ _ hnv hnu]
            · simp only [hact, ↓reduceIte]
        · cases hrun
      · cases hrun

theorem sublistsInc2_range8_nodup : (sublistsInc 2 (List.range 8)).Nodup := by decide

theorem sublistsInc2_range8_erase_inj :
    ∀ uv1 ∈ sublistsInc 2 (List.range 8), ∀ uv2 ∈ sublistsInc 2 (List.range 8),
      eraseList (List.range 8) uv1 = eraseList (List.range 8) uv2 → uv1 = uv2 := by
  decide

theorem fastHalfT6_sound (Qbits QShift nAct nRoot6 : Nat)
    (rootMask6 : Array Nat) (rootMask6Fn : Nat → Nat)
    (perm6Fn : Nat → List Nat)
    (aut6 : Array (List (List Nat))) (aut6Fn : Nat → List (List Nat))
    (q6Rows : Array (List Nat)) (q6Row : Nat → Nat → Nat)
    (hrm_sz : rootMask6.size = nRoot6)
    (hrm_fn : ∀ τ, τ < nRoot6 → rootMask6Fn τ = rootMask6.getD τ 0)
    (hperm6 : ∀ pidx, pidx < 720 → perm6Fn pidx ∈ allPerms6)
    (haut_fn : ∀ τ, τ < nAct → aut6Fn τ = aut6.getD τ [])
    (haut_nd : ∀ τ, τ < rootMask6.size → (aut6.getD τ []).Nodup)
    (haut_sub : ∀ τ, τ < rootMask6.size → ∀ ρ ∈ aut6.getD τ [], ρ ∈ allPerms6)
    (haut_fix : ∀ τ, τ < rootMask6.size → ∀ ρ ∈ aut6.getD τ [],
      relabel6 (rootMask6.getD τ 0) ρ = rootMask6.getD τ 0)
    (haut_disj : ∀ τ, τ < rootMask6.size → ∀ ρ ∈ allPerms6, ∀ τ', τ' < nAct →
      relabel6 (rootMask6.getD τ 0) ρ = rootMask6.getD τ' 0 → τ' = τ ∧ ρ ∈ aut6.getD τ [])
    (hq6_len : ∀ τ, τ < nAct → (q6Rows.getD τ []).length = 64)
    (hq6_fn : ∀ τ, τ < nAct → ∀ i, i < 64 → q6Row τ i = (q6Rows.getD τ []).getD i 0)
    (t26 : List (Nat × Nat × List Nat)) (ht26 : t26 = tbl2_6)
    (g : Nat) (wits : List Nat) (val : Int)
    (hrun : fastHalfT6Aux Qbits QShift nAct nRoot6 rootMask6Fn perm6Fn aut6Fn q6Row g t26 wits 0 = some val) :
    halfSym8 (evalBlockList ((List.range nAct).map fun τ =>
      mkBlock6 (rootMask6.getD τ 0) (packedMatToArray Qbits QShift 64 (q6Rows.getD τ [])))) g = val := by
  rw [ht26] at hrun
  obtain ⟨wit, hwit, hval⟩ := fastHalfT6Aux_spec Qbits QShift nAct nRoot6
    rootMask6 rootMask6Fn perm6Fn aut6 aut6Fn q6Rows q6Row
    hrm_sz hrm_fn hperm6 haut_fn hq6_len hq6_fn g
    (sublistsInc 2 (List.range 8)) wits 0 val
    sublistsInc2_range8_nodup sublistsInc2_range8_erase_inj hrun
  have hQ6 : ∀ τ, τ < nAct →
      (((List.range nAct).map fun τ' => packedMatToArray Qbits QShift 64 (q6Rows.getD τ' [])).toArray).getD τ #[] =
      packedMatToArray Qbits QShift 64 (q6Rows.getD τ []) := by
    intro τ hτ
    have hlt : τ < ((List.range nAct).map fun τ' => packedMatToArray Qbits QShift 64 (q6Rows.getD τ' [])).length := by
      simp [hτ]
    rw [toArray_getD_any, list_getD_eq_getElem _ τ hlt, List.getElem_map, List.getElem_range]
  have hmain := halfSym8_t6_eq nAct rootMask6
    (((List.range nAct).map fun τ => packedMatToArray Qbits QShift 64 (q6Rows.getD τ [])).toArray)
    aut6 haut_nd haut_sub haut_fix haut_disj g wit hwit
  have hbs_eq :
      ((List.range nAct).map fun τ => mkBlock6 (rootMask6.getD τ 0)
        ((((List.range nAct).map fun τ' => packedMatToArray Qbits QShift 64 (q6Rows.getD τ' [])).toArray).getD τ #[])) =
      ((List.range nAct).map fun τ => mkBlock6 (rootMask6.getD τ 0)
        (packedMatToArray Qbits QShift 64 (q6Rows.getD τ []))) := by
    apply List.map_congr_left
    intro τ hτ; rw [hQ6 τ (List.mem_range.mp hτ)]
  rw [hbs_eq] at hmain
  rw [hmain, hval, Int.zero_add]
  apply sumListInt_congr; intro uv _
  dsimp only
  rcases wit (eraseList (List.range 8) uv) with ⟨τ, π0⟩
  by_cases hact : τ < nAct
  · simp only [hact, ↓reduceIte]
    apply sumListInt_congr; intro ρ _
    rw [hQ6 τ hact]
  · simp only [hact, ↓reduceIte]


def checkOneGraph (Qbits QShift nAct nRoot6 target scale : Nat)
    (lut4 lut23 lut42 blockOfRoot4 : Nat → Nat)
    (canon4Active : Nat → List (List Nat))
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (aut6Fn : Nat → List (List Nat))
    (q0Row q2Row : Nat → Nat) (q4Row q6Row : Nat → Nat → Nat)
    (t4 : List (List Nat × List Nat))
    (t23 : List (List Nat × List (List Nat × List Nat)))
    (t42 : List (List Nat × List (List Nat × List Nat)))
    (t26 : List (Nat × Nat × List Nat))
    (g : Nat) (witsG witsC : List Nat) : Bool :=
  match fastHalfT6Aux Qbits QShift nAct nRoot6 rootMask6Fn perm6Fn aut6Fn q6Row g t26 witsG 0,
        fastHalfT6Aux Qbits QShift nAct nRoot6 rootMask6Fn perm6Fn aut6Fn q6Row (complement8 g) t26 witsC 0 with
  | some s6G, some s6C =>
    let gc := complement8 g
    let sG := fastHalfT0 Qbits QShift lut4 q0Row t4 g +
              fastHalfT2 Qbits QShift lut23 q2Row t23 g +
              fastHalfT4 Qbits QShift canon4Active blockOfRoot4 lut42 q4Row t42 g + s6G
    let sC := fastHalfT0 Qbits QShift lut4 q0Row t4 gc +
              fastHalfT2 Qbits QShift lut23 q2Row t23 gc +
              fastHalfT4 Qbits QShift canon4Active blockOfRoot4 lut42 q4Row t42 gc + s6C
    decide ((target : Int) + (sG + sC) ≤ (scale : Int) * (monoCliques5Mask8 g : Int))
  | _, _ => false

def checkGraphShard (Qbits QShift nAct nRoot6 target scale : Nat)
    (lut4 lut23 lut42 blockOfRoot4 : Nat → Nat)
    (canon4Active : Nat → List (List Nat))
    (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (aut6Fn : Nat → List (List Nat))
    (q0Row q2Row : Nat → Nat) (q4Row q6Row : Nat → Nat → Nat)
    (t4 : List (List Nat × List Nat))
    (t23 : List (List Nat × List (List Nat × List Nat)))
    (t42 : List (List Nat × List (List Nat × List Nat)))
    (t26 : List (Nat × Nat × List Nat)) :
    List (Nat × List Nat × List Nat) → Bool
  | [] => true
  | (g, witsG, witsC) :: rest =>
    if checkOneGraph Qbits QShift nAct nRoot6 target scale lut4 lut23 lut42 blockOfRoot4
         canon4Active rootMask6Fn perm6Fn aut6Fn q0Row q2Row q4Row q6Row t4 t23 t42 t26 g witsG witsC then
      checkGraphShard Qbits QShift nAct nRoot6 target scale lut4 lut23 lut42 blockOfRoot4
        canon4Active rootMask6Fn perm6Fn aut6Fn q0Row q2Row q4Row q6Row t4 t23 t42 t26 rest
    else false

theorem checkGraphShard_sound (Qbits QShift nAct nRoot6 target scale : Nat)
    (lut4 lut23 lut42 blockOfRoot4 : Nat → Nat)
    (rootMask4 : Array Nat) (canon4Active : Nat → List (List Nat))
    (rootMask6 : Array Nat) (rootMask6Fn : Nat → Nat) (perm6Fn : Nat → List Nat)
    (aut6 : Array (List (List Nat))) (aut6Fn : Nat → List (List Nat))
    (q0Rows q2Rows : List Nat) (q4Rows q6Rows : Array (List Nat))
    (q0Row q2Row : Nat → Nat) (q4Row q6Row : Nat → Nat → Nat)
    (t4 : List (List Nat × List Nat))
    (t23 : List (List Nat × List (List Nat × List Nat)))
    (t42 : List (List Nat × List (List Nat × List Nat)))
    (t26 : List (Nat × Nat × List Nat))
    (ht4 : t4 = tbl4) (ht23 : t23 = tbl2_3) (ht42 : t42 = tbl4_2) (ht26 : t26 = tbl2_6)
    (hq0_len : q0Rows.length = 11) (hq0_fn : ∀ i, i < 11 → q0Row i = q0Rows.getD i 0)
    (hinv0 : ∀ g (a u : List Nat), IsStrictIncNat a → a.length = 4 →
      u ∈ injFrom 4 a → lut4 (maskOf4 g u) = lut4 (maskOf4 g a))
    (hq2_len : q2Rows.length = 120) (hq2_fn : ∀ i, i < 120 → q2Row i = q2Rows.getD i 0)
    (hinv2 : ∀ g θ (a u : List Nat), IsStrictIncNat a → a.length = 3 →
      u ∈ injFrom 3 a → lut23 (maskOf23 g θ u) = lut23 (maskOf23 g θ a))
    (hskip2 : ∀ m, m % 2 = 1 → lut23 m = 120)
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
    (hchk : checkGraphShard Qbits QShift nAct nRoot6 target scale lut4 lut23 lut42 blockOfRoot4
      canon4Active rootMask6Fn perm6Fn aut6Fn q0Row q2Row q4Row q6Row t4 t23 t42 t26 shard = true) :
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
    unfold checkGraphShard at hchk
    split at hchk
    · rename_i hone
      intro g_c hgc
      simp only [List.map_cons, List.mem_cons] at hgc
      rcases hgc with rfl | htl
      · unfold checkOneGraph at hone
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
                  fastHalfT2 Qbits QShift lut23 q2Row t23 x +
                  fastHalfT4 Qbits QShift canon4Active blockOfRoot4 lut42 q4Row t42 x + s6x := by
              change halfSym8 (fun m => (evalBlock b0 m + evalBlock b2 m + evalBlockList bs4 m) + evalBlockList bs6 m) x = _
              rw [halfSym8_add, halfSym8_add, halfSym8_add]
              rw [fastHalfT0_eq Qbits QShift lut4 q0Rows q0Row hq0_len hq0_fn hinv0 t4 ht4 x,
                  fastHalfT2_eq Qbits QShift lut23 q2Rows q2Row hq2_len hq2_fn hinv2 hskip2 t23 ht23 x,
                  fastHalfT4_eq Qbits QShift rootMask4 blockOfRoot4 lut42 q4Rows q4Row canon4Active
                    hrm4_uniq hq4_len hq4_fn hinv4 hact4_nd hact4_sub hact4_zero t42 ht42 x,
                  fastHalfT6_sound Qbits QShift nAct nRoot6 rootMask6 rootMask6Fn perm6Fn aut6 aut6Fn
                    q6Rows q6Row hrm6_sz hrm6_fn hperm6 haut6_fn haut6_nd haut6_sub haut6_fix haut6_disj
                    hq6_len hq6_fn t26 ht26 x wx s6x h6x]
            rw [sym8_eq_halfSym8_add_comp F g_c, hhalf g_c witsG s6G h6G, hhalf (complement8 g_c) witsC s6C h6C]
            exact hineq
      · exact ih hchk g_c htl
    · cases hchk

end C89bRamseyK5
end
