module

public import RamseyK5.KroneckerPsd
public import RamseyK5.FastSym6


@[expose] public section

namespace C89bRamseyK5


def unpackIntRow (Qbits QShift nf : Nat) (rowNat : Nat) : Array Int :=
  ((unpackDigits Qbits nf rowNat).map fun (d : Nat) => (d : Int) - (QShift : Int)).toArray

def packedMatToArray (Qbits QShift nf : Nat) (qRows : List Nat) : Array (Array Int) :=
  (qRows.map (unpackIntRow Qbits QShift nf)).toArray

def fastRowCell (Qbits QShift : Nat) (rowNat j : Nat) : Int :=
  (((rowNat >>> (j * Qbits)) &&& ((1 <<< Qbits) - 1) : Nat) : Int) - (QShift : Int)

theorem toArray_getD_any {α : Type} (xs : List α) (i : Nat) (d : α) :
    xs.toArray.getD i d = xs.getD i d := by
  by_cases hi : i < xs.length
  · have hsz : i < xs.toArray.size := hi
    simp only [Array.getD, hsz, ↓reduceDIte]
    rw [list_getD_eq_getElem xs i hi]
    rfl
  · have hsz : ¬ i < xs.toArray.size := hi
    simp only [Array.getD, hsz, ↓reduceDIte]
    rw [list_getD_eq_default xs i (by omega)]

theorem packedMat_getD_eq (Qbits QShift nf : Nat) (qRows : List Nat) (qRowFn : Nat → Nat)
    (hlen : qRows.length = nf)
    (hfn : ∀ i, i < nf → qRowFn i = qRows.getD i 0)
    (i j : Nat) (hi : i < nf) (hj : j < nf) :
    ((packedMatToArray Qbits QShift nf qRows).getD i #[]).getD j 0 =
      fastRowCell Qbits QShift (qRowFn i) j := by
  unfold packedMatToArray fastRowCell
  have hi_m : i < (qRows.map (unpackIntRow Qbits QShift nf)).length := by
    rw [List.length_map]; omega
  rw [toArray_getD_any (qRows.map (unpackIntRow Qbits QShift nf)) i #[],
      list_getD_eq_getElem _ i hi_m, List.getElem_map]
  unfold unpackIntRow
  have hj_m : j < ((unpackDigits Qbits nf (qRows[i]'(by omega))).map fun (d : Nat) => (d : Int) - QShift).length := by
    rw [List.length_map, unpackDigits_length]; exact hj
  rw [toArray_getD_any _ j 0, list_getD_eq_getElem _ j hj_m, List.getElem_map]
  have h1 : (unpackDigits Qbits nf (qRows[i]'(by omega)))[j]'(by rw [unpackDigits_length]; exact hj) =
      (unpackDigits Qbits nf (qRows[i]'(by omega))).getD j 0 :=
    (list_getD_eq_getElem _ j (by rw [unpackDigits_length]; exact hj) 0).symm
  rw [h1, unpackDigits_getD Qbits nf _ j hj, land_two_pow_sub_one, Nat.shiftRight_eq_div_pow]
  have hrow : qRowFn i = qRows[i]'(by omega) := by
    rw [hfn i hi, list_getD_eq_getElem qRows i (by omega)]
  rw [hrow]

def checkRowFnAux (qRowFn : Nat → Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, r :: rs => if qRowFn i == r then checkRowFnAux qRowFn (i + 1) rs else false

theorem checkRowFnAux_sound (qRowFn : Nat → Nat) (base : Nat) (rs : List Nat)
    (h : checkRowFnAux qRowFn base rs = true) :
    ∀ k, k < rs.length → qRowFn (base + k) = rs.getD k 0 := by
  induction rs generalizing base with
  | nil => intro k hk; simp at hk
  | cons r rest ih =>
    unfold checkRowFnAux at h
    split at h
    · rename_i heq
      intro k hk
      cases k with
      | zero => simp [beq_iff_eq.mp heq]
      | succ k' =>
        simp only [List.getD_cons_succ]
        have h1 := ih (base + 1) h k' (by simp at hk; omega)
        have hidx : base + (k' + 1) = base + 1 + k' := by omega
        rw [hidx]; exact h1
    · cases h

theorem checkRowFn_sound (nf : Nat) (qRowFn : Nat → Nat) (qRows : List Nat)
    (h : (qRows.length == nf) && checkRowFnAux qRowFn 0 qRows = true) :
    qRows.length = nf ∧ ∀ i, i < nf → qRowFn i = qRows.getD i 0 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have := checkRowFnAux_sound qRowFn 0 qRows h.2 i (by omega)
  simpa using this


def verifyPackedChunk (Bbits r S Qbits QShift : Nat) (rowSumI : Int) :
    List Int → Nat → Nat → Bool
  | [], _, _ => true
  | rowSumJ :: sums, qChunk, prod =>
    let shiftBits := (r - 1) * Bbits
    let maskB := (1 <<< Bbits) - 1
    let maskQ := (1 <<< Qbits) - 1
    let dotN := (prod >>> shiftBits) &&& maskB
    let qij : Int := ((qChunk &&& maskQ : Nat) : Int) - (QShift : Int)
    let expected : Int :=
      (dotN : Int) - (S : Int) * (rowSumI + rowSumJ) - (r : Int) * (S : Int) * (S : Int)
    if qij == expected then
      verifyPackedChunk Bbits r S Qbits QShift rowSumI sums (qChunk >>> Qbits) (prod >>> (2 * r * Bbits))
    else false

def checkPackedRowChunks (Bbits r S Qbits QShift : Nat) (pI : Nat) (rowSumI : Int) :
    Nat → List (List Int) → List Nat → Bool
  | _, [], [] => true
  | qRowRem, sCh :: sRest, rCh :: rRest =>
    if verifyPackedChunk Bbits r S Qbits QShift rowSumI sCh qRowRem (pI * rCh) then
      checkPackedRowChunks Bbits r S Qbits QShift pI rowSumI (qRowRem >>> (sCh.length * Qbits)) sRest rRest
    else false
  | _, _, _ => false

def checkPackedKroneckerRows (Bbits r S Qbits QShift : Nat)
    (revChunks : List Nat) (sumChunks : List (List Int)) :
    List Nat → List Int → List Nat → Bool
  | [], [], [] => true
  | pI :: ps, sI :: ss, qRow :: qs =>
    if checkPackedRowChunks Bbits r S Qbits QShift pI sI qRow sumChunks revChunks then
      checkPackedKroneckerRows Bbits r S Qbits QShift revChunks sumChunks ps ss qs
    else false
  | _, _, _ => false

def checkKroneckerPsdPacked (Bbits r S Qbits QShift csz nf : Nat)
    (fwdList qRows : List Nat) : Bool :=
  if decide (0 < r) && decide (0 < csz) && decide (0 < S) &&
     decide (r * ((2 * S) * (2 * S)) < 2 ^ Bbits) &&
     decide (fwdList.length == nf) && decide (qRows.length == nf) then
    match validateFwdRows Bbits r S fwdList with
    | none => false
    | some (revList, sumList) =>
      let fuel := nf + 1
      let stride := 2 ^ (2 * r * Bbits)
      let revChunks := (splitChunks csz fuel revList).map (packBase stride)
      let sumChunks := splitChunks csz fuel sumList
      checkPackedKroneckerRows Bbits r S Qbits QShift revChunks sumChunks fwdList sumList qRows
  else false


private theorem verifyPackedChunk_eq_verifyChunkProd (Bbits r S Qbits QShift : Nat) (rowSumI : Int)
    (sCh : List Int) (qRem prod : Nat) :
    verifyPackedChunk Bbits r S Qbits QShift rowSumI sCh qRem prod =
      verifyChunkProd Bbits r S rowSumI
        ((unpackDigits Qbits sCh.length qRem).map fun (d : Nat) => (d : Int) - (QShift : Int))
        sCh prod := by
  induction sCh generalizing qRem prod with
  | nil => rfl
  | cons s0 sRest ih =>
    simp only [List.length_cons, unpackDigits, List.map_cons]
    unfold verifyPackedChunk verifyChunkProd
    dsimp only
    split
    · exact ih (qRem >>> Qbits) (prod >>> (2 * r * Bbits))
    · rfl

private theorem unpackDigits_add (Qbits a b x : Nat) :
    unpackDigits Qbits (a + b) x =
      unpackDigits Qbits a x ++ unpackDigits Qbits b (x >>> (a * Qbits)) := by
  induction a generalizing x with
  | zero => simp [unpackDigits]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [unpackDigits, List.cons_append]
    congr 1
    rw [ih (x >>> Qbits)]
    congr 2
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.succ_mul, Nat.add_comm]

private theorem checkPackedRowChunks_eq_checkRowChunks (Bbits r S Qbits QShift csz : Nat)
    (pI : Nat) (rowSumI : Int) (fuel : Nat) (sList : List Int) (revList : List Nat) (qRem : Nat)
    (hlen : revList.length = sList.length)
    (hfuel : sList.length ≤ fuel * csz) (_hcsz : 0 < csz) :
    checkPackedRowChunks Bbits r S Qbits QShift pI rowSumI qRem
      (splitChunks csz fuel sList)
      ((splitChunks csz fuel revList).map (packBase (2 ^ (2 * r * Bbits)))) =
    checkRowChunks Bbits r S pI rowSumI
      (splitChunks csz fuel ((unpackDigits Qbits sList.length qRem).map fun (d : Nat) => (d : Int) - QShift))
      (splitChunks csz fuel sList)
      ((splitChunks csz fuel revList).map (packBase (2 ^ (2 * r * Bbits)))) := by
  induction fuel generalizing sList revList qRem with
  | zero =>
    have hs0 : sList.length = 0 := by rw [Nat.zero_mul] at hfuel; omega
    cases sList with
    | nil =>
      cases revList with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons _ _ => simp at hs0
  | succ f ih =>
    cases sList with
    | nil =>
      cases revList with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons s0 sRest =>
      have hrne : revList ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      rcases List.exists_cons_of_ne_nil hrne with ⟨r0, rRest, rfl⟩
      let ss := s0 :: sRest
      let rr := r0 :: rRest
      have hss_len : ss.length = sRest.length + 1 := rfl
      have htake_len : (ss.take csz).length = min csz ss.length := List.length_take
      have hsplit_len : ss.length = (ss.take csz).length + (ss.drop csz).length := by
        rw [List.length_take, List.length_drop]; omega
      have hunp_split : unpackDigits Qbits ss.length qRem =
          unpackDigits Qbits (ss.take csz).length qRem ++
          unpackDigits Qbits (ss.drop csz).length (qRem >>> ((ss.take csz).length * Qbits)) := by
        rw [← unpackDigits_add, ← hsplit_len]
      have hmap_split : (unpackDigits Qbits ss.length qRem).map (fun (d : Nat) => (d : Int) - QShift) =
          (unpackDigits Qbits (ss.take csz).length qRem).map (fun (d : Nat) => (d : Int) - QShift) ++
          (unpackDigits Qbits (ss.drop csz).length (qRem >>> ((ss.take csz).length * Qbits))).map
            (fun (d : Nat) => (d : Int) - QShift) := by
        rw [hunp_split, List.map_append]
      have hne_q : (unpackDigits Qbits ss.length qRem).map (fun (d : Nat) => (d : Int) - QShift) ≠ [] := by
        intro h; have := congrArg List.length h; simp [unpackDigits_length, hss_len] at this
      rcases List.exists_cons_of_ne_nil hne_q with ⟨q0, qRest, hqeq⟩
      change checkPackedRowChunks Bbits r S Qbits QShift pI rowSumI qRem
          (ss.take csz :: splitChunks csz f (ss.drop csz))
          (packBase (2 ^ (2 * r * Bbits)) (rr.take csz) ::
            (splitChunks csz f (rr.drop csz)).map (packBase (2 ^ (2 * r * Bbits)))) =
        checkRowChunks Bbits r S pI rowSumI
          (splitChunks csz (f + 1) ((unpackDigits Qbits ss.length qRem).map fun (d : Nat) => (d : Int) - QShift))
          (ss.take csz :: splitChunks csz f (ss.drop csz))
          (packBase (2 ^ (2 * r * Bbits)) (rr.take csz) ::
            (splitChunks csz f (rr.drop csz)).map (packBase (2 ^ (2 * r * Bbits))))
      rw [hqeq]
      simp only [splitChunks]
      rw [← hqeq, hmap_split]
      let A := (unpackDigits Qbits (ss.take csz).length qRem).map fun (d : Nat) => (d : Int) - QShift
      let B := (unpackDigits Qbits (ss.drop csz).length (qRem >>> ((ss.take csz).length * Qbits))).map
            fun (d : Nat) => (d : Int) - QShift
      have hlen_head : A.length = (ss.take csz).length := by simp [A, unpackDigits_length]
      have htake_eq : (A ++ B).take csz = A := by
        by_cases hle : csz ≤ ss.length
        · have hA : A.length = csz := by rw [hlen_head, htake_len]; omega
          exact List.take_left' hA
        · have h2 : (ss.drop csz).length = 0 := by rw [List.length_drop]; omega
          have hB : B = [] := by simp [B, h2, unpackDigits]
          rw [hB, List.append_nil]
          exact List.take_of_length_le (by rw [hlen_head, htake_len]; omega)
      have hdrop_eq : (A ++ B).drop csz = B := by
        by_cases hle : csz ≤ ss.length
        · have hA : A.length = csz := by rw [hlen_head, htake_len]; omega
          exact List.drop_left' hA
        · have h2 : (ss.drop csz).length = 0 := by rw [List.length_drop]; omega
          have hB : B = [] := by simp [B, h2, unpackDigits]
          rw [hB, List.append_nil]
          exact List.drop_eq_nil_of_le (by rw [hlen_head, htake_len]; omega)
      change checkPackedRowChunks Bbits r S Qbits QShift pI rowSumI qRem
          (ss.take csz :: splitChunks csz f (ss.drop csz))
          (packBase (2 ^ (2 * r * Bbits)) (rr.take csz) ::
            (splitChunks csz f (rr.drop csz)).map (packBase (2 ^ (2 * r * Bbits)))) =
        checkRowChunks Bbits r S pI rowSumI
          ((A ++ B).take csz :: splitChunks csz f ((A ++ B).drop csz))
          (ss.take csz :: splitChunks csz f (ss.drop csz))
          (packBase (2 ^ (2 * r * Bbits)) (rr.take csz) ::
            (splitChunks csz f (rr.drop csz)).map (packBase (2 ^ (2 * r * Bbits))))
      rw [htake_eq, hdrop_eq]
      unfold checkPackedRowChunks checkRowChunks
      rw [verifyPackedChunk_eq_verifyChunkProd]
      split
      · exact ih (ss.drop csz) (rr.drop csz) (qRem >>> ((ss.take csz).length * Qbits))
          (by simp [List.length_drop, rr, ss, hlen])
          (by have hle_ss : ss.length ≤ (f + 1) * csz := hfuel
              rw [List.length_drop]; rw [Nat.add_mul, Nat.one_mul] at hle_ss; omega)
      · rfl

private theorem checkPackedKroneckerRows_eq (Bbits r S Qbits QShift csz nf : Nat)
    (revList : List Nat) (sumList : List Int) (ps : List Nat) (ss : List Int) (qRows : List Nat)
    (hrev : revList.length = nf) (hsum : sumList.length = nf) (hcsz : 0 < csz) :
    checkPackedKroneckerRows Bbits r S Qbits QShift
      ((splitChunks csz (nf + 1) revList).map (packBase (2 ^ (2 * r * Bbits))))
      (splitChunks csz (nf + 1) sumList) ps ss qRows =
    checkKroneckerRows Bbits r S csz nf
      ((splitChunks csz (nf + 1) revList).map (packBase (2 ^ (2 * r * Bbits))))
      (splitChunks csz (nf + 1) sumList) ps ss (qRows.map (unpackIntRow Qbits QShift nf)) := by
  induction ps generalizing ss qRows with
  | nil =>
    cases ss <;> cases qRows <;> rfl
  | cons pI ps' ih =>
    cases ss with
    | nil => cases qRows <;> rfl
    | cons sI ss' =>
      cases qRows with
      | nil => rfl
      | cons qRow qs' =>
        simp only [List.map_cons]
        unfold checkPackedKroneckerRows checkKroneckerRows
        have hsz : (unpackIntRow Qbits QShift nf qRow).size = nf := by
          simp [unpackIntRow, unpackDigits_length]
        have htoList : (unpackIntRow Qbits QShift nf qRow).toList =
            (unpackDigits Qbits nf qRow).map fun (d : Nat) => (d : Int) - QShift := rfl
        have hfuel : sumList.length ≤ (nf + 1) * csz := by
          have : nf + 1 ≤ (nf + 1) * csz := Nat.le_mul_of_pos_right _ hcsz
          omega
        simp only [hsz, beq_self_eq_true, ↓reduceIte, htoList]
        have heq_row := checkPackedRowChunks_eq_checkRowChunks Bbits r S Qbits QShift csz pI sI
          (nf + 1) sumList revList qRow (by omega) hfuel hcsz
        rw [hsum] at heq_row
        rw [heq_row]
        split
        · exact ih ss' qs'
        · rfl

theorem evalBlock_lower_bound_of_packedKronecker {n : Nat} (hn8 : 8 ≤ n) (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) (fam nf : Nat) (idx : Nat → Nat)
    (hfam : fam = 0 ∨ fam = 2 ∨ fam = 4 ∨ fam = 6)
    (Bbits r S Qbits QShift csz : Nat) (fwdList qRows : List Nat)
    (hchk : checkKroneckerPsdPacked Bbits r S Qbits QShift csz nf fwdList qRows = true) :
    -((r * (famOverlapConst fam * S * S) : Nat) : Int) * (falling n 7 : Int) ≤
      sumListInt (injTuples n 8) (fun φ =>
        evalBlock ⟨fam, nf, idx, packedMatToArray Qbits QShift nf qRows⟩
          (inducedMask8 (by omega) c φ)) := by
  let b : FlagBlock := ⟨fam, nf, idx, packedMatToArray Qbits QShift nf qRows⟩
  change -((r * (famOverlapConst fam * S * S) : Nat) : Int) * (falling n 7 : Int) ≤
      sumListInt (injTuples n 8) (fun φ => evalBlock b (inducedMask8 (by omega) c φ))
  apply evalBlock_lower_bound_of_kronecker hn8 c hsym b hfam Bbits r S csz fwdList
  unfold checkKroneckerPsdPacked at hchk
  unfold checkKroneckerPsd
  have hQsz : b.Q.size = qRows.length := by simp [b, packedMatToArray]
  have hQto : b.Q.toList = qRows.map (unpackIntRow Qbits QShift nf) := rfl
  dsimp only [b] at hQsz hQto ⊢
  rw [hQsz]
  split at hchk
  · rename_i hcond
    simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨_hr, hcsz⟩, _hS⟩, _hB⟩, hfwd_len⟩, hq_len⟩ := hcond
    cases hv : validateFwdRows Bbits r S fwdList with
    | none => rw [hv] at hchk; cases hchk
    | some rs =>
      rcases rs with ⟨revList, sumList⟩
      rw [hv] at hchk
      dsimp only at hchk ⊢
      have ⟨hrev_len, hsum_len, _⟩ := validateFwdRows_spec Bbits r S fwdList revList sumList hv
      rw [hQto, ← checkPackedKroneckerRows_eq Bbits r S Qbits QShift csz nf revList sumList
            fwdList sumList qRows (by omega) (by omega) hcsz]
      exact hchk
  · cases hchk

def checkKroneckerPsdSlice (Bbits r S Qbits QShift csz nf start len : Nat)
    (fwdList qRows : List Nat) : Bool :=
  if decide (0 < r) && decide (0 < csz) && decide (0 < S) &&
     decide (r * ((2 * S) * (2 * S)) < 2 ^ Bbits) &&
     decide (fwdList.length == nf) && decide (qRows.length == nf) then
    match validateFwdRows Bbits r S fwdList with
    | none => false
    | some (revList, sumList) =>
      let fuel := nf + 1
      let stride := 2 ^ (2 * r * Bbits)
      let revChunks := (splitChunks csz fuel revList).map (packBase stride)
      let sumChunks := splitChunks csz fuel sumList
      checkPackedKroneckerRows Bbits r S Qbits QShift revChunks sumChunks
        ((fwdList.drop start).take len)
        ((sumList.drop start).take len)
        ((qRows.drop start).take len)
  else false

private theorem list_take_append_drop_take {α : Type} (xs : List α) (a b : Nat) :
    xs.take a ++ (xs.drop a).take b = xs.take (a + b) := by
  induction a generalizing xs with
  | zero => simp
  | succ a ih =>
    cases xs with
    | nil => simp
    | cons x xs' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_add]
      exact congrArg (x :: ·) (ih xs')

private theorem checkPackedKroneckerRows_append (Bbits r S Qbits QShift : Nat)
    (revChunks : List Nat) (sumChunks : List (List Int))
    (ps1 ps2 : List Nat) (ss1 ss2 : List Int) (qs1 qs2 : List Nat)
    (hps : ps1.length = ss1.length) (hpq : ps1.length = qs1.length) :
    checkPackedKroneckerRows Bbits r S Qbits QShift revChunks sumChunks
      (ps1 ++ ps2) (ss1 ++ ss2) (qs1 ++ qs2) =
    (checkPackedKroneckerRows Bbits r S Qbits QShift revChunks sumChunks ps1 ss1 qs1 &&
     checkPackedKroneckerRows Bbits r S Qbits QShift revChunks sumChunks ps2 ss2 qs2) := by
  induction ps1 generalizing ss1 qs1 with
  | nil =>
    cases ss1 with
    | nil =>
      cases qs1 with
      | nil => simp [checkPackedKroneckerRows]
      | cons _ _ => simp at hpq
    | cons _ _ => simp at hps
  | cons p ps1' ih =>
    cases ss1 with
    | nil => simp at hps
    | cons s ss1' =>
      cases qs1 with
      | nil => simp at hpq
      | cons q qs1' =>
        simp only [List.cons_append, checkPackedKroneckerRows]
        split
        · exact ih ss1' qs1' (by simp at hps; exact hps) (by simp at hpq; exact hpq)
        · rfl

theorem checkKroneckerPsdSlice_join (Bbits r S Qbits QShift csz nf start len1 len2 : Nat)
    (fwdList qRows : List Nat)
    (h1 : checkKroneckerPsdSlice Bbits r S Qbits QShift csz nf start len1 fwdList qRows = true)
    (h2 : checkKroneckerPsdSlice Bbits r S Qbits QShift csz nf (start + len1) len2 fwdList qRows = true) :
    checkKroneckerPsdSlice Bbits r S Qbits QShift csz nf start (len1 + len2) fwdList qRows = true := by
  unfold checkKroneckerPsdSlice at h1 h2 ⊢
  split at h1
  · rename_i hcond
    simp only [hcond, ↓reduceIte] at h2 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨_hr, _hcsz⟩, _hS⟩, _hB⟩, hfwd_len⟩, hq_len⟩ := hcond
    cases hv : validateFwdRows Bbits r S fwdList with
    | none => rw [hv] at h1; cases h1
    | some rs =>
      rcases rs with ⟨revList, sumList⟩
      rw [hv] at h1 h2
      dsimp only at h1 h2 ⊢
      have ⟨_, hsum_len, _⟩ := validateFwdRows_spec Bbits r S fwdList revList sumList hv
      have hsp : ∀ {α : Type} (xs : List α),
          (xs.drop start).take (len1 + len2) =
            (xs.drop start).take len1 ++ (xs.drop (start + len1)).take len2 := by
        intro α xs
        rw [← list_take_append_drop_take (xs.drop start) len1 len2, List.drop_drop]
      rw [hsp fwdList, hsp sumList, hsp qRows]
      rw [checkPackedKroneckerRows_append]
      · simp [h1, h2]
      · simp [List.length_take, List.length_drop, hfwd_len, hsum_len]
      · simp [List.length_take, List.length_drop, hfwd_len, hq_len]
  · cases h1

theorem checkKroneckerPsdPacked_of_full_slice (Bbits r S Qbits QShift csz nf : Nat)
    (fwdList qRows : List Nat)
    (h : checkKroneckerPsdSlice Bbits r S Qbits QShift csz nf 0 nf fwdList qRows = true) :
    checkKroneckerPsdPacked Bbits r S Qbits QShift csz nf fwdList qRows = true := by
  unfold checkKroneckerPsdSlice at h
  unfold checkKroneckerPsdPacked
  split at h
  · rename_i hcond
    simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨_hr, _hcsz⟩, _hS⟩, _hB⟩, hfwd_len⟩, hq_len⟩ := hcond
    cases hv : validateFwdRows Bbits r S fwdList with
    | none => rw [hv] at h; cases h
    | some rs =>
      rcases rs with ⟨revList, sumList⟩
      rw [hv] at h
      dsimp only at h ⊢
      have ⟨_, hsum_len, _⟩ := validateFwdRows_spec Bbits r S fwdList revList sumList hv
      have hf : (fwdList.drop 0).take nf = fwdList := by
        simp [List.take_of_length_le (by omega : fwdList.length ≤ nf)]
      have hs : (sumList.drop 0).take nf = sumList := by
        simp [List.take_of_length_le (by omega : sumList.length ≤ nf)]
      have hq : (qRows.drop 0).take nf = qRows := by
        simp [List.take_of_length_le (by omega : qRows.length ≤ nf)]
      rw [hf, hs, hq] at h
      exact h
  · cases h

end C89bRamseyK5
end
