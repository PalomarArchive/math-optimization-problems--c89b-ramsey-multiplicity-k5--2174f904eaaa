module

public import RamseyK5.FlagEval


@[expose] public section

namespace C89bRamseyK5


def packBase (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + B * packBase B as

def addLists : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addLists xs ys

def scaleList (c : Nat) : List Nat → List Nat :=
  List.map (c * ·)

def convNat : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, bs => addLists (scaleList a bs) (0 :: convNat as bs)

theorem packBase_append (B : Nat) (xs ys : List Nat) :
    packBase B (xs ++ ys) = packBase B xs + B ^ xs.length * packBase B ys := by
  induction xs with
  | nil => simp [packBase]
  | cons x xs ih =>
    simp only [List.cons_append, packBase, List.length_cons, ih, Nat.mul_add, Nat.pow_succ]
    have h1 : B * (B ^ xs.length * packBase B ys) = B ^ xs.length * B * packBase B ys := by
      rw [← Nat.mul_assoc, Nat.mul_comm B (B ^ xs.length)]
    rw [h1, Nat.add_assoc]

theorem packBase_lt (B : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < B) :
    packBase B xs < B ^ xs.length := by
  induction xs with
  | nil => simp [packBase]
  | cons x xs ih =>
    simp only [packBase, List.length_cons, Nat.pow_succ]
    have hx : x < B := h x (List.mem_cons_self ..)
    have hrest : packBase B xs < B ^ xs.length :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hmul : B * (packBase B xs + 1) ≤ B * B ^ xs.length :=
      Nat.mul_le_mul_left B hrest
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [Nat.mul_comm (B ^ xs.length) B]
    omega

theorem packBase_addLists (B : Nat) (xs ys : List Nat) :
    packBase B (addLists xs ys) = packBase B xs + packBase B ys := by
  induction xs generalizing ys with
  | nil => simp [addLists, packBase]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addLists, packBase]
    | cons y ys =>
      simp only [addLists, packBase, ih, Nat.mul_add]
      omega

theorem packBase_scaleList (B c : Nat) (xs : List Nat) :
    packBase B (scaleList c xs) = c * packBase B xs := by
  induction xs with
  | nil => simp [scaleList, packBase]
  | cons x xs ih =>
    simp only [scaleList, List.map_cons, packBase]
    change c * x + B * packBase B (scaleList c xs) = c * (x + B * packBase B xs)
    rw [ih, Nat.mul_add]
    have h1 : B * (c * packBase B xs) = c * (B * packBase B xs) := by
      rw [← Nat.mul_assoc, Nat.mul_comm B c, Nat.mul_assoc]
    rw [h1]

theorem packBase_convNat (B : Nat) (a b : List Nat) :
    packBase B (convNat a b) = packBase B a * packBase B b := by
  induction a with
  | nil => simp [convNat, packBase]
  | cons x xs ih =>
    simp only [convNat, packBase, packBase_addLists, packBase_scaleList, Nat.zero_add, ih,
      Nat.add_mul]
    rw [Nat.mul_assoc]

theorem addLists_getD (xs ys : List Nat) (k : Nat) :
    (addLists xs ys).getD k 0 = xs.getD k 0 + ys.getD k 0 := by
  induction xs generalizing ys k with
  | nil => simp [addLists]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addLists]
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys k'

theorem scaleList_getD (c : Nat) (xs : List Nat) (k : Nat) :
    (scaleList c xs).getD k 0 = c * xs.getD k 0 := by
  induction xs generalizing k with
  | nil => simp [scaleList]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

theorem addLists_length_le (xs ys : List Nat) :
    (addLists xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addLists]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addLists]
    | cons y ys =>
      simp only [addLists, List.length_cons]
      have := ih ys
      omega

theorem convNat_length_le (a b : List Nat) :
    (convNat a b).length ≤ a.length + b.length := by
  induction a with
  | nil => simp [convNat]
  | cons x xs ih =>
    simp only [convNat, List.length_cons]
    have h1 := addLists_length_le (scaleList x b) (0 :: convNat xs b)
    have h2 : (scaleList x b).length = b.length := List.length_map ..
    simp only [List.length_cons] at h1
    omega

theorem sumListNat_append (l1 l2 : List α) (f : α → Nat) :
    sumListNat (l1 ++ l2) f = sumListNat l1 f + sumListNat l2 f := by
  induction l1 with
  | nil => simp [sumListNat]
  | cons a t ih => simp only [List.cons_append, sumListNat, ih, Nat.add_assoc]

theorem sumListNat_map (l : List α) (g : α → β) (f : β → Nat) :
    sumListNat (l.map g) f = sumListNat l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumListNat, ih]

theorem sumListNat_zero_fn (l : List α) : sumListNat l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp only [sumListNat, Nat.zero_add, ih]

theorem list_range_succ_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc List.range (k + 2)
        = List.range (k + 1) ++ [k + 1] := List.range_succ
      _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := congrArg (· ++ [k + 1]) ih
      _ = 0 :: ((List.range k ++ [k]).map (· + 1)) := by simp [List.map_append]
      _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [← List.range_succ]

theorem convNat_getD (a b : List Nat) (d : Nat) :
    (convNat a b).getD d 0 =
      sumListNat (List.range (d + 1)) (fun i => a.getD i 0 * b.getD (d - i) 0) := by
  induction a generalizing d with
  | nil =>
    simp only [convNat, List.getD_nil]
    have hz : ∀ i ∈ List.range (d + 1), 0 * b.getD (d - i) 0 = 0 := fun _ _ => Nat.zero_mul _
    rw [sumListNat_congr _ _ _ hz, sumListNat_zero_fn]
  | cons x xs ih =>
    simp only [convNat, addLists_getD, scaleList_getD]
    cases d with
    | zero =>
      simp [sumListNat]
    | succ d' =>
      change x * b.getD (d' + 1) 0 + (convNat xs b).getD d' 0 = _
      rw [ih d', list_range_succ_cons (d' + 1), sumListNat, sumListNat_map]
      simp only [Nat.sub_zero]
      congr 1
      apply sumListNat_congr
      intro i _
      have hsub : d' + 1 - (i + 1) = d' - i := by omega
      rw [hsub]; rfl

theorem list_getD_lt_of_forall_mem {xs : List Nat} {M : Nat} (hM : 0 < M)
    (h : ∀ x ∈ xs, x < M) (i : Nat) : xs.getD i 0 < M := by
  by_cases hi : i < xs.length
  · rw [list_getD_eq_getElem xs i hi]
    exact h xs[i] (List.getElem_mem hi)
  · rw [list_getD_eq_default xs i (by omega)]
    exact hM

theorem convNat_mem_lt (a b : List Nat) (M B : Nat) (hM : 0 < M)
    (ha : ∀ x ∈ a, x < M) (hb : ∀ y ∈ b, y < M)
    (hB : a.length * (M * M) < B) :
    ∀ c ∈ convNat a b, c < B := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem hc
  rw [← list_getD_eq_getElem (convNat a b) d hd 0, convNat_getD]
  have hsplit : sumListNat (List.range (d + 1)) (fun i => a.getD i 0 * b.getD (d - i) 0) ≤
      a.length * (M * M) := by
    have haux : ∀ n : Nat,
        sumListNat (List.range n) (fun i => a.getD i 0 * b.getD (d - i) 0) ≤
        min n a.length * (M * M) := by
      intro n
      induction n with
      | zero => simp [sumListNat]
      | succ k ih =>
        rw [List.range_succ, sumListNat_append, sumListNat, sumListNat, Nat.add_zero]
        by_cases hk : k < a.length
        · have hterm : a.getD k 0 * b.getD (d - k) 0 ≤ M * M := by
            have h1 := list_getD_lt_of_forall_mem hM ha k
            have h2 := list_getD_lt_of_forall_mem hM hb (d - k)
            exact Nat.le_of_lt (Nat.mul_lt_mul'' h1 h2)
          have hmin : min (k + 1) a.length = min k a.length + 1 := by omega
          rw [hmin, Nat.add_mul, Nat.one_mul]
          omega
        · have hz : a.getD k 0 = 0 := list_getD_eq_default a k (by omega) 0
          rw [hz, Nat.zero_mul, Nat.add_zero]
          have hmin : min (k + 1) a.length = min k a.length := by omega
          rw [hmin]; exact ih
    have := haux (d + 1)
    have hmin : min (d + 1) a.length ≤ a.length := Nat.min_le_right ..
    exact Nat.le_trans this (Nat.mul_le_mul_right (M * M) hmin)
  omega

theorem packBase_div_mod (B : Nat) (hB : 0 < B) (xs : List Nat) (k : Nat)
    (hxs : ∀ x ∈ xs, x < B) :
    (packBase B xs / B ^ k) % B = xs.getD k 0 := by
  induction xs generalizing k with
  | nil => simp [packBase]
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [packBase, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
      have hx : x < B := hxs x (List.mem_cons_self ..)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ k' =>
      simp only [packBase, Nat.pow_succ', List.getD_cons_succ]
      rw [← Nat.div_div_eq_div_mul]
      have hx : x < B := hxs x (List.mem_cons_self ..)
      have hdiv : (x + B * packBase B xs) / B = packBase B xs := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.zero_add]
      rw [hdiv]
      exact ih k' (fun y hy => hxs y (List.mem_cons_of_mem x hy))

theorem list_getD_reverse (b : List Nat) (k : Nat) (hk : k < b.length) :
    b.reverse.getD (b.length - 1 - k) 0 = b.getD k 0 := by
  have hlen : b.reverse.length = b.length := List.length_reverse
  have hk1 : b.length - 1 - k < b.reverse.length := by omega
  rw [list_getD_eq_getElem b.reverse _ hk1, list_getD_eq_getElem b k hk]
  rw [List.getElem_reverse]
  congr 1; omega

theorem kronecker_dot_eq (B r M : Nat) (hr : 0 < r) (hM : 0 < M)
    (a b : List Nat) (ha_len : a.length = r) (hb_len : b.length = r)
    (ha : ∀ x ∈ a, x < M) (hb : ∀ y ∈ b, y < M)
    (hB : r * (M * M) < B) :
    ((packBase B a * packBase B b.reverse) / B ^ (r - 1)) % B =
      sumListNat (List.range r) (fun i => a.getD i 0 * b.getD i 0) := by
  have hBpos : 0 < B := by
    have : 0 < r * (M * M) := Nat.mul_pos hr (Nat.mul_pos hM hM)
    omega
  have hb_rev : ∀ y ∈ b.reverse, y < M := fun y hy => hb y (List.mem_reverse.mp hy)
  have hconv_lt := convNat_mem_lt a b.reverse M B hM ha hb_rev (by rw [ha_len]; exact hB)
  rw [← packBase_convNat B a b.reverse, packBase_div_mod B hBpos _ (r - 1) hconv_lt, convNat_getD]
  have hr1 : r - 1 + 1 = r := by omega
  rw [hr1]
  apply sumListNat_congr
  intro i hi
  have hir : i < r := List.mem_range.mp hi
  have hrev := list_getD_reverse b i (by omega)
  rw [hb_len] at hrev
  rw [hrev]


def unpackDigits (Bbits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | r + 1, x => (x &&& ((1 <<< Bbits) - 1)) :: unpackDigits Bbits r (x >>> Bbits)

theorem unpackDigits_length (Bbits r x : Nat) : (unpackDigits Bbits r x).length = r := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => simp [unpackDigits, ih]

theorem land_two_pow_sub_one (x k : Nat) : x &&& ((1 <<< k) - 1) = x % 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.and_two_pow_sub_one_eq_mod x k

theorem unpackDigits_getD (Bbits r x i : Nat) (hi : i < r) :
    (unpackDigits Bbits r x).getD i 0 = (x / 2 ^ (i * Bbits)) % 2 ^ Bbits := by
  induction r generalizing x i with
  | zero => omega
  | succ r ih =>
    cases i with
    | zero =>
      simp only [unpackDigits, List.getD_cons_zero, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
      exact land_two_pow_sub_one x Bbits
    | succ i' =>
      simp only [unpackDigits, List.getD_cons_succ]
      rw [ih (x >>> Bbits) i' (by omega), Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      rw [← Nat.pow_add, Nat.succ_mul, Nat.add_comm]

theorem unpackDigits_packBase (Bbits r x : Nat) (hx : x < 2 ^ (r * Bbits)) :
    packBase (2 ^ Bbits) (unpackDigits Bbits r x) = x := by
  induction r generalizing x with
  | zero =>
    simp only [Nat.zero_mul, Nat.pow_zero] at hx
    simp only [unpackDigits, packBase]; omega
  | succ r ih =>
    simp only [unpackDigits, packBase, land_two_pow_sub_one, Nat.shiftRight_eq_div_pow]
    have hlt : x / 2 ^ Bbits < 2 ^ (r * Bbits) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos Bbits), ← Nat.pow_add, ← Nat.succ_mul]
      exact hx
    rw [ih (x / 2 ^ Bbits) hlt]
    rw [Nat.add_comm, Nat.div_add_mod]

def checkAndRevRow (Bbits S : Nat) : Nat → Nat → Nat → Int → Option (Nat × Int)
  | 0, x, revAcc, sumAcc => if x == 0 then some (revAcc, sumAcc) else none
  | r + 1, x, revAcc, sumAcc =>
    let d := x &&& ((1 <<< Bbits) - 1)
    if d < 2 * S then
      checkAndRevRow Bbits S r (x >>> Bbits) ((revAcc <<< Bbits) + d)
        (sumAcc + ((d : Int) - (S : Int)))
    else none

theorem checkAndRevRow_spec (Bbits S r x revAcc revOut : Nat) (sAcc sOut : Int)
    (h : checkAndRevRow Bbits S r x revAcc sAcc = some (revOut, sOut)) :
    x < 2 ^ (r * Bbits) ∧
    (∀ d ∈ unpackDigits Bbits r x, d < 2 * S) ∧
    revOut = revAcc * 2 ^ (r * Bbits) + packBase (2 ^ Bbits) (unpackDigits Bbits r x).reverse ∧
    sOut = sAcc + sumListInt (unpackDigits Bbits r x) (fun d => (d : Int) - (S : Int)) := by
  induction r generalizing x revAcc sAcc with
  | zero =>
    unfold checkAndRevRow at h
    split at h
    · rename_i hx0
      have hx : x = 0 := beq_iff_eq.mp hx0
      cases h
      refine ⟨by simp [hx], fun d hd => by simp [unpackDigits] at hd, by simp [unpackDigits, packBase],
              by simp [unpackDigits, sumListInt]⟩
    · cases h
  | succ r ih =>
    unfold checkAndRevRow at h
    dsimp only at h
    split at h
    · rename_i hd_lt
      have ⟨hxt, hdt, hrev, hsum⟩ := ih _ _ _ h
      have hdiv : x >>> Bbits = x / 2 ^ Bbits := Nat.shiftRight_eq_div_pow x Bbits
      rw [hdiv] at hxt
      have hx_lt : x < 2 ^ ((r + 1) * Bbits) := by
        rw [Nat.succ_mul, Nat.pow_add]
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos Bbits)).mp hxt
      refine ⟨hx_lt, ?_, ?_, ?_⟩
      · intro d hd
        simp only [unpackDigits, List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact hd_lt
        · exact hdt d hd'
      · simp only [unpackDigits, List.reverse_cons, packBase_append, packBase, Nat.mul_zero, Nat.add_zero]
        have hlen : (unpackDigits Bbits r (x >>> Bbits)).reverse.length = r := by
          rw [List.length_reverse, unpackDigits_length]
        have hp : (2 ^ Bbits) ^ r = 2 ^ (r * Bbits) := by rw [← Nat.pow_mul, Nat.mul_comm]
        have hpow_succ : 2 ^ ((r + 1) * Bbits) = 2 ^ Bbits * 2 ^ (r * Bbits) := by
          rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
        rw [hlen, hp, hrev, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, ← hpow_succ]
        rw [Nat.add_assoc, Nat.add_comm ((x &&& ((1 <<< Bbits) - 1)) * 2 ^ (r * Bbits)),
            Nat.mul_comm (2 ^ (r * Bbits))]
      · simp only [unpackDigits, sumListInt]
        rw [hsum]; omega
    · cases h


theorem sumListInt_shifted_dot (S : Nat) (a b : List Nat) (hlen : a.length = b.length) :
    sumListInt (List.range a.length) (fun k => ((a.getD k 0 : Int) - S) * ((b.getD k 0 : Int) - S)) =
      (sumListNat (List.range a.length) (fun k => a.getD k 0 * b.getD k 0) : Int) -
      (S : Int) * (sumListInt a (fun d => (d : Int) - S) + sumListInt b (fun d => (d : Int) - S)) -
      (a.length : Int) * (S : Int) * (S : Int) := by
  have hsum_range : ∀ (xs : List Nat),
      sumListInt xs (fun d => (d : Int) - S) =
        sumListInt (List.range xs.length) (fun k => (xs.getD k 0 : Int) - S) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [sumListInt, List.length_cons]
      rw [list_range_succ_cons xs.length, sumListInt, sumListInt_map, ih]
      rfl
  rw [hsum_range a, hsum_range b, ← hlen]
  have hgen : ∀ n : Nat,
      sumListInt (List.range n) (fun k => ((a.getD k 0 : Int) - S) * ((b.getD k 0 : Int) - S)) =
        (sumListNat (List.range n) (fun k => a.getD k 0 * b.getD k 0) : Int) -
        (S : Int) * (sumListInt (List.range n) (fun k => (a.getD k 0 : Int) - S) +
                     sumListInt (List.range n) (fun k => (b.getD k 0 : Int) - S)) -
        (n : Int) * (S : Int) * (S : Int) := by
    intro n
    induction n with
    | zero => simp [sumListInt, sumListNat]
    | succ k ih =>
      rw [List.range_succ, sumListInt_append, sumListNat_append, sumListInt_append, sumListInt_append]
      simp only [sumListInt, sumListNat, Int.add_zero, Nat.add_zero, Int.natCast_add, ih]
      have hterm : ((a.getD k 0 : Int) - S) * ((b.getD k 0 : Int) - S) =
          ((a.getD k 0 * b.getD k 0 : Nat) : Int) -
          (S : Int) * (((a.getD k 0 : Int) - S) + ((b.getD k 0 : Int) - S)) -
          (S : Int) * (S : Int) := by
        rw [Int.natCast_mul]
        grind
      rw [hterm]
      grind
  exact hgen a.length

def verifyChunkProd (Bbits r S : Nat) (rowSumI : Int) :
    List Int → List Int → Nat → Bool
  | [], _, _ => true
  | _, [], _ => true
  | qij :: qs, rowSumJ :: sums, prod =>
    let shiftBits := (r - 1) * Bbits
    let mask := (1 <<< Bbits) - 1
    let strideBits := 2 * r * Bbits
    let dotN := (prod >>> shiftBits) &&& mask
    let expected : Int :=
      (dotN : Int) - (S : Int) * (rowSumI + rowSumJ) - (r : Int) * (S : Int) * (S : Int)
    if qij == expected then
      verifyChunkProd Bbits r S rowSumI qs sums (prod >>> strideBits)
    else false

def splitChunks (csz : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, xs => xs.take csz :: splitChunks csz fuel (xs.drop csz)

theorem splitChunks_flatten (csz fuel : Nat) (xs : List α)
    (_hcsz : 0 < csz) (hfuel : xs.length ≤ fuel * csz) :
    (splitChunks csz fuel xs).flatten = xs := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hfuel
  | succ f ih =>
    cases xs with
    | nil => rfl
    | cons x xs' =>
      simp only [splitChunks, List.flatten_cons]
      have hlen : ((x :: xs').drop csz).length ≤ f * csz := by
        simp only [List.length_drop, List.length_cons] at hfuel ⊢
        rw [Nat.add_mul, Nat.one_mul] at hfuel
        omega
      rw [ih ((x :: xs').drop csz) hlen, List.take_append_drop]

def checkRowChunks (Bbits r S : Nat) (pI : Nat) (rowSumI : Int) :
    List (List Int) → List (List Int) → List Nat → Bool
  | [], [], [] => true
  | qCh :: qRest, sCh :: sRest, rCh :: rRest =>
    if verifyChunkProd Bbits r S rowSumI qCh sCh (pI * rCh) then
      checkRowChunks Bbits r S pI rowSumI qRest sRest rRest
    else false
  | _, _, _ => false

def validateFwdRows (Bbits r S : Nat) : List Nat → Option (List Nat × List Int)
  | [] => some ([], [])
  | p :: ps =>
    match checkAndRevRow Bbits S r p 0 0 with
    | none => none
    | some (revP, sumP) =>
      match validateFwdRows Bbits r S ps with
      | none => none
      | some (revs, sums) => some (revP :: revs, sumP :: sums)

def checkKroneckerRows (Bbits r S csz nf : Nat)
    (revChunks : List Nat) (sumChunks : List (List Int)) :
    List Nat → List Int → List (Array Int) → Bool
  | [], [], [] => true
  | pI :: ps, sI :: ss, qArr :: qs =>
    if qArr.size == nf then
      let qChunks := splitChunks csz (nf + 1) qArr.toList
      if checkRowChunks Bbits r S pI sI qChunks sumChunks revChunks then
        checkKroneckerRows Bbits r S csz nf revChunks sumChunks ps ss qs
      else false
    else false
  | _, _, _ => false

def checkKroneckerPsd (Bbits r S csz nf : Nat) (fwdList : List Nat) (Q : Array (Array Int)) : Bool :=
  if decide (0 < r) && decide (0 < csz) && decide (0 < S) &&
     decide (r * ((2 * S) * (2 * S)) < 2 ^ Bbits) &&
     decide (fwdList.length == nf) && decide (Q.size == nf) then
    match validateFwdRows Bbits r S fwdList with
    | none => false
    | some (revList, sumList) =>
      let fuel := nf + 1
      let stride := 2 ^ (2 * r * Bbits)
      let revChunks := (splitChunks csz fuel revList).map (packBase stride)
      let sumChunks := splitChunks csz fuel sumList
      checkKroneckerRows Bbits r S csz nf revChunks sumChunks fwdList sumList Q.toList
  else false


private theorem verifyChunkProd_sound (Bbits r S : Nat) (hr : 0 < r) (hS : 0 < S)
    (hB : r * ((2 * S) * (2 * S)) < 2 ^ Bbits)
    (pI : Nat) (rowSumI : Int)
    (hpI_lt : pI < 2 ^ (r * Bbits))
    (hpI_dig : ∀ d ∈ unpackDigits Bbits r pI, d < 2 * S)
    (hsumI : rowSumI = sumListInt (unpackDigits Bbits r pI) (fun d => (d : Int) - S))
    (qCh : List Int) (sCh : List Int) (pJs : List Nat)
    (hlen1 : qCh.length = pJs.length) (hlen2 : sCh.length = pJs.length)
    (hpJs : ∀ j (hj : j < pJs.length),
      pJs[j] < 2 ^ (r * Bbits) ∧
      (∀ d ∈ unpackDigits Bbits r pJs[j], d < 2 * S) ∧
      sCh.getD j 0 = sumListInt (unpackDigits Bbits r pJs[j]) (fun d => (d : Int) - S))
    (hchk : verifyChunkProd Bbits r S rowSumI qCh sCh
      (pI * packBase (2 ^ (2 * r * Bbits)) (pJs.map fun pJ => packBase (2 ^ Bbits) (unpackDigits Bbits r pJ).reverse)) = true) :
    ∀ j (hj : j < pJs.length),
      qCh.getD j 0 =
        sumListInt (List.range r) (fun k =>
          (((unpackDigits Bbits r pI).getD k 0 : Int) - S) *
          (((unpackDigits Bbits r pJs[j]).getD k 0 : Int) - S)) := by
  induction pJs generalizing qCh sCh with
  | nil => intro j hj; simp at hj
  | cons pJ pRest ih =>
    cases qCh with
    | nil => simp at hlen1
    | cons q0 qRest =>
      cases sCh with
      | nil => simp at hlen2
      | cons s0 sRest =>
        have hlen1' : qRest.length = pRest.length := by simp at hlen1; exact hlen1
        have hlen2' : sRest.length = pRest.length := by simp at hlen2; exact hlen2
        have hJ0 := hpJs 0 (by simp)
        simp only [List.getElem_cons_zero, List.getD_cons_zero] at hJ0
        obtain ⟨hpJ_lt, hpJ_dig, hs0_eq⟩ := hJ0
        let B := 2 ^ Bbits
        let stride := 2 ^ (2 * r * Bbits)
        have hBpos : 0 < B := Nat.two_pow_pos Bbits
        have hstrPos : 0 < stride := Nat.two_pow_pos (2 * r * Bbits)
        let a := unpackDigits Bbits r pI
        let b := unpackDigits Bbits r pJ
        have ha_len : a.length = r := unpackDigits_length Bbits r pI
        have hb_len : b.length = r := unpackDigits_length Bbits r pJ
        have hpI_pack : packBase B a = pI := unpackDigits_packBase Bbits r pI hpI_lt
        let revJ := packBase B b.reverse
        let restPack := packBase stride (pRest.map fun x => packBase B (unpackDigits Bbits r x).reverse)
        have hprod_eq : pI * packBase stride ((pJ :: pRest).map fun x => packBase B (unpackDigits Bbits r x).reverse) =
            pI * revJ + stride * (pI * restPack) := by
          simp only [List.map_cons, packBase, Nat.mul_add]
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm pI stride, Nat.mul_assoc]
        have hslot_lt : pI * revJ < stride := by
          have hb_rev : ∀ y ∈ b.reverse, y < 2 * S := fun y hy => hpJ_dig y (List.mem_reverse.mp hy)
          have hconv_lt := convNat_mem_lt a b.reverse (2 * S) B (by omega) hpI_dig hb_rev (by rw [ha_len]; exact hB)
          have hconv_len : (convNat a b.reverse).length ≤ 2 * r := by
            have := convNat_length_le a b.reverse
            rw [ha_len, List.length_reverse, hb_len] at this; omega
          have hpack_lt := packBase_lt B (convNat a b.reverse) hconv_lt
          rw [packBase_convNat, hpI_pack] at hpack_lt
          have hpow : B ^ (convNat a b.reverse).length ≤ stride := by
            have h1 : B ^ (convNat a b.reverse).length ≤ B ^ (2 * r) :=
              Nat.pow_le_pow_right hBpos hconv_len
            have h2 : B ^ (2 * r) = stride := by
              dsimp only [B, stride]; rw [← Nat.pow_mul, Nat.mul_comm]
            rw [← h2]; exact h1
          exact Nat.lt_of_lt_of_le hpack_lt hpow
        rw [hprod_eq] at hchk
        unfold verifyChunkProd at hchk
        dsimp only at hchk
        split at hchk
        · rename_i hq0_eq
          have hq0_eq' : q0 = _ := beq_iff_eq.mp hq0_eq
          have htail_div : (pI * revJ + stride * (pI * restPack)) >>> (2 * r * Bbits) = pI * restPack := by
            rw [Nat.shiftRight_eq_div_pow]
            change (pI * revJ + stride * (pI * restPack)) / stride = pI * restPack
            rw [Nat.add_mul_div_left _ _ hstrPos, Nat.div_eq_of_lt hslot_lt, Nat.zero_add]
          rw [htail_div] at hchk
          have hhead_dot : (((pI * revJ + stride * (pI * restPack)) >>> ((r - 1) * Bbits)) &&& ((1 <<< Bbits) - 1)) =
              sumListNat (List.range r) (fun k => a.getD k 0 * b.getD k 0) := by
            rw [land_two_pow_sub_one, Nat.shiftRight_eq_div_pow]
            have hdiv_shift : (pI * revJ + stride * (pI * restPack)) / 2 ^ ((r - 1) * Bbits) =
                (pI * revJ) / 2 ^ ((r - 1) * Bbits) + 2 ^ ((r + 1) * Bbits) * (pI * restPack) := by
              have hsfac : stride = 2 ^ ((r - 1) * Bbits) * 2 ^ ((r + 1) * Bbits) := by
                dsimp only [stride]; rw [← Nat.pow_add]; congr 1
                have : (r - 1) * Bbits + (r + 1) * Bbits = 2 * r * Bbits := by
                  rw [← Nat.add_mul]; congr 1; omega
                exact this.symm
              rw [hsfac, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
            rw [hdiv_shift]
            have hmod_kill : ((pI * revJ) / 2 ^ ((r - 1) * Bbits) + 2 ^ ((r + 1) * Bbits) * (pI * restPack)) % 2 ^ Bbits =
                ((pI * revJ) / 2 ^ ((r - 1) * Bbits)) % 2 ^ Bbits := by
              have hfac2 : 2 ^ ((r + 1) * Bbits) = 2 ^ Bbits * 2 ^ (r * Bbits) := by
                rw [← Nat.pow_add, Nat.succ_mul, Nat.add_comm]
              rw [hfac2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
            rw [hmod_kill]
            have hpow_r1 : 2 ^ ((r - 1) * Bbits) = B ^ (r - 1) := by
              dsimp only [B]; rw [← Nat.pow_mul, Nat.mul_comm]
            rw [hpow_r1, ← hpI_pack]
            exact kronecker_dot_eq B r (2 * S) hr (by omega) a b ha_len hb_len hpI_dig hpJ_dig hB
          intro j hj
          cases j with
          | zero =>
            simp only [List.getD_cons_zero, List.getElem_cons_zero]
            rw [hq0_eq', hhead_dot, hsumI, hs0_eq]
            have hsh := sumListInt_shifted_dot S a b (by rw [ha_len, hb_len])
            rw [ha_len] at hsh
            exact hsh.symm
          | succ j' =>
            simp only [List.getD_cons_succ, List.getElem_cons_succ]
            apply ih qRest sRest hlen1' hlen2' (fun idx hidx => by
              have h' := hpJs (idx + 1) (by simp; exact hidx)
              simpa using h') hchk j' (by simp at hj; omega)
        · cases hchk

theorem validateFwdRows_spec (Bbits r S : Nat) (ps : List Nat) (revs : List Nat) (sums : List Int)
    (h : validateFwdRows Bbits r S ps = some (revs, sums)) :
    revs.length = ps.length ∧ sums.length = ps.length ∧
    ∀ j (hj : j < ps.length),
      ps[j] < 2 ^ (r * Bbits) ∧
      (∀ d ∈ unpackDigits Bbits r ps[j], d < 2 * S) ∧
      revs.getD j 0 = packBase (2 ^ Bbits) (unpackDigits Bbits r ps[j]).reverse ∧
      sums.getD j 0 = sumListInt (unpackDigits Bbits r ps[j]) (fun d => (d : Int) - S) := by
  induction ps generalizing revs sums with
  | nil =>
    unfold validateFwdRows at h; cases h
    exact ⟨rfl, rfl, fun j hj => by simp at hj⟩
  | cons p ps ih =>
    unfold validateFwdRows at h
    cases hc : checkAndRevRow Bbits S r p 0 0 with
    | none => rw [hc] at h; cases h
    | some rs =>
      rcases rs with ⟨revP, sumP⟩
      rw [hc] at h
      cases hv : validateFwdRows Bbits r S ps with
      | none => rw [hv] at h; cases h
      | some rss =>
        rcases rss with ⟨revRest, sumRest⟩
        rw [hv] at h; cases h
        have ⟨hpl, hpd, hpr, hps⟩ := checkAndRevRow_spec Bbits S r p 0 revP 0 sumP hc
        simp only [Nat.zero_mul, Nat.zero_add, Int.zero_add] at hpr hps
        have ⟨hl1, hl2, hrest⟩ := ih revRest sumRest hv
        refine ⟨by simp [hl1], by simp [hl2], fun j hj => ?_⟩
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getD_cons_zero]
          exact ⟨hpl, hpd, hpr, hps⟩
        | succ j' =>
          simp only [List.getElem_cons_succ, List.getD_cons_succ]
          exact hrest j' (by simp at hj; omega)

private theorem checkRowChunks_sound (Bbits r S csz : Nat) (hr : 0 < r) (hS : 0 < S) (_hcsz : 0 < csz)
    (hB : r * ((2 * S) * (2 * S)) < 2 ^ Bbits)
    (pI : Nat) (rowSumI : Int)
    (hpI_lt : pI < 2 ^ (r * Bbits))
    (hpI_dig : ∀ d ∈ unpackDigits Bbits r pI, d < 2 * S)
    (hsumI : rowSumI = sumListInt (unpackDigits Bbits r pI) (fun d => (d : Int) - S))
    (fuel : Nat) (qList : List Int) (sList : List Int) (pList : List Nat)
    (hlen1 : qList.length = pList.length) (hlen2 : sList.length = pList.length)
    (hfuel : pList.length ≤ fuel * csz)
    (hpList : ∀ j (hj : j < pList.length),
      pList[j] < 2 ^ (r * Bbits) ∧
      (∀ d ∈ unpackDigits Bbits r pList[j], d < 2 * S) ∧
      sList.getD j 0 = sumListInt (unpackDigits Bbits r pList[j]) (fun d => (d : Int) - S))
    (hchk : checkRowChunks Bbits r S pI rowSumI
      (splitChunks csz fuel qList) (splitChunks csz fuel sList)
      ((splitChunks csz fuel (pList.map fun pJ => packBase (2 ^ Bbits) (unpackDigits Bbits r pJ).reverse)).map
        (packBase (2 ^ (2 * r * Bbits)))) = true) :
    ∀ j (hj : j < pList.length),
      qList.getD j 0 =
        sumListInt (List.range r) (fun k =>
          (((unpackDigits Bbits r pI).getD k 0 : Int) - S) *
          (((unpackDigits Bbits r pList[j]).getD k 0 : Int) - S)) := by
  induction fuel generalizing qList sList pList with
  | zero =>
    intro j hj
    have hp0 : pList.length = 0 := by rw [Nat.zero_mul] at hfuel; omega
    omega
  | succ f ih =>
    cases pList with
    | nil => intro j hj; simp at hj
    | cons p0 pRest =>
      have hqne : qList ≠ [] := by intro h; rw [h] at hlen1; simp at hlen1
      have hsne : sList ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2
      rcases List.exists_cons_of_ne_nil hqne with ⟨q0, qRest, rfl⟩
      rcases List.exists_cons_of_ne_nil hsne with ⟨s0, sRest, rfl⟩
      change checkRowChunks Bbits r S pI rowSumI
        ((q0 :: qRest).take csz :: splitChunks csz f ((q0 :: qRest).drop csz))
        ((s0 :: sRest).take csz :: splitChunks csz f ((s0 :: sRest).drop csz))
        (packBase (2 ^ (2 * r * Bbits)) (((p0 :: pRest).map fun pJ => packBase (2 ^ Bbits) (unpackDigits Bbits r pJ).reverse).take csz) ::
          (splitChunks csz f (((p0 :: pRest).map fun pJ => packBase (2 ^ Bbits) (unpackDigits Bbits r pJ).reverse).drop csz)).map
            (packBase (2 ^ (2 * r * Bbits)))) = true at hchk
      unfold checkRowChunks at hchk
      split at hchk
      · rename_i hhead
        rw [← List.map_take] at hhead
        rw [← List.map_drop] at hchk
        have hlen_t1 : ((q0 :: qRest).take csz).length = ((p0 :: pRest).take csz).length := by
          simp only [List.length_take, hlen1]
        have hlen_t2 : ((s0 :: sRest).take csz).length = ((p0 :: pRest).take csz).length := by
          simp only [List.length_take, hlen2]
        have hhead_sound := verifyChunkProd_sound Bbits r S hr hS hB pI rowSumI hpI_lt hpI_dig hsumI
          ((q0 :: qRest).take csz) ((s0 :: sRest).take csz) ((p0 :: pRest).take csz) hlen_t1 hlen_t2
          (fun j hj => by
            have hj_lt : j < (p0 :: pRest).length := by
              rw [List.length_take] at hj; omega
            have hj_s : j < (s0 :: sRest).length := by omega
            have hjs : j < ((s0 :: sRest).take csz).length := by omega
            have hget_p : ((p0 :: pRest).take csz)[j]'hj = (p0 :: pRest)[j]'hj_lt := List.getElem_take
            have hget_s : ((s0 :: sRest).take csz).getD j 0 = (s0 :: sRest).getD j 0 := by
              rw [list_getD_eq_getElem _ j hjs, List.getElem_take, ← list_getD_eq_getElem _ j hj_s 0]
            rw [hget_p, hget_s]
            exact hpList j hj_lt) hhead
        have hlen_d1 : ((q0 :: qRest).drop csz).length = ((p0 :: pRest).drop csz).length := by
          simp only [List.length_drop, hlen1]
        have hlen_d2 : ((s0 :: sRest).drop csz).length = ((p0 :: pRest).drop csz).length := by
          simp only [List.length_drop, hlen2]
        have hfuel_d : ((p0 :: pRest).drop csz).length ≤ f * csz := by
          rw [List.length_drop]
          rw [Nat.add_mul, Nat.one_mul] at hfuel; omega
        have htail_sound := ih ((q0 :: qRest).drop csz) ((s0 :: sRest).drop csz) ((p0 :: pRest).drop csz)
          hlen_d1 hlen_d2 hfuel_d
          (fun j hj => by
            have hj_lt : csz + j < (p0 :: pRest).length := by
              rw [List.length_drop] at hj; omega
            have hj_s : csz + j < (s0 :: sRest).length := by omega
            have hjs : j < ((s0 :: sRest).drop csz).length := by omega
            have hget_p : ((p0 :: pRest).drop csz)[j]'hj = (p0 :: pRest)[csz + j]'hj_lt := List.getElem_drop
            have hget_s : ((s0 :: sRest).drop csz).getD j 0 = (s0 :: sRest).getD (csz + j) 0 := by
              rw [list_getD_eq_getElem _ j hjs, List.getElem_drop, ← list_getD_eq_getElem _ (csz + j) hj_s 0]
            rw [hget_p, hget_s]
            exact hpList (csz + j) hj_lt) hchk
        intro j hj
        by_cases hjc : j < csz
        · have hjt : j < ((p0 :: pRest).take csz).length := by rw [List.length_take]; omega
          have h := hhead_sound j hjt
          have hget_p : ((p0 :: pRest).take csz)[j]'hjt = (p0 :: pRest)[j]'hj := List.getElem_take
          have hj_q : j < (q0 :: qRest).length := by omega
          have hjq : j < ((q0 :: qRest).take csz).length := by omega
          have hget_q : ((q0 :: qRest).take csz).getD j 0 = (q0 :: qRest).getD j 0 := by
            rw [list_getD_eq_getElem _ j hjq, List.getElem_take, ← list_getD_eq_getElem _ j hj_q 0]
          rw [hget_p, hget_q] at h; exact h
        · have hjd : j - csz < ((p0 :: pRest).drop csz).length := by rw [List.length_drop]; omega
          have h := htail_sound (j - csz) hjd
          have hidx : csz + (j - csz) = j := by omega
          have hget_p : ((p0 :: pRest).drop csz)[j - csz]'hjd = (p0 :: pRest)[j]'hj := by
            rw [List.getElem_drop]; congr 1
          have hj_q : csz + (j - csz) < (q0 :: qRest).length := by omega
          have hjq : j - csz < ((q0 :: qRest).drop csz).length := by omega
          have hget_q : ((q0 :: qRest).drop csz).getD (j - csz) 0 = (q0 :: qRest).getD j 0 := by
            rw [list_getD_eq_getElem _ (j - csz) hjq, List.getElem_drop,
                ← list_getD_eq_getElem _ (csz + (j - csz)) hj_q 0, hidx]
          rw [hget_p, hget_q] at h; exact h
      · cases hchk

private theorem toArray_getD_int (xs : List Int) (i : Nat) :
    xs.toArray.getD i 0 = xs.getD i 0 := by
  by_cases hi : i < xs.length
  · have hsz : i < xs.toArray.size := hi
    simp only [Array.getD, hsz, ↓reduceDIte]
    rw [list_getD_eq_getElem xs i hi]
    rfl
  · have hsz : ¬ i < xs.toArray.size := hi
    simp only [Array.getD, hsz, ↓reduceDIte]
    rw [list_getD_eq_default xs i (by omega)]

theorem evalBlock_lower_bound_of_kronecker {n : Nat} (hn8 : 8 ≤ n) (c : Fin n → Fin n → Bool)
    (hsym : IsSymmetric c) (b : FlagBlock)
    (hfam : b.fam = 0 ∨ b.fam = 2 ∨ b.fam = 4 ∨ b.fam = 6)
    (Bbits r S csz : Nat) (fwdList : List Nat)
    (hchk : checkKroneckerPsd Bbits r S csz b.nf fwdList b.Q = true) :
    -((r * (famOverlapConst b.fam * S * S) : Nat) : Int) * (falling n 7 : Int) ≤
      sumListInt (injTuples n 8) (fun φ => evalBlock b (inducedMask8 (by omega) c φ)) := by
  unfold checkKroneckerPsd at hchk
  split at hchk
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨hr, hcsz⟩, hS⟩, hB⟩, hfwd_len⟩, hQ_size⟩ := hcond
    cases hv : validateFwdRows Bbits r S fwdList with
    | none => rw [hv] at hchk; cases hchk
    | some rs =>
      rcases rs with ⟨revList, sumList⟩
      rw [hv] at hchk
      have ⟨hrev_len, hsum_len, hval⟩ := validateFwdRows_spec Bbits r S fwdList revList sumList hv
      have hrev_eq : revList = fwdList.map (fun pJ => packBase (2 ^ Bbits) (unpackDigits Bbits r pJ).reverse) := by
        apply List.ext_getElem (by simp [hrev_len])
        intro j h1 h2
        rw [List.getElem_map, ← list_getD_eq_getElem revList j h1 0]
        exact (hval j (by omega)).2.2.1
      let L : List (Array Int) := (List.range r).map fun k =>
        (fwdList.map fun p => ((unpackDigits Bbits r p).getD k 0 : Int) - (S : Int)).toArray
      have hL_len : L.length = r := by simp [L]
      have hW : ∀ col ∈ L, ∀ i, -(S : Int) ≤ col.getD i 0 ∧ col.getD i 0 ≤ (S : Int) := by
        intro col hcol i
        simp only [L, List.mem_map, List.mem_range] at hcol
        rcases hcol with ⟨k, hk, rfl⟩
        by_cases hi : i < fwdList.length
        · have hi_map : i < (fwdList.map fun p => ((unpackDigits Bbits r p).getD k 0 : Int) - S).length := by
            rw [List.length_map]; exact hi
          rw [toArray_getD_int, list_getD_eq_getElem _ i hi_map, List.getElem_map]
          have hdig := (hval i hi).2.1
          have hlt := list_getD_lt_of_forall_mem (by omega : 0 < 2 * S) hdig k
          omega
        · have hi_map : (fwdList.map fun p => ((unpackDigits Bbits r p).getD k 0 : Int) - S).length ≤ i := by
            rw [List.length_map]; omega
          rw [toArray_getD_int, list_getD_eq_default _ i hi_map]; omega
      have hQ_all : ∀ i (hi : i < b.nf) j (hj : j < b.nf),
          (b.Q.getD i #[]).getD j 0 =
            sumListInt (List.range r) (fun k =>
              (((unpackDigits Bbits r (fwdList[i]'(by omega))).getD k 0 : Int) - S) *
              (((unpackDigits Bbits r (fwdList[j]'(by omega))).getD k 0 : Int) - S)) := by
        dsimp only at hchk
        rw [hrev_eq] at hchk
        have hrows : ∀ (ps : List Nat) (ss : List Int) (qs : List (Array Int))
            (hl1 : ps.length = qs.length) (_hl2 : ss.length = qs.length),
            (∀ idx (hidx : idx < ps.length),
              ps[idx] < 2 ^ (r * Bbits) ∧
              (∀ d ∈ unpackDigits Bbits r ps[idx], d < 2 * S) ∧
              ss.getD idx 0 = sumListInt (unpackDigits Bbits r ps[idx]) (fun d => (d : Int) - S)) →
            checkKroneckerRows Bbits r S csz b.nf
              ((splitChunks csz (b.nf + 1) (fwdList.map fun pJ => packBase (2 ^ Bbits) (unpackDigits Bbits r pJ).reverse)).map
                (packBase (2 ^ (2 * r * Bbits))))
              (splitChunks csz (b.nf + 1) sumList) ps ss qs = true →
            ∀ idx (hidx : idx < qs.length) j (hj : j < b.nf),
              (qs[idx]'hidx).getD j 0 =
                sumListInt (List.range r) (fun k =>
                  (((unpackDigits Bbits r (ps[idx]'(by omega))).getD k 0 : Int) - S) *
                  (((unpackDigits Bbits r (fwdList[j]'(by omega))).getD k 0 : Int) - S)) := by
          intro ps ss qs
          induction ps generalizing ss qs with
          | nil => intro hl _ _ _ idx hidx; simp at hl; omega
          | cons pI ps' ih =>
            intro hl1 hl2 hps_ok hrc
            cases ss with
            | nil => simp at hl1 hl2; omega
            | cons sI ss' =>
              cases qs with
              | nil => simp at hl1
              | cons qArr qs' =>
                unfold checkKroneckerRows at hrc
                split at hrc
                · rename_i hqsz
                  have hqsz' : qArr.size = b.nf := beq_iff_eq.mp hqsz
                  dsimp only at hrc
                  split at hrc
                  · rename_i hrow_ok
                    have hp0 := hps_ok 0 (by simp)
                    simp only [List.getElem_cons_zero, List.getD_cons_zero] at hp0
                    have hfuel_le : fwdList.length ≤ (b.nf + 1) * csz := by
                      have : b.nf + 1 ≤ (b.nf + 1) * csz := Nat.le_mul_of_pos_right _ hcsz
                      omega
                    have hrow_sound := checkRowChunks_sound Bbits r S csz hr hS hcsz hB pI sI
                      hp0.1 hp0.2.1 hp0.2.2 (b.nf + 1) qArr.toList sumList fwdList
                      (by simp [Array.length_toList, hqsz', hfwd_len])
                      (by omega) hfuel_le
                      (fun j hj => ⟨(hval j hj).1, (hval j hj).2.1, (hval j hj).2.2.2⟩) hrow_ok
                    intro idx hidx j hj
                    cases idx with
                    | zero =>
                      simp only [List.getElem_cons_zero]
                      have hjq : j < qArr.size := by omega
                      have hget : qArr.getD j 0 = qArr.toList.getD j 0 := by
                        simp only [Array.getD, hjq, ↓reduceDIte]
                        rw [list_getD_eq_getElem qArr.toList j (by simp [hjq])]
                        rfl
                      rw [hget]
                      exact hrow_sound j (by omega)
                    | succ idx' =>
                      simp only [List.getElem_cons_succ]
                      exact ih ss' qs' (by simp at hl1; omega) (by simp at hl2; omega)
                        (fun k hk => by
                          have h := hps_ok (k + 1) (by simp; exact hk)
                          simp only [List.getElem_cons_succ, List.getD_cons_succ] at h
                          exact h)
                        hrc idx' (by simp at hidx; omega) j hj
                  · cases hrc
                · cases hrc
        have hres := hrows fwdList sumList b.Q.toList
          (by simp [hfwd_len, hQ_size]) (by simp [hsum_len, hfwd_len, hQ_size])
          (fun idx hidx => ⟨(hval idx hidx).1, (hval idx hidx).2.1, (hval idx hidx).2.2.2⟩) hchk
        intro i hi j hj
        have hgetQ : b.Q.getD i #[] = b.Q.toList[i]'(by simp [hQ_size, hi]) := by
          have hiQ : i < b.Q.size := by omega
          simp only [Array.getD, hiQ, ↓reduceDIte]; rfl
        rw [hgetQ]
        exact hres i (by simp [hQ_size, hi]) j hj
      have hfac : ∀ i j, i < b.nf → j < b.nf →
          (b.Q.getD i #[]).getD j 0 = sumListInt L (fun col => col.getD i 0 * col.getD j 0) := by
        intro i j hi hj
        rw [hQ_all i hi j hj]
        simp only [L, sumListInt_map]
        apply sumListInt_congr
        intro k _
        have hi' : i < fwdList.length := by omega
        have hj' : j < fwdList.length := by omega
        have hi_map : i < (fwdList.map fun p => ((unpackDigits Bbits r p).getD k 0 : Int) - S).length := by
          rw [List.length_map]; exact hi'
        have hj_map : j < (fwdList.map fun p => ((unpackDigits Bbits r p).getD k 0 : Int) - S).length := by
          rw [List.length_map]; exact hj'
        rw [toArray_getD_int, toArray_getD_int,
            list_getD_eq_getElem _ i hi_map, list_getD_eq_getElem _ j hj_map,
            List.getElem_map, List.getElem_map]
      have hlb := evalBlock_lower_bound hn8 c hsym b hfam L S hW hfac
      rw [hL_len] at hlb
      exact hlb
  · cases hchk

end C89bRamseyK5
end
