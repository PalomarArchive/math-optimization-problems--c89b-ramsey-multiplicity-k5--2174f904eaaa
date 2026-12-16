module


@[expose] public section

namespace C89bRamseyK5


def sumListNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => f a + sumListNat t f

def sumListInt {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: t => f a + sumListInt t f

def sumFinNat (n : Nat) (f : Fin n → Nat) : Nat :=
  sumListNat (List.finRange n) f

def sumFinInt (n : Nat) (f : Fin n → Int) : Int :=
  sumListInt (List.finRange n) f

theorem sumListNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumListNat l (fun x => f x + g x) = sumListNat l f + sumListNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumListNat, ih]
    omega

theorem sumListNat_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    sumListNat l (fun x => c * f x) = c * sumListNat l f := by
  induction l with
  | nil => simp [sumListNat]
  | cons a t ih =>
    simp only [sumListNat, ih, Nat.mul_add]

theorem sumListNat_mul_right {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    sumListNat l (fun x => f x * c) = sumListNat l f * c := by
  induction l with
  | nil => simp [sumListNat]
  | cons a t ih =>
    simp only [sumListNat, ih, Nat.add_mul]

theorem sumListNat_const {α : Type} (l : List α) (c : Nat) :
    sumListNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumListNat]
  | cons a t ih =>
    simp only [sumListNat, ih, List.length_cons, Nat.succ_mul]
    omega

theorem sumListNat_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumListNat l f ≤ sumListNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [sumListNat]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumListNat_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    sumListNat l f = sumListNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumListNat]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumListNat_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    sumListNat l1 (fun a => sumListNat l2 (fun b => f a b)) =
    sumListNat l2 (fun b => sumListNat l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    simp only [sumListNat]
    induction l2 with
    | nil => rfl
    | cons b t2 ih2 => simp only [sumListNat, ← ih2, Nat.zero_add]
  | cons a t1 ih1 =>
    simp only [sumListNat, ih1, sumListNat_add]

theorem sumListInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x + g x) = sumListInt l f + sumListInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumListInt, ih]
    omega

theorem sumListInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x - g x) = sumListInt l f - sumListInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumListInt, ih]
    omega

theorem sumListInt_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumListInt l (fun x => c * f x) = c * sumListInt l f := by
  induction l with
  | nil => simp [sumListInt]
  | cons a t ih =>
    simp only [sumListInt, ih, Int.mul_add]

theorem sumListInt_mul_right {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumListInt l (fun x => f x * c) = sumListInt l f * c := by
  induction l with
  | nil => simp [sumListInt]
  | cons a t ih =>
    simp only [sumListInt, ih, Int.add_mul]

theorem sumListInt_const {α : Type} (l : List α) (c : Int) :
    sumListInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumListInt]
  | cons a t ih =>
    simp only [sumListInt, ih, List.length_cons, Int.natCast_add, Int.ofNat_one, Int.add_mul, Int.one_mul]
    omega

theorem sumListInt_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ sumListInt l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumListInt]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumListInt_le {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumListInt l f ≤ sumListInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumListInt]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumListInt_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) :
    sumListInt l f = sumListInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumListInt]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumListInt_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumListInt l1 (fun a => sumListInt l2 (fun b => f a b)) =
    sumListInt l2 (fun b => sumListInt l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    simp only [sumListInt]
    induction l2 with
    | nil => rfl
    | cons b t2 ih2 => simp only [sumListInt, ← ih2, Int.zero_add]
  | cons a t1 ih1 =>
    simp only [sumListInt, ih1, sumListInt_add]

theorem sumListInt_sq_nonneg {α : Type} (l : List α) (f : α → Int) :
    0 ≤ sumListInt l (fun a => sumListInt l (fun b => f a * f b)) := by
  have h1 : sumListInt l (fun a => sumListInt l (fun b => f a * f b)) =
      sumListInt l f * sumListInt l f := by
    have hstep : ∀ a ∈ l, sumListInt l (fun b => f a * f b) = f a * sumListInt l f :=
      fun a _ => sumListInt_mul_left (f a) l f
    rw [sumListInt_congr l _ _ hstep, sumListInt_mul_right]
  rw [h1]
  have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
    by_cases hz : 0 ≤ z
    · exact Int.mul_nonneg hz hz
    · have hzn : z ≤ 0 := by omega
      have : 0 ≤ (-z) * (-z) := Int.mul_nonneg (by omega) (by omega)
      have heq : (-z) * (-z) = z * z := by rw [Int.neg_mul_neg]
      omega
  exact hsq _

theorem sumListInt_ofNat {α : Type} (l : List α) (f : α → Nat) :
    sumListInt l (fun x => (f x : Int)) = (sumListNat l f : Int) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumListInt, sumListNat, ih, Int.natCast_add]

theorem sumListInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumListInt (l1 ++ l2) f = sumListInt l1 f + sumListInt l2 f := by
  induction l1 with
  | nil => simp [sumListInt]
  | cons a t ih =>
    simp only [List.cons_append, sumListInt, ih]
    omega

theorem sumListInt_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    sumListInt (l.flatMap g) f = sumListInt l (fun a => sumListInt (g a) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, sumListInt_append, sumListInt, ih]

theorem sumListInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumListInt (l.map g) f = sumListInt l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, sumListInt, ih]

theorem sumListInt_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    sumListInt l f = sumListInt (l.filter p) f + sumListInt (l.filter (fun x => !p x)) f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hp : p a <;> simp [hp, sumListInt, ih] <;> omega


def falling : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => n * falling (n - 1) k

def injFrom {α : Type} [DecidableEq α] : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k + 1, l => l.flatMap fun x => (injFrom k (l.erase x)).map (x :: ·)

def injTuples (n k : Nat) : List (List (Fin n)) :=
  injFrom k (List.finRange n)

theorem length_erase_of_mem {α : Type} [DecidableEq α] {l : List α} {x : α} (hx : x ∈ l) :
    (l.erase x).length = l.length - 1 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    by_cases h : a = x
    · subst h; simp
    · simp only [List.erase_cons_tail (show ¬(a == x) = true by simp [h]), List.length_cons]
      have hxt : x ∈ t := by
        cases hx with
        | head => exact absurd rfl h
        | tail _ h' => exact h'
      have hlen := ih hxt
      have htpos : 0 < t.length := List.length_pos_of_mem hxt
      omega

theorem injFrom_length {α : Type} [DecidableEq α] (k : Nat) (l : List α) :
    (injFrom k l).length = falling l.length k := by
  induction k generalizing l with
  | zero => simp [injFrom, falling]
  | succ k ih =>
    simp only [injFrom, falling, List.length_flatMap]
    have hsum : ∀ (xs : List α), (∀ x ∈ xs, x ∈ l) →
        (xs.map fun x => ((injFrom k (l.erase x)).map (x :: ·)).length).sum =
        xs.length * falling (l.length - 1) k := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons, Nat.succ_mul]
        have hrec := iht (fun x hx => hxs x (List.mem_cons_of_mem a hx))
        simp only [List.length_map] at hrec
        rw [ih (l.erase a), length_erase_of_mem (hxs a (List.mem_cons_self ..)), hrec]
        omega
    exact hsum l (fun _ hx => hx)

theorem injTuples_length (n k : Nat) :
    (injTuples n k).length = falling n k := by
  rw [injTuples, injFrom_length, List.length_finRange]

def eraseList {α : Type} [DecidableEq α] (l : List α) : List α → List α
  | [] => l
  | x :: xs => eraseList (l.erase x) xs

theorem injFrom_add {α : Type} [DecidableEq α] (a b : Nat) (l : List α) :
    injFrom (a + b) l =
      (injFrom a l).flatMap fun u => (injFrom b (eraseList l u)).map (u ++ ·) := by
  induction a generalizing l with
  | zero =>
    simp [injFrom, eraseList]
  | succ a ih =>
    have hsucc : a + 1 + b = (a + b) + 1 := by omega
    rw [hsucc]
    simp only [injFrom]
    rw [List.flatMap_assoc]
    congr 1; funext x
    rw [List.flatMap_map, ih (l.erase x)]
    rw [List.map_flatMap]
    congr 1; funext u
    simp only [eraseList, List.map_map]
    rfl


theorem erase_eq_filter_ne {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) (x : α) :
    l.erase x = l.filter (fun y => decide (y ≠ x)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : a = x
    · subst h
      simp only [List.erase_cons_head, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      symm
      rw [List.filter_eq_self]
      intro y hy
      simp only [decide_eq_true_eq]
      intro hyx; subst hyx; exact hnd.1 hy
    · simp only [List.erase_cons_tail (show ¬(a == x) = true by simp [h]), List.filter_cons,
        decide_eq_true_eq.mpr h, ↓reduceIte]
      rw [ih hnd.2]

theorem erase_filter_comm {α : Type} [DecidableEq α] (l : List α) (x : α) (p : α → Bool) :
    (l.filter p).erase x = (l.erase x).filter p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax
      cases hp : p a
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.erase_cons_head]
        have hnot : a ∉ t.filter p := by
          intro hmem
          have := (List.mem_filter.mp hmem).2
          rw [hp] at this; cases this
        exact List.erase_of_not_mem hnot
      · simp [hp, List.erase_cons_head]
    · have hne : ¬(a == x) = true := by simp [hax]
      cases hp : p a <;> simp [hp, List.erase_cons_tail hne, ih]

theorem injFrom_filter_all {α : Type} [DecidableEq α] (k : Nat) (l : List α) (p : α → Bool) :
    (injFrom k l).filter (fun xs => xs.all p) = injFrom k (l.filter p) := by
  induction k generalizing l with
  | zero => simp [injFrom]
  | succ k ih =>
    simp only [injFrom, List.filter_flatMap]
    suffices haux : ∀ (xs : List α),
        xs.flatMap (fun x => ((injFrom k (l.erase x)).map (x :: ·)).filter (fun ys => ys.all p)) =
        (xs.filter p).flatMap (fun x => (injFrom k ((l.filter p).erase x)).map (x :: ·)) from
      haux l
    intro xs
    induction xs with
    | nil => rfl
    | cons x t iht =>
      cases hpx : p x
      · simp only [List.flatMap_cons, List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
        have hempty : ((injFrom k (l.erase x)).map (x :: ·)).filter (fun ys => ys.all p) = [] := by
          rw [List.filter_eq_nil_iff]
          intro ys hys
          rw [List.mem_map] at hys
          rcases hys with ⟨zs, _, rfl⟩
          simp [hpx]
        rw [hempty, List.nil_append, iht]
      · simp only [List.flatMap_cons, List.filter_cons, hpx, ↓reduceIte, iht]
        congr 1
        rw [List.filter_map]
        have hcomp : ((fun ys : List α => ys.all p) ∘ (x :: ·)) = fun zs => zs.all p := by
          funext zs; simp [hpx]
        rw [hcomp, ih (l.erase x), ← erase_filter_comm]

theorem eraseList_nodup {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) (u : List α) :
    (eraseList l u).Nodup := by
  induction u generalizing l with
  | nil => exact hnd
  | cons x xs ih => exact ih (hnd.erase x)

theorem eraseList_eq_filter_not_mem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (u : List α) :
    eraseList l u = l.filter (fun y => !(u.contains y)) := by
  induction u generalizing l with
  | nil =>
    simp only [eraseList, List.contains_nil, Bool.not_false]
    symm; exact List.filter_eq_self.mpr fun _ _ => rfl
  | cons x xs ih =>
    simp only [eraseList]
    rw [ih (hnd.erase x), erase_eq_filter_ne hnd x, List.filter_filter]
    congr 1; funext y
    by_cases hxy : y = x
    · subst hxy; simp
    · simp [hxy]

theorem injFrom_filter_disjoint {α : Type} [DecidableEq α] (k : Nat) {l : List α} (hnd : l.Nodup)
    (u : List α) :
    (injFrom k l).filter (fun xs => xs.all (fun y => !(u.contains y))) =
    injFrom k (eraseList l u) := by
  rw [injFrom_filter_all, eraseList_eq_filter_not_mem hnd u]

theorem flag_sq_lower_bound (n t m : Nat) (W : Nat)
    (w : List (Fin n) → List (Fin n) → Int)
    (hw : ∀ θ α, -(W : Int) ≤ w θ α ∧ w θ α ≤ (W : Int)) :
    -((falling n t * falling (n - t) m * (falling (n - t) m - falling (n - t - m) m) : Nat) : Int) *
        ((W * W : Nat) : Int) ≤
      sumListInt (injTuples n (t + (m + m))) (fun φ =>
        w (φ.take t) ((φ.drop t).take m) * w (φ.take t) (φ.drop (t + m))) := by
  let l0 := List.finRange n
  have hnd0 : l0.Nodup := List.nodup_finRange n
  have hsq : 0 ≤ sumListInt (injFrom t l0) (fun θ =>
      sumListInt (injFrom m (eraseList l0 θ)) (fun α1 =>
        sumListInt (injFrom m (eraseList l0 θ)) (fun α2 => w θ α1 * w θ α2))) := by
    apply sumListInt_nonneg
    intro θ _
    exact sumListInt_sq_nonneg (injFrom m (eraseList l0 θ)) (fun α => w θ α)
  have hsplit :
      sumListInt (injFrom t l0) (fun θ =>
        sumListInt (injFrom m (eraseList l0 θ)) (fun α1 =>
          sumListInt (injFrom m (eraseList l0 θ)) (fun α2 => w θ α1 * w θ α2))) =
      sumListInt (injFrom t l0) (fun θ =>
        sumListInt (injFrom m (eraseList l0 θ)) (fun α1 =>
          sumListInt (injFrom m (eraseList (eraseList l0 θ) α1)) (fun α2 => w θ α1 * w θ α2))) +
      sumListInt (injFrom t l0) (fun θ =>
        sumListInt (injFrom m (eraseList l0 θ)) (fun α1 =>
          sumListInt ((injFrom m (eraseList l0 θ)).filter
            (fun α2 => !(α2.all (fun y => !(α1.contains y))))) (fun α2 => w θ α1 * w θ α2))) := by
    rw [← sumListInt_add]
    apply sumListInt_congr; intro θ _
    rw [← sumListInt_add]
    apply sumListInt_congr; intro α1 _
    rw [sumListInt_filter_split (injFrom m (eraseList l0 θ))
        (fun α2 => α2.all (fun y => !(α1.contains y)))]
    rw [injFrom_filter_disjoint m (eraseList_nodup hnd0 θ) α1]
  have hdisj :
      sumListInt (injFrom t l0) (fun θ =>
        sumListInt (injFrom m (eraseList l0 θ)) (fun α1 =>
          sumListInt (injFrom m (eraseList (eraseList l0 θ) α1)) (fun α2 => w θ α1 * w θ α2))) =
      sumListInt (injTuples n (t + (m + m))) (fun φ =>
        w (φ.take t) ((φ.drop t).take m) * w (φ.take t) (φ.drop (t + m))) := by
    unfold injTuples
    rw [injFrom_add t (m + m) l0, sumListInt_flatMap]
    apply sumListInt_congr; intro θ hθ
    rw [sumListInt_map, injFrom_add m m (eraseList l0 θ), sumListInt_flatMap]
    apply sumListInt_congr; intro α1 hα1
    rw [sumListInt_map]
    apply sumListInt_congr; intro α2 hα2
    have hlen : ∀ {k : Nat} {ls : List (Fin n)} {xs : List (Fin n)}, xs ∈ injFrom k ls → xs.length = k := by
      intro k; induction k with
      | zero => intro ls xs hxs; simp [injFrom] at hxs; subst hxs; rfl
      | succ k ih =>
        intro ls xs hxs
        simp only [injFrom, List.mem_flatMap, List.mem_map] at hxs
        rcases hxs with ⟨x, _, ys, hys, rfl⟩
        simp [ih hys]
    have hlt : θ.length = t := hlen hθ
    have hl1 : α1.length = m := hlen hα1
    have htake : (θ ++ (α1 ++ α2)).take t = θ := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hlt.symm), ← hlt, List.take_length]
    have hdrop1 : (θ ++ (α1 ++ α2)).drop t = α1 ++ α2 := by
      rw [← hlt, List.drop_left]
    have htake2 : (α1 ++ α2).take m = α1 := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hl1.symm), ← hl1, List.take_length]
    have hdrop2 : (θ ++ (α1 ++ α2)).drop (t + m) = α2 := by
      rw [← List.append_assoc, ← hlt, ← hl1, ← List.length_append, List.drop_left]
    rw [htake, hdrop1, htake2, hdrop2]
  have hprod_le : ∀ θ α1 α2, w θ α1 * w θ α2 ≤ ((W * W : Nat) : Int) := by
    intro θ α1 α2
    have h1 := hw θ α1
    have h2 := hw θ α2
    have habs : ∀ a b : Int, -(W : Int) ≤ a → a ≤ (W : Int) → -(W : Int) ≤ b → b ≤ (W : Int) →
        a * b ≤ (W : Int) * (W : Int) := by
      intro a b ha1 ha2 hb1 hb2
      have hnonneg1 : 0 ≤ ((W : Int) - a) * ((W : Int) - b) := Int.mul_nonneg (by omega) (by omega)
      have hnonneg2 : 0 ≤ ((W : Int) + a) * ((W : Int) + b) := Int.mul_nonneg (by omega) (by omega)
      have hsum : ((W : Int) - a) * ((W : Int) - b) + ((W : Int) + a) * ((W : Int) + b) =
          2 * ((W : Int) * (W : Int) + a * b) := by
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]; omega
      have hnonneg3 : 0 ≤ ((W : Int) - a) * ((W : Int) + b) := Int.mul_nonneg (by omega) (by omega)
      have hnonneg4 : 0 ≤ ((W : Int) + a) * ((W : Int) - b) := Int.mul_nonneg (by omega) (by omega)
      have hsum2 : ((W : Int) - a) * ((W : Int) + b) + ((W : Int) + a) * ((W : Int) - b) =
          2 * ((W : Int) * (W : Int) - a * b) := by
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]; omega
      omega
    rw [Int.natCast_mul]
    exact habs _ _ h1.1 h1.2 h2.1 h2.2
  have hlen_eraseList : ∀ {k : Nat} {ls : List (Fin n)} {u : List (Fin n)},
      u ∈ injFrom k ls → (eraseList ls u).length = ls.length - k := by
    intro k; induction k with
    | zero => intro ls u hu; simp [injFrom] at hu; subst hu; simp [eraseList]
    | succ k ih =>
      intro ls u hu
      simp only [injFrom, List.mem_flatMap, List.mem_map] at hu
      rcases hu with ⟨x, hx, ys, hys, rfl⟩
      simp only [eraseList]
      rw [ih hys, length_erase_of_mem hx]
      omega
  have hover_le :
      sumListInt (injFrom t l0) (fun θ =>
        sumListInt (injFrom m (eraseList l0 θ)) (fun α1 =>
          sumListInt ((injFrom m (eraseList l0 θ)).filter
            (fun α2 => !(α2.all (fun y => !(α1.contains y))))) (fun α2 => w θ α1 * w θ α2))) ≤
      ((falling n t * falling (n - t) m * (falling (n - t) m - falling (n - t - m) m) : Nat) : Int) *
        ((W * W : Nat) : Int) := by
    have hinner : ∀ θ ∈ injFrom t l0, ∀ α1 ∈ injFrom m (eraseList l0 θ),
        sumListInt ((injFrom m (eraseList l0 θ)).filter
            (fun α2 => !(α2.all (fun y => !(α1.contains y))))) (fun α2 => w θ α1 * w θ α2) ≤
        ((falling (n - t) m - falling (n - t - m) m : Nat) : Int) * ((W * W : Nat) : Int) := by
      intro θ hθ α1 hα1
      have hle1 : sumListInt ((injFrom m (eraseList l0 θ)).filter
            (fun α2 => !(α2.all (fun y => !(α1.contains y))))) (fun α2 => w θ α1 * w θ α2) ≤
          sumListInt ((injFrom m (eraseList l0 θ)).filter
            (fun α2 => !(α2.all (fun y => !(α1.contains y))))) (fun _ => ((W * W : Nat) : Int)) :=
        sumListInt_le _ _ _ (fun α2 _ => hprod_le θ α1 α2)
      rw [sumListInt_const] at hle1
      have hflt_len : ∀ {α : Type} (xs : List α) (p : α → Bool),
          (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
        intro α xs p; induction xs with
        | nil => rfl
        | cons a ts ihs => cases hp : p a <;> simp [hp] <;> omega
      have hfl := hflt_len (injFrom m (eraseList l0 θ)) (fun α2 => α2.all (fun y => !(α1.contains y)))
      rw [injFrom_filter_disjoint m (eraseList_nodup hnd0 θ) α1,
          injFrom_length, injFrom_length, hlen_eraseList hα1, hlen_eraseList hθ,
          List.length_finRange] at hfl
      have hlen_eq : ((injFrom m (eraseList l0 θ)).filter
          (fun α2 => !(α2.all (fun y => !(α1.contains y))))).length =
          falling (n - t) m - falling (n - t - m) m := by omega
      rw [hlen_eq] at hle1
      exact hle1
    have hmid : ∀ θ ∈ injFrom t l0,
        sumListInt (injFrom m (eraseList l0 θ)) (fun α1 =>
          sumListInt ((injFrom m (eraseList l0 θ)).filter
            (fun α2 => !(α2.all (fun y => !(α1.contains y))))) (fun α2 => w θ α1 * w θ α2)) ≤
        ((falling (n - t) m * (falling (n - t) m - falling (n - t - m) m) : Nat) : Int) *
          ((W * W : Nat) : Int) := by
      intro θ hθ
      have h1 := sumListInt_le _ _ _ (hinner θ hθ)
      rw [sumListInt_const, injFrom_length, hlen_eraseList hθ, List.length_finRange] at h1
      rw [Int.natCast_mul, Int.mul_assoc]
      exact h1
    have hout := sumListInt_le _ _ _ hmid
    rw [sumListInt_const, injFrom_length, List.length_finRange] at hout
    simp only [Int.natCast_mul, Int.mul_assoc] at hout ⊢
    exact hout
  rw [hsplit, hdisj] at hsq
  rw [Int.neg_mul]
  omega

end C89bRamseyK5
