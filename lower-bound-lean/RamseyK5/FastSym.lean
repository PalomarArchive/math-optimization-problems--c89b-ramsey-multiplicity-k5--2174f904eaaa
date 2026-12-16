module

public import RamseyK5.FlagEval


@[expose] public section

namespace C89bRamseyK5


def complement8 (g : Nat) : Nat :=
  relabel8 g [0, 1, 2, 3, 4, 5, 6, 7] true

theorem complement8_lt (g : Nat) : complement8 g < 2 ^ 28 :=
  relabel8_lt g _ true

theorem hasEdge_complement8 (g : Nat) {i j : Nat} (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
    hasEdge (complement8 g) i j = !(hasEdge g i j) := by
  unfold complement8
  rw [hasEdge_relabel8 g [0, 1, 2, 3, 4, 5, 6, 7] true hi hj hij]
  have hget : ∀ k, k < 8 → ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).getD k 0 = k := by
    intro k hk; match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | _ + 8, hk => omega
  rw [hget i hi, hget j hj]
  cases hasEdge g i j <;> rfl

theorem relabel8_true_eq_complement8 (g : Nat) {p : List Nat} (hp : p ∈ allPerms8) :
    relabel8 g p true = relabel8 (complement8 g) p false := by
  obtain ⟨hl, hnd, hlt⟩ := (allPerms8_mem_iff p).mp hp
  apply mask8_eq_of_hasEdge (relabel8_lt _ _ _) (relabel8_lt _ _ _)
  intro i j hi hj hij
  rw [hasEdge_relabel8 g p true hi hj (by omega),
      hasEdge_relabel8 (complement8 g) p false hi hj (by omega)]
  have hpi : p.getD i 0 < 8 := by
    rw [list_getD_eq_getElem p i (by omega)]; exact hlt _ (List.getElem_mem (by omega))
  have hpj : p.getD j 0 < 8 := by
    rw [list_getD_eq_getElem p j (by omega)]; exact hlt _ (List.getElem_mem (by omega))
  have hpne : p.getD i 0 ≠ p.getD j 0 := by
    rw [list_getD_eq_getElem p i (by omega), list_getD_eq_getElem p j (by omega)]
    intro heq
    have := nodup_getElem_inj hnd (by omega) (by omega) heq
    omega
  rw [hasEdge_complement8 g hpi hpj hpne]
  cases hasEdge g (p.getD i 0) (p.getD j 0) <;> rfl

def halfSym8 (F : Nat → Int) (g : Nat) : Int :=
  sumListInt allPerms8 fun p => F (relabel8 g p false)

theorem sym8_eq_halfSym8_add_comp (F : Nat → Int) (g : Nat) :
    sym8 F g = halfSym8 F g + halfSym8 F (complement8 g) := by
  unfold sym8 halfSym8
  rw [sumListInt_add allPerms8]
  exact congrArg (sumListInt allPerms8 (fun p => F (relabel8 g p false)) + ·)
    (sumListInt_congr allPerms8 _ _ fun p hp => by rw [relabel8_true_eq_complement8 g hp])

theorem halfSym8_add (F1 F2 : Nat → Int) (g : Nat) :
    halfSym8 (fun x => F1 x + F2 x) g = halfSym8 F1 g + halfSym8 F2 g := by
  unfold halfSym8
  rw [sumListInt_add]


def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: t => if x < a then x :: a :: t else a :: insertNat x t

def sortNat : List Nat → List Nat
  | [] => []
  | x :: t => insertNat x (sortNat t)

def IsStrictIncNat : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ IsStrictIncNat (b :: t)

theorem insertNat_mem (x : Nat) (l : List Nat) (y : Nat) :
    y ∈ insertNat x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertNat]
  | cons a t ih =>
    unfold insertNat
    by_cases h : x < a
    · simp [h]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun | .inl ha => .inr (.inl ha) | .inr (.inl hx) => .inl hx | .inr (.inr ht) => .inr (.inr ht),
             fun | .inl hx => .inr (.inl hx) | .inr (.inl ha) => .inl ha | .inr (.inr ht) => .inr (.inr ht)⟩

theorem sortNat_mem (l : List Nat) (y : Nat) : y ∈ sortNat l ↔ y ∈ l := by
  induction l with
  | nil => simp [sortNat]
  | cons a t ih => simp only [sortNat, insertNat_mem, List.mem_cons, ih]

theorem insertNat_length (x : Nat) (l : List Nat) : (insertNat x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a t ih => unfold insertNat; by_cases h : x < a <;> simp [h, ih]

theorem sortNat_length (l : List Nat) : (sortNat l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sortNat, insertNat_length, ih]

theorem insertNat_strictInc {x : Nat} {l : List Nat}
    (hl : IsStrictIncNat l) (hnot : x ∉ l) : IsStrictIncNat (insertNat x l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    unfold insertNat
    have hxa : x ≠ a := fun h => hnot (by rw [h]; exact List.mem_cons_self ..)
    have hxt : x ∉ t := fun h => hnot (List.mem_cons_of_mem a h)
    by_cases h : x < a
    · simp only [h, ↓reduceIte]; exact ⟨h, hl⟩
    · simp only [h, ↓reduceIte]
      have hax : a < x := by omega
      cases t with
      | nil => exact ⟨hax, trivial⟩
      | cons b t' =>
        unfold insertNat
        by_cases hxb : x < b
        · simp only [hxb, ↓reduceIte]; exact ⟨hax, hxb, hl.2⟩
        · simp only [hxb, ↓reduceIte]
          refine ⟨hl.1, ?_⟩
          have hsub := ih hl.2 hxt
          unfold insertNat at hsub; simp only [hxb, ↓reduceIte] at hsub
          exact hsub

theorem sortNat_strictInc {l : List Nat} (hnd : l.Nodup) : IsStrictIncNat (sortNat l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    exact insertNat_strictInc (ih hnd.2) (fun hm => hnd.1 ((sortNat_mem t a).mp hm))

theorem strictIncNat_head_lt_mem {a : Nat} {t : List Nat}
    (hs : IsStrictIncNat (a :: t)) {x : Nat} (hx : x ∈ t) : a < x := by
  induction t generalizing a with
  | nil => cases hx
  | cons b t' ih =>
    cases hx with
    | head => exact hs.1
    | tail _ h' => exact Nat.lt_trans hs.1 (ih hs.2 h')

theorem strictIncNat_nodup {l : List Nat} (hs : IsStrictIncNat l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons]
    refine ⟨fun hat => by have := strictIncNat_head_lt_mem hs hat; omega, ?_⟩
    cases t with | nil => simp | cons _ _ => exact ih hs.2

theorem strictIncNat_eq_of_mem_iff {l1 l2 : List Nat}
    (h1 : IsStrictIncNat l1) (h2 : IsStrictIncNat l2) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ => cases (heq b).mpr (List.mem_cons_self ..)
  | cons a t1 ih =>
    cases l2 with
    | nil => cases (heq a).mp (List.mem_cons_self ..)
    | cons b t2 =>
      have hab : a = b := by
        cases (heq a).mp (List.mem_cons_self ..) with
        | head => rfl
        | tail _ ha2 =>
          cases (heq b).mpr (List.mem_cons_self ..) with
          | head => rfl
          | tail _ hb1 =>
            have := strictIncNat_head_lt_mem h1 hb1
            have := strictIncNat_head_lt_mem h2 ha2
            omega
      subst hab; congr 1
      have ht1 : IsStrictIncNat t1 := by cases t1 with | nil => trivial | cons _ _ => exact h1.2
      have ht2 : IsStrictIncNat t2 := by cases t2 with | nil => trivial | cons _ _ => exact h2.2
      apply ih ht1 ht2
      intro x; constructor
      · intro hxt1
        have hxa : x ≠ a := fun h => by subst h; have := strictIncNat_head_lt_mem h1 hxt1; omega
        cases (heq x).mp (List.mem_cons_of_mem a hxt1) with
        | head => exact absurd rfl hxa
        | tail _ h' => exact h'
      · intro hxt2
        have hxa : x ≠ a := fun h => by subst h; have := strictIncNat_head_lt_mem h2 hxt2; omega
        cases (heq x).mpr (List.mem_cons_of_mem a hxt2) with
        | head => exact absurd rfl hxa
        | tail _ h' => exact h'

def sublistsInc : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: t => (sublistsInc k t).map (a :: ·) ++ sublistsInc (k + 1) t

theorem sublistsInc_mem_iff (k : Nat) {ls : List Nat} (hls : IsStrictIncNat ls) (s : List Nat) :
    s ∈ sublistsInc k ls ↔ s.length = k ∧ IsStrictIncNat s ∧ ∀ x ∈ s, x ∈ ls := by
  induction k generalizing ls s with
  | zero =>
    simp only [sublistsInc, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, trivial, fun _ h => by cases h⟩
    · rintro ⟨hl, _, _⟩; exact List.eq_nil_of_length_eq_zero hl
  | succ k ih =>
    induction ls generalizing s with
    | nil =>
      simp only [sublistsInc, List.not_mem_nil, false_iff]
      rintro ⟨hl, _, hsub⟩
      cases s with
      | nil => cases hl
      | cons x _ => cases hsub x (List.mem_cons_self ..)
    | cons a t iht =>
      have ht_inc : IsStrictIncNat t := by cases t with | nil => trivial | cons _ _ => exact hls.2
      simp only [sublistsInc, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | hs)
        · obtain ⟨hul, hui, hus⟩ := (ih ht_inc u).mp hu
          refine ⟨by simp [hul], ?_, ?_⟩
          · cases u with
            | nil => trivial
            | cons b u' => exact ⟨strictIncNat_head_lt_mem hls (hus b (List.mem_cons_self ..)), hui⟩
          · intro x hx
            cases hx with
            | head => exact List.mem_cons_self ..
            | tail _ h' => exact List.mem_cons_of_mem a (hus x h')
        · obtain ⟨hsl, hsi, hss⟩ := (iht ht_inc s).mp hs
          exact ⟨hsl, hsi, fun x hx => List.mem_cons_of_mem a (hss x hx)⟩
      · rintro ⟨hsl, hsi, hss⟩
        cases s with
        | nil => cases hsl
        | cons x u =>
          have hxa_or := hss x (List.mem_cons_self ..)
          cases hxa_or with
          | head =>
            left
            have hu_inc : IsStrictIncNat u := by cases u with | nil => trivial | cons _ _ => exact hsi.2
            refine ⟨u, (ih ht_inc u).mpr ⟨by simp at hsl; omega, hu_inc, ?_⟩, rfl⟩
            intro y hy
            have hy_mem := hss y (List.mem_cons_of_mem a hy)
            cases hy_mem with
            | head => have := strictIncNat_head_lt_mem hsi hy; omega
            | tail _ h' => exact h'
          | tail _ hxt =>
            right
            refine (iht ht_inc (x :: u)).mpr ⟨hsl, hsi, ?_⟩
            intro y hy
            cases hy with
            | head => exact hxt
            | tail _ hyu =>
              have hy_mem := hss y (List.mem_cons_of_mem x hyu)
              cases hy_mem with
              | head =>
                have hax := strictIncNat_head_lt_mem hls hxt
                have hxy := strictIncNat_head_lt_mem hsi hyu
                omega
              | tail _ h' => exact h'

theorem sublistsInc_nodup (k : Nat) {ls : List Nat} (hls : IsStrictIncNat ls) :
    (sublistsInc k ls).Nodup := by
  induction k generalizing ls with
  | zero => simp [sublistsInc]
  | succ k ih =>
    induction ls with
    | nil => simp [sublistsInc]
    | cons a t iht =>
      have ht_inc : IsStrictIncNat t := by cases t with | nil => trivial | cons _ _ => exact hls.2
      simp only [sublistsInc]
      apply nodup_append_of
      · exact nodup_map_of_inj_on (ih ht_inc) (fun _ _ _ _ h => (List.cons.inj h).2)
      · exact iht ht_inc
      · intro s h1 h2
        rw [List.mem_map] at h1
        rcases h1 with ⟨u, _, rfl⟩
        obtain ⟨_, _, hsub⟩ := (sublistsInc_mem_iff (k + 1) ht_inc (a :: u)).mp h2
        have ha_t := hsub a (List.mem_cons_self ..)
        have := strictIncNat_head_lt_mem hls ha_t
        omega

theorem sumListInt_injFrom_partition (k : Nat) {ls : List Nat} (hls : IsStrictIncNat ls)
    (f : List Nat → Int) :
    sumListInt (injFrom k ls) f =
    sumListInt (sublistsInc k ls) (fun s => sumListInt (injFrom k s) f) := by
  rw [← sumListInt_flatMap]
  have hnd1 : (injFrom k ls).Nodup := injFrom_nodup k (strictIncNat_nodup hls)
  have hnd2 : ((sublistsInc k ls).flatMap (fun s => injFrom k s)).Nodup := by
    apply nodup_flatMap_of (sublistsInc_nodup k hls)
    · intro s hs
      exact injFrom_nodup k (strictIncNat_nodup ((sublistsInc_mem_iff k hls s).mp hs).2.1)
    · intro s1 hs1 s2 hs2 hne u h1 h2
      obtain ⟨hl1, hi1, _⟩ := (sublistsInc_mem_iff k hls s1).mp hs1
      obtain ⟨hl2, hi2, _⟩ := (sublistsInc_mem_iff k hls s2).mp hs2
      obtain ⟨hul, hund, hus1⟩ := (injFrom_mem_iff k (strictIncNat_nodup hi1) u).mp h1
      obtain ⟨_, _, hus2⟩ := (injFrom_mem_iff k (strictIncNat_nodup hi2) u).mp h2
      have hsame : ∀ s, s.length = k → IsStrictIncNat s → (∀ x ∈ u, x ∈ s) → sortNat u = s := by
        intro s hsl hsi hus
        apply strictIncNat_eq_of_mem_iff (sortNat_strictInc hund) hsi
        intro x; rw [sortNat_mem]; constructor
        · exact hus x
        · intro hxs
          by_cases hxu : x ∈ u
          · exact hxu
          · have hsub' : ∀ y ∈ u, y ∈ s.erase x := fun y hy =>
              (List.mem_erase_of_ne (fun h => hxu (by rw [← h]; exact hy))).mpr (hus y hy)
            have hle := nodup_length_le_of_subset hund ((strictIncNat_nodup hsi).erase x) hsub'
            have her := length_erase_of_mem hxs
            have hpos := List.length_pos_of_mem hxs
            omega
      exact hne ((hsame s1 hl1 hi1 hus1).symm.trans (hsame s2 hl2 hi2 hus2))
  apply sumListInt_eq_of_nodup_equiv hnd1 hnd2
  intro u
  rw [injFrom_mem_iff k (strictIncNat_nodup hls) u, List.mem_flatMap]
  constructor
  · rintro ⟨hul, hund, hus⟩
    refine ⟨sortNat u, (sublistsInc_mem_iff k hls (sortNat u)).mpr
      ⟨by rw [sortNat_length, hul], sortNat_strictInc hund, fun x hx => hus x ((sortNat_mem u x).mp hx)⟩, ?_⟩
    exact (injFrom_mem_iff k (strictIncNat_nodup (sortNat_strictInc hund)) u).mpr
      ⟨hul, hund, fun x hx => (sortNat_mem u x).mpr hx⟩
  · rintro ⟨s, hs, hu⟩
    obtain ⟨_, hsi, hss⟩ := (sublistsInc_mem_iff k hls s).mp hs
    obtain ⟨hul, hund, hus⟩ := (injFrom_mem_iff k (strictIncNat_nodup hsi) u).mp hu
    exact ⟨hul, hund, fun x hx => hss x (hus x hx)⟩

theorem erase_strictIncNat {ls : List Nat} (hls : IsStrictIncNat ls) (x : Nat) :
    IsStrictIncNat (ls.erase x) := by
  induction ls with
  | nil => trivial
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax; simp only [List.erase_cons_head]
      cases t with | nil => trivial | cons _ _ => exact hls.2
    · have hne : ¬(a == x) = true := by simp [hax]
      rw [List.erase_cons_tail hne]
      have ht_inc : IsStrictIncNat t := by cases t with | nil => trivial | cons _ _ => exact hls.2
      have hrec := ih ht_inc
      cases he : t.erase x with
      | nil => trivial
      | cons b t' =>
        rw [he] at hrec
        have hb : b ∈ t := List.mem_of_mem_erase (by rw [he]; exact List.mem_cons_self ..)
        exact ⟨strictIncNat_head_lt_mem hls hb, hrec⟩

theorem eraseList_strictIncNat {ls : List Nat} (hls : IsStrictIncNat ls) (u : List Nat) :
    IsStrictIncNat (eraseList ls u) := by
  induction u generalizing ls with
  | nil => exact hls
  | cons x t ih => exact ih (erase_strictIncNat hls x)

theorem eraseList_eq_of_mem_iff {ls u1 u2 : List Nat} (hls : IsStrictIncNat ls)
    (heq : ∀ x, x ∈ u1 ↔ x ∈ u2) :
    eraseList ls u1 = eraseList ls u2 := by
  apply strictIncNat_eq_of_mem_iff (eraseList_strictIncNat hls u1) (eraseList_strictIncNat hls u2)
  intro x
  rw [eraseList_eq_filter_not_mem (strictIncNat_nodup hls) u1,
      eraseList_eq_filter_not_mem (strictIncNat_nodup hls) u2,
      List.mem_filter, List.mem_filter]
  simp only [Bool.not_eq_true']
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    cases hc : u2.contains x with
    | false => rfl
    | true =>
      have hm1 : x ∈ u1 := (heq x).mpr (List.contains_iff_mem.mp hc)
      rw [List.contains_iff_mem.mpr hm1] at hn; cases hn
  · rintro ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    cases hc : u1.contains x with
    | false => rfl
    | true =>
      have hm2 : x ∈ u2 := (heq x).mp (List.contains_iff_mem.mp hc)
      rw [List.contains_iff_mem.mpr hm2] at hn; cases hn

theorem range8_strictIncNat : IsStrictIncNat (List.range 8) := by
  change IsStrictIncNat [0, 1, 2, 3, 4, 5, 6, 7]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩


def maskOf4 (g : Nat) (l : List Nat) : Nat :=
  subMask4 g (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0)

def maskOf23 (g : Nat) (θ α : List Nat) : Nat :=
  subMask5 g (θ.getD 0 0) (θ.getD 1 0) (α.getD 0 0) (α.getD 1 0) (α.getD 2 0)

def maskOf42 (g : Nat) (θ α : List Nat) : Nat :=
  subMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (α.getD 0 0) (α.getD 1 0)

def maskOf61 (g : Nat) (θ : List Nat) (u : Nat) : Nat :=
  subMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) * 64 +
  nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) u

theorem flagMask0_relabel8 (g : Nat) {p : List Nat} (_hp : p ∈ allPerms8) :
    flagMask 0 (relabel8 g p false) false = maskOf4 g (p.take 4) ∧
    flagMask 0 (relabel8 g p false) true = maskOf4 g (p.drop 4) := by
  have he (i j : Nat) (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
      hasEdge (relabel8 g p false) i j = hasEdge g (p.getD i 0) (p.getD j 0) := by
    rw [hasEdge_relabel8 g p false hi hj hij, Bool.false_xor]
  constructor
  · change subMask4 (relabel8 g p false) 0 1 2 3 = maskOf4 g (p.take 4)
    unfold maskOf4 subMask4
    rw [getD_take_eq _ p 4 0 (by omega), getD_take_eq _ p 4 1 (by omega),
        getD_take_eq _ p 4 2 (by omega), getD_take_eq _ p 4 3 (by omega),
        he 0 1 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
        he 1 2 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
        he 1 3 (by omega) (by omega) (by omega), he 2 3 (by omega) (by omega) (by omega)]
  · change subMask4 (relabel8 g p false) 4 5 6 7 = maskOf4 g (p.drop 4)
    unfold maskOf4 subMask4
    rw [getD_drop_eq _ p 4 0, getD_drop_eq _ p 4 1, getD_drop_eq _ p 4 2, getD_drop_eq _ p 4 3,
        he 4 5 (by omega) (by omega) (by omega), he 4 6 (by omega) (by omega) (by omega),
        he 5 6 (by omega) (by omega) (by omega), he 4 7 (by omega) (by omega) (by omega),
        he 5 7 (by omega) (by omega) (by omega), he 6 7 (by omega) (by omega) (by omega)]

theorem flagMask2_relabel8 (g : Nat) {p : List Nat} (_hp : p ∈ allPerms8) :
    flagMask 2 (relabel8 g p false) false = maskOf23 g (p.take 2) ((p.drop 2).take 3) ∧
    flagMask 2 (relabel8 g p false) true = maskOf23 g (p.take 2) (p.drop 5) := by
  have he (i j : Nat) (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
      hasEdge (relabel8 g p false) i j = hasEdge g (p.getD i 0) (p.getD j 0) := by
    rw [hasEdge_relabel8 g p false hi hj hij, Bool.false_xor]
  constructor
  · change subMask5 (relabel8 g p false) 0 1 2 3 4 = maskOf23 g (p.take 2) ((p.drop 2).take 3)
    unfold maskOf23 subMask5 subMask4
    rw [getD_take_eq _ p 2 0 (by omega), getD_take_eq _ p 2 1 (by omega),
        getD_take_eq _ (p.drop 2) 3 0 (by omega), getD_take_eq _ (p.drop 2) 3 1 (by omega),
        getD_take_eq _ (p.drop 2) 3 2 (by omega),
        getD_drop_eq _ p 2 0, getD_drop_eq _ p 2 1, getD_drop_eq _ p 2 2,
        he 0 1 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
        he 1 2 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
        he 1 3 (by omega) (by omega) (by omega), he 2 3 (by omega) (by omega) (by omega),
        he 0 4 (by omega) (by omega) (by omega), he 1 4 (by omega) (by omega) (by omega),
        he 2 4 (by omega) (by omega) (by omega), he 3 4 (by omega) (by omega) (by omega)]
  · change subMask5 (relabel8 g p false) 0 1 5 6 7 = maskOf23 g (p.take 2) (p.drop 5)
    unfold maskOf23 subMask5 subMask4
    rw [getD_take_eq _ p 2 0 (by omega), getD_take_eq _ p 2 1 (by omega),
        getD_drop_eq _ p 5 0, getD_drop_eq _ p 5 1, getD_drop_eq _ p 5 2,
        he 0 1 (by omega) (by omega) (by omega), he 0 5 (by omega) (by omega) (by omega),
        he 1 5 (by omega) (by omega) (by omega), he 0 6 (by omega) (by omega) (by omega),
        he 1 6 (by omega) (by omega) (by omega), he 5 6 (by omega) (by omega) (by omega),
        he 0 7 (by omega) (by omega) (by omega), he 1 7 (by omega) (by omega) (by omega),
        he 5 7 (by omega) (by omega) (by omega), he 6 7 (by omega) (by omega) (by omega)]

theorem flagMask4_relabel8 (g : Nat) {p : List Nat} (_hp : p ∈ allPerms8) :
    flagMask 4 (relabel8 g p false) false = maskOf42 g (p.take 4) ((p.drop 4).take 2) ∧
    flagMask 4 (relabel8 g p false) true = maskOf42 g (p.take 4) (p.drop 6) := by
  have he (i j : Nat) (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
      hasEdge (relabel8 g p false) i j = hasEdge g (p.getD i 0) (p.getD j 0) := by
    rw [hasEdge_relabel8 g p false hi hj hij, Bool.false_xor]
  constructor
  · change subMask6 (relabel8 g p false) 0 1 2 3 4 5 = maskOf42 g (p.take 4) ((p.drop 4).take 2)
    unfold maskOf42 subMask6 subMask5 subMask4
    rw [getD_take_eq _ p 4 0 (by omega), getD_take_eq _ p 4 1 (by omega),
        getD_take_eq _ p 4 2 (by omega), getD_take_eq _ p 4 3 (by omega),
        getD_take_eq _ (p.drop 4) 2 0 (by omega), getD_take_eq _ (p.drop 4) 2 1 (by omega),
        getD_drop_eq _ p 4 0, getD_drop_eq _ p 4 1,
        he 0 1 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
        he 1 2 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
        he 1 3 (by omega) (by omega) (by omega), he 2 3 (by omega) (by omega) (by omega),
        he 0 4 (by omega) (by omega) (by omega), he 1 4 (by omega) (by omega) (by omega),
        he 2 4 (by omega) (by omega) (by omega), he 3 4 (by omega) (by omega) (by omega),
        he 0 5 (by omega) (by omega) (by omega), he 1 5 (by omega) (by omega) (by omega),
        he 2 5 (by omega) (by omega) (by omega), he 3 5 (by omega) (by omega) (by omega),
        he 4 5 (by omega) (by omega) (by omega)]
  · change subMask6 (relabel8 g p false) 0 1 2 3 6 7 = maskOf42 g (p.take 4) (p.drop 6)
    unfold maskOf42 subMask6 subMask5 subMask4
    rw [getD_take_eq _ p 4 0 (by omega), getD_take_eq _ p 4 1 (by omega),
        getD_take_eq _ p 4 2 (by omega), getD_take_eq _ p 4 3 (by omega),
        getD_drop_eq _ p 6 0, getD_drop_eq _ p 6 1,
        he 0 1 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
        he 1 2 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
        he 1 3 (by omega) (by omega) (by omega), he 2 3 (by omega) (by omega) (by omega),
        he 0 6 (by omega) (by omega) (by omega), he 1 6 (by omega) (by omega) (by omega),
        he 2 6 (by omega) (by omega) (by omega), he 3 6 (by omega) (by omega) (by omega),
        he 0 7 (by omega) (by omega) (by omega), he 1 7 (by omega) (by omega) (by omega),
        he 2 7 (by omega) (by omega) (by omega), he 3 7 (by omega) (by omega) (by omega),
        he 6 7 (by omega) (by omega) (by omega)]

theorem flagMask6_relabel8 (g : Nat) {p : List Nat} (_hp : p ∈ allPerms8) :
    flagMask 6 (relabel8 g p false) false = maskOf61 g (p.take 6) (p.getD 6 0) ∧
    flagMask 6 (relabel8 g p false) true = maskOf61 g (p.take 6) (p.getD 7 0) := by
  have he (i j : Nat) (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
      hasEdge (relabel8 g p false) i j = hasEdge g (p.getD i 0) (p.getD j 0) := by
    rw [hasEdge_relabel8 g p false hi hj hij, Bool.false_xor]
  constructor
  · change subMask6 (relabel8 g p false) 0 1 2 3 4 5 * 64 + nbhdMask6 (relabel8 g p false) 0 1 2 3 4 5 6 =
        maskOf61 g (p.take 6) (p.getD 6 0)
    unfold maskOf61 subMask6 subMask5 subMask4 nbhdMask6
    rw [getD_take_eq _ p 6 0 (by omega), getD_take_eq _ p 6 1 (by omega),
        getD_take_eq _ p 6 2 (by omega), getD_take_eq _ p 6 3 (by omega),
        getD_take_eq _ p 6 4 (by omega), getD_take_eq _ p 6 5 (by omega),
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
  · change subMask6 (relabel8 g p false) 0 1 2 3 4 5 * 64 + nbhdMask6 (relabel8 g p false) 0 1 2 3 4 5 7 =
        maskOf61 g (p.take 6) (p.getD 7 0)
    unfold maskOf61 subMask6 subMask5 subMask4 nbhdMask6
    rw [getD_take_eq _ p 6 0 (by omega), getD_take_eq _ p 6 1 (by omega),
        getD_take_eq _ p 6 2 (by omega), getD_take_eq _ p 6 3 (by omega),
        getD_take_eq _ p 6 4 (by omega), getD_take_eq _ p 6 5 (by omega),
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

theorem halfSym8_t0_eq (b : FlagBlock) (hfam : b.fam = 0)
    (hinv : ∀ g (s u : List Nat), IsStrictIncNat s → s.length = 4 →
      u ∈ injFrom 4 s → b.idx (maskOf4 g u) = b.idx (maskOf4 g s))
    (g : Nat) :
    halfSym8 (evalBlock b) g =
      576 * sumListInt (sublistsInc 4 (List.range 8)) (fun s =>
        let s2 := eraseList (List.range 8) s
        let i := b.idx (maskOf4 g s)
        let j := b.idx (maskOf4 g s2)
        if i < b.nf && j < b.nf then (b.Q.getD i #[]).getD j 0 else 0) := by
  unfold halfSym8 allPerms8
  have h44 : (8 : Nat) = 4 + 4 := rfl
  rw [h44, injFrom_add 4 4 (List.range 8), sumListInt_flatMap]
  rw [sumListInt_injFrom_partition 4 range8_strictIncNat]
  rw [← sumListInt_mul_left]
  apply sumListInt_congr; intro s hs
  obtain ⟨hsl, hsi, hss⟩ := (sublistsInc_mem_iff 4 range8_strictIncNat s).mp hs
  have hsnd := strictIncNat_nodup hsi
  have hcomp_inc := eraseList_strictIncNat range8_strictIncNat s
  have hcomp_len : (eraseList (List.range 8) s).length = 4 := by
    have h1 : ∀ {k : Nat} {ls u : List Nat}, u ∈ injFrom k ls → (eraseList ls u).length = ls.length - k := by
      intro k; induction k with
      | zero => intro ls u hu; simp [injFrom] at hu; subst hu; simp [eraseList]
      | succ k ih =>
        intro ls u hu; simp only [injFrom, List.mem_flatMap, List.mem_map] at hu
        rcases hu with ⟨x, hx, ys, hys, rfl⟩
        simp only [eraseList]; rw [ih hys, length_erase_of_mem hx]; omega
    have hs_inj : s ∈ injFrom 4 (List.range 8) :=
      (injFrom_mem_iff 4 List.nodup_range s).mpr ⟨hsl, hsnd, hss⟩
    rw [h1 hs_inj, List.length_range]
  have hinner : ∀ u ∈ injFrom 4 s,
      sumListInt ((injFrom 4 (eraseList (List.range 8) u)).map (fun v => u ++ v))
        (fun p => evalBlock b (relabel8 g p false)) =
      24 * (let i := b.idx (maskOf4 g s); let j := b.idx (maskOf4 g (eraseList (List.range 8) s));
            if i < b.nf && j < b.nf then (b.Q.getD i #[]).getD j 0 else 0) := by
    intro u hu
    obtain ⟨hul, hund, hus⟩ := (injFrom_mem_iff 4 hsnd u).mp hu
    have hu_mem_iff : ∀ x, x ∈ u ↔ x ∈ s := by
      intro x; constructor
      · exact hus x
      · intro hxs; by_cases hxu : x ∈ u
        · exact hxu
        · have hsub' : ∀ y ∈ u, y ∈ s.erase x := fun y hy =>
            (List.mem_erase_of_ne (fun h => hxu (by rw [← h]; exact hy))).mpr (hus y hy)
          have hle := nodup_length_le_of_subset hund (hsnd.erase x) hsub'
          have her := length_erase_of_mem hxs; have hpos := List.length_pos_of_mem hxs; omega
    have her_eq : eraseList (List.range 8) u = eraseList (List.range 8) s :=
      eraseList_eq_of_mem_iff range8_strictIncNat hu_mem_iff
    rw [her_eq, sumListInt_map]
    have hconst : ∀ v ∈ injFrom 4 (eraseList (List.range 8) s),
        evalBlock b (relabel8 g (u ++ v) false) =
        (let i := b.idx (maskOf4 g s); let j := b.idx (maskOf4 g (eraseList (List.range 8) s));
         if i < b.nf && j < b.nf then (b.Q.getD i #[]).getD j 0 else 0) := by
      intro v hv
      have hp_mem : u ++ v ∈ allPerms8 := by
        unfold allPerms8; rw [h44, injFrom_add 4 4 (List.range 8), List.mem_flatMap]
        refine ⟨u, (injFrom_mem_iff 4 List.nodup_range u).mpr ⟨hul, hund, fun x hx => hss x (hus x hx)⟩, ?_⟩
        rw [her_eq, List.mem_map]; exact ⟨v, hv, rfl⟩
      unfold evalBlock; rw [hfam]
      have hfm := flagMask0_relabel8 g hp_mem
      rw [hfm.1, hfm.2]
      have htk : (u ++ v).take 4 = u := by
        rw [List.take_append_of_le_length (by omega), ← hul, List.take_length]
      have hdr : (u ++ v).drop 4 = v := by rw [← hul, List.drop_left]
      rw [htk, hdr, hinv g s u hsi hsl hu, hinv g (eraseList (List.range 8) s) v hcomp_inc hcomp_len hv]
    rw [sumListInt_congr _ _ _ hconst, sumListInt_const, injFrom_length, hcomp_len]
    rfl
  rw [sumListInt_congr _ _ _ hinner, sumListInt_const, injFrom_length, hsl]
  change (24 : Int) * (24 * _) = 576 * _
  rw [← Int.mul_assoc]; rfl

theorem length_eraseList_of_injFrom {k : Nat} {ls u : List Nat} (hu : u ∈ injFrom k ls) :
    (eraseList ls u).length = ls.length - k := by
  induction k generalizing ls u with
  | zero => simp [injFrom] at hu; subst hu; simp [eraseList]
  | succ k ih =>
    simp only [injFrom, List.mem_flatMap, List.mem_map] at hu
    rcases hu with ⟨x, hx, ys, hys, rfl⟩
    simp only [eraseList]; rw [ih hys, length_erase_of_mem hx]; omega

theorem mem_iff_of_injFrom_same_len {k : Nat} {s u : List Nat}
    (hsl : s.length = k) (hsnd : s.Nodup) (hu : u ∈ injFrom k s) :
    ∀ x, x ∈ u ↔ x ∈ s := by
  obtain ⟨hul, hund, hus⟩ := (injFrom_mem_iff k hsnd u).mp hu
  intro x; constructor
  · exact hus x
  · intro hxs
    by_cases hxu : x ∈ u
    · exact hxu
    · have hsub' : ∀ y ∈ u, y ∈ s.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun h => hxu (by rw [← h]; exact hy))).mpr (hus y hy)
      have hle := nodup_length_le_of_subset hund (hsnd.erase x) hsub'
      have her := length_erase_of_mem hxs; have hpos := List.length_pos_of_mem hxs
      omega

theorem halfSym8_t2_eq (b : FlagBlock) (hfam : b.fam = 2)
    (hinv : ∀ g θ (a u : List Nat), IsStrictIncNat a → a.length = 3 →
      u ∈ injFrom 3 a → b.idx (maskOf23 g θ u) = b.idx (maskOf23 g θ a))
    (g : Nat) :
    halfSym8 (evalBlock b) g =
      36 * sumListInt (injFrom 2 (List.range 8)) (fun θ =>
        let rem6 := eraseList (List.range 8) θ
        sumListInt (sublistsInc 3 rem6) (fun a =>
          let b3 := eraseList rem6 a
          let i := b.idx (maskOf23 g θ a)
          let j := b.idx (maskOf23 g θ b3)
          if i < b.nf && j < b.nf then (b.Q.getD i #[]).getD j 0 else 0)) := by
  unfold halfSym8 allPerms8
  have h26 : (8 : Nat) = 2 + 6 := rfl
  have h33 : (6 : Nat) = 3 + 3 := rfl
  rw [h26, injFrom_add 2 6 (List.range 8), sumListInt_flatMap, ← sumListInt_mul_left]
  apply sumListInt_congr; intro θ hθ
  obtain ⟨hθl, hθnd, hθs⟩ := (injFrom_mem_iff 2 List.nodup_range θ).mp hθ
  have hrem6_inc := eraseList_strictIncNat range8_strictIncNat θ
  have hrem6_len : (eraseList (List.range 8) θ).length = 6 := by
    rw [length_eraseList_of_injFrom hθ, List.length_range]
  rw [sumListInt_map, h33, injFrom_add 3 3 (eraseList (List.range 8) θ), sumListInt_flatMap]
  rw [sumListInt_injFrom_partition 3 hrem6_inc, ← sumListInt_mul_left]
  apply sumListInt_congr; intro a ha
  obtain ⟨hal, hai, has⟩ := (sublistsInc_mem_iff 3 hrem6_inc a).mp ha
  have hand := strictIncNat_nodup hai
  have ha_inj : a ∈ injFrom 3 (eraseList (List.range 8) θ) :=
    (injFrom_mem_iff 3 (strictIncNat_nodup hrem6_inc) a).mpr ⟨hal, hand, has⟩
  have hb3_inc := eraseList_strictIncNat hrem6_inc a
  have hb3_len : (eraseList (eraseList (List.range 8) θ) a).length = 3 := by
    rw [length_eraseList_of_injFrom ha_inj, hrem6_len]
  have hinner : ∀ u ∈ injFrom 3 a,
      sumListInt ((injFrom 3 (eraseList (eraseList (List.range 8) θ) u)).map (fun v => u ++ v))
        (fun uv => evalBlock b (relabel8 g (θ ++ uv) false)) =
      6 * (let i := b.idx (maskOf23 g θ a)
           let j := b.idx (maskOf23 g θ (eraseList (eraseList (List.range 8) θ) a))
           if i < b.nf && j < b.nf then (b.Q.getD i #[]).getD j 0 else 0) := by
    intro u hu
    have hu_iff := mem_iff_of_injFrom_same_len hal hand hu
    have her_eq : eraseList (eraseList (List.range 8) θ) u = eraseList (eraseList (List.range 8) θ) a :=
      eraseList_eq_of_mem_iff hrem6_inc hu_iff
    obtain ⟨hul, hund, hus⟩ := (injFrom_mem_iff 3 hand u).mp hu
    rw [her_eq, sumListInt_map]
    have hconst : ∀ v ∈ injFrom 3 (eraseList (eraseList (List.range 8) θ) a),
        evalBlock b (relabel8 g (θ ++ (u ++ v)) false) =
        (let i := b.idx (maskOf23 g θ a)
         let j := b.idx (maskOf23 g θ (eraseList (eraseList (List.range 8) θ) a))
         if i < b.nf && j < b.nf then (b.Q.getD i #[]).getD j 0 else 0) := by
      intro v hv
      have hp_mem : θ ++ (u ++ v) ∈ allPerms8 := by
        unfold allPerms8; rw [h26, injFrom_add 2 6 (List.range 8), List.mem_flatMap]
        refine ⟨θ, hθ, ?_⟩
        rw [List.mem_map]; refine ⟨u ++ v, ?_, rfl⟩
        rw [h33, injFrom_add 3 3 (eraseList (List.range 8) θ), List.mem_flatMap]
        refine ⟨u, (injFrom_mem_iff 3 (strictIncNat_nodup hrem6_inc) u).mpr
          ⟨hul, hund, fun x hx => has x (hus x hx)⟩, ?_⟩
        rw [her_eq, List.mem_map]; exact ⟨v, hv, rfl⟩
      unfold evalBlock; rw [hfam]
      have hfm := flagMask2_relabel8 g hp_mem
      rw [hfm.1, hfm.2]
      have htk2 : (θ ++ (u ++ v)).take 2 = θ := by
        rw [List.take_append_of_le_length (by omega), ← hθl, List.take_length]
      have hdr2 : (θ ++ (u ++ v)).drop 2 = u ++ v := by rw [← hθl, List.drop_left]
      have htk3 : (u ++ v).take 3 = u := by
        rw [List.take_append_of_le_length (by omega), ← hul, List.take_length]
      have hdr5 : (θ ++ (u ++ v)).drop 5 = v := by
        rw [← List.append_assoc]
        have hlen5 : (θ ++ u).length = 5 := by simp [hθl, hul]
        rw [← hlen5, List.drop_left]
      rw [htk2, hdr2, htk3, hdr5, hinv g θ a u hai hal hu,
          hinv g θ (eraseList (eraseList (List.range 8) θ) a) v hb3_inc hb3_len hv]
    rw [sumListInt_congr _ _ _ hconst, sumListInt_const, injFrom_length, hb3_len]
    rfl
  rw [sumListInt_congr _ _ _ hinner, sumListInt_const, injFrom_length, hal]
  change (6 : Int) * (6 * _) = 36 * _
  rw [← Int.mul_assoc]; rfl

def applyPermList (s σ : List Nat) : List Nat :=
  σ.map fun i => s.getD i 0

def evalBlockList (bs : List FlagBlock) (g : Nat) : Int :=
  sumListInt bs fun b => evalBlock b g

def evalT4ListAt (bs : List FlagBlock) (g : Nat) (θ a b2 : List Nat) : Int :=
  sumListInt bs fun b =>
    let i := b.idx (maskOf42 g θ a)
    let j := b.idx (maskOf42 g θ b2)
    if i < b.nf && j < b.nf then (b.Q.getD i #[]).getD j 0 else 0

theorem halfSym8_t4_eq (bs : List FlagBlock)
    (hfam : ∀ b ∈ bs, b.fam = 4)
    (hinv : ∀ b ∈ bs, ∀ g θ (a u : List Nat), IsStrictIncNat a → a.length = 2 →
      u ∈ injFrom 2 a → b.idx (maskOf42 g θ u) = b.idx (maskOf42 g θ a))
    (canon4Active : Nat → List (List Nat))
    (hact_nd : ∀ m6, m6 < 64 → (canon4Active m6).Nodup)
    (hact_sub : ∀ m6, m6 < 64 → ∀ σ ∈ canon4Active m6, σ ∈ injFrom 4 [0, 1, 2, 3])
    (hact_zero : ∀ g (s : List Nat) (σ : List Nat), IsStrictIncNat s → s.length = 4 →
      σ ∈ injFrom 4 [0, 1, 2, 3] → σ ∉ canon4Active (maskOf4 g s) →
      ∀ a b2, evalT4ListAt bs g (applyPermList s σ) a b2 = 0)
    (g : Nat) :
    halfSym8 (evalBlockList bs) g =
      4 * sumListInt (sublistsInc 4 (List.range 8)) (fun s =>
        let rem4 := eraseList (List.range 8) s
        sumListInt (canon4Active (maskOf4 g s)) (fun σ =>
          let θ := applyPermList s σ
          sumListInt (sublistsInc 2 rem4) (fun a =>
            evalT4ListAt bs g θ a (eraseList rem4 a)))) := by
  unfold halfSym8 allPerms8
  have h44 : (8 : Nat) = 4 + 4 := rfl
  have h22 : (4 : Nat) = 2 + 2 := rfl
  rw [h44, injFrom_add 4 4 (List.range 8), sumListInt_flatMap]
  rw [sumListInt_injFrom_partition 4 range8_strictIncNat, ← sumListInt_mul_left]
  apply sumListInt_congr; intro s hs
  obtain ⟨hsl, hsi, hss⟩ := (sublistsInc_mem_iff 4 range8_strictIncNat s).mp hs
  have hsnd := strictIncNat_nodup hsi
  have hs_inj : s ∈ injFrom 4 (List.range 8) :=
    (injFrom_mem_iff 4 List.nodup_range s).mpr ⟨hsl, hsnd, hss⟩
  have hrem4_inc := eraseList_strictIncNat range8_strictIncNat s
  have hrem4_len : (eraseList (List.range 8) s).length = 4 := by
    rw [length_eraseList_of_injFrom hs_inj, List.length_range]
  have hθ_sum : ∀ θ ∈ injFrom 4 s,
      sumListInt ((injFrom 4 (eraseList (List.range 8) θ)).map (fun uv => θ ++ uv))
        (fun p => evalBlockList bs (relabel8 g p false)) =
      4 * sumListInt (sublistsInc 2 (eraseList (List.range 8) s)) (fun a =>
        evalT4ListAt bs g θ a (eraseList (eraseList (List.range 8) s) a)) := by
    intro θ hθ
    have hθ_iff := mem_iff_of_injFrom_same_len hsl hsnd hθ
    have her_eq : eraseList (List.range 8) θ = eraseList (List.range 8) s :=
      eraseList_eq_of_mem_iff range8_strictIncNat hθ_iff
    obtain ⟨hθl, hθnd, hθs⟩ := (injFrom_mem_iff 4 hsnd θ).mp hθ
    rw [her_eq, sumListInt_map, h22, injFrom_add 2 2 (eraseList (List.range 8) s), sumListInt_flatMap]
    rw [sumListInt_injFrom_partition 2 hrem4_inc, ← sumListInt_mul_left]
    apply sumListInt_congr; intro a ha
    obtain ⟨hal, hai, has⟩ := (sublistsInc_mem_iff 2 hrem4_inc a).mp ha
    have hand := strictIncNat_nodup hai
    have ha_inj : a ∈ injFrom 2 (eraseList (List.range 8) s) :=
      (injFrom_mem_iff 2 (strictIncNat_nodup hrem4_inc) a).mpr ⟨hal, hand, has⟩
    have hb2_inc := eraseList_strictIncNat hrem4_inc a
    have hb2_len : (eraseList (eraseList (List.range 8) s) a).length = 2 := by
      rw [length_eraseList_of_injFrom ha_inj, hrem4_len]
    have hinner2 : ∀ u ∈ injFrom 2 a,
        sumListInt ((injFrom 2 (eraseList (eraseList (List.range 8) s) u)).map (fun v => u ++ v))
          (fun uv => evalBlockList bs (relabel8 g (θ ++ uv) false)) =
        2 * evalT4ListAt bs g θ a (eraseList (eraseList (List.range 8) s) a) := by
      intro u hu
      have hu_iff := mem_iff_of_injFrom_same_len hal hand hu
      have her2 : eraseList (eraseList (List.range 8) s) u = eraseList (eraseList (List.range 8) s) a :=
        eraseList_eq_of_mem_iff hrem4_inc hu_iff
      obtain ⟨hul, hund, hus⟩ := (injFrom_mem_iff 2 hand u).mp hu
      rw [her2, sumListInt_map]
      have hconst2 : ∀ v ∈ injFrom 2 (eraseList (eraseList (List.range 8) s) a),
          evalBlockList bs (relabel8 g (θ ++ (u ++ v)) false) =
          evalT4ListAt bs g θ a (eraseList (eraseList (List.range 8) s) a) := by
        intro v hv
        have hp_mem : θ ++ (u ++ v) ∈ allPerms8 := by
          unfold allPerms8; rw [h44, injFrom_add 4 4 (List.range 8), List.mem_flatMap]
          refine ⟨θ, (injFrom_mem_iff 4 List.nodup_range θ).mpr ⟨hθl, hθnd, fun x hx => hss x (hθs x hx)⟩, ?_⟩
          rw [her_eq, List.mem_map]; refine ⟨u ++ v, ?_, rfl⟩
          rw [h22, injFrom_add 2 2 (eraseList (List.range 8) s), List.mem_flatMap]
          refine ⟨u, (injFrom_mem_iff 2 (strictIncNat_nodup hrem4_inc) u).mpr
            ⟨hul, hund, fun x hx => has x (hus x hx)⟩, ?_⟩
          rw [her2, List.mem_map]; exact ⟨v, hv, rfl⟩
        unfold evalBlockList evalT4ListAt
        apply sumListInt_congr; intro b hb
        unfold evalBlock; rw [hfam b hb]
        have hfm := flagMask4_relabel8 g hp_mem
        rw [hfm.1, hfm.2]
        have htk4 : (θ ++ (u ++ v)).take 4 = θ := by
          rw [List.take_append_of_le_length (by omega), ← hθl, List.take_length]
        have hdr4 : (θ ++ (u ++ v)).drop 4 = u ++ v := by rw [← hθl, List.drop_left]
        have htk2 : (u ++ v).take 2 = u := by
          rw [List.take_append_of_le_length (by omega), ← hul, List.take_length]
        have hdr6 : (θ ++ (u ++ v)).drop 6 = v := by
          rw [← List.append_assoc]
          have hlen6 : (θ ++ u).length = 6 := by simp [hθl, hul]
          rw [← hlen6, List.drop_left]
        rw [htk4, hdr4, htk2, hdr6, hinv b hb g θ a u hai hal hu,
            hinv b hb g θ (eraseList (eraseList (List.range 8) s) a) v hb2_inc hb2_len hv]
      rw [sumListInt_congr _ _ _ hconst2, sumListInt_const, injFrom_length, hb2_len]
      rfl
    rw [sumListInt_congr _ _ _ hinner2, sumListInt_const, injFrom_length, hal]
    change (2 : Int) * (2 * _) = 4 * _
    rw [← Int.mul_assoc]; rfl
  rw [sumListInt_congr _ _ _ hθ_sum, sumListInt_mul_left]
  congr 1
  have hnd04 : ([0, 1, 2, 3] : List Nat).Nodup := by decide
  have hbij4 : sumListInt (injFrom 4 s) (fun θ =>
        sumListInt (sublistsInc 2 (eraseList (List.range 8) s)) (fun a =>
          evalT4ListAt bs g θ a (eraseList (eraseList (List.range 8) s) a))) =
      sumListInt (injFrom 4 [0, 1, 2, 3]) (fun σ =>
        sumListInt (sublistsInc 2 (eraseList (List.range 8) s)) (fun a =>
          evalT4ListAt bs g (applyPermList s σ) a (eraseList (eraseList (List.range 8) s) a))) := by
    symm
    let invIdx : Nat → Nat := fun x => (([0, 1, 2, 3] : List Nat).find? (fun i => s.getD i 0 == x)).getD 0
    have hinv_s : ∀ i, i < 4 → invIdx (s.getD i 0) = i := by
      intro i hi
      unfold invIdx
      have hmem_i : i ∈ ([0, 1, 2, 3] : List Nat) := by
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => simp | _ + 4, hi => omega
      have hsome : ∃ j, ([0, 1, 2, 3] : List Nat).find? (fun k => s.getD k 0 == s.getD i 0) = some j := by
        cases hf : ([0, 1, 2, 3] : List Nat).find? (fun k => s.getD k 0 == s.getD i 0) with
        | some j => exact ⟨j, rfl⟩
        | none => have := List.find?_eq_none.mp hf i hmem_i; simp at this
      rcases hsome with ⟨j, hj⟩
      rw [hj, Option.getD_some]
      have hjm := List.mem_of_find?_eq_some hj
      have hjp := List.find?_some hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hjm hjp
      have hj4 : j < 4 := by rcases hjm with rfl | rfl | rfl | rfl <;> omega
      rw [list_getD_eq_getElem s j (by omega), list_getD_eq_getElem s i (by omega)] at hjp
      exact nodup_getElem_inj hsnd (by omega) (by omega) hjp
    have hs_inv : ∀ x ∈ s, invIdx x < 4 ∧ s.getD (invIdx x) 0 = x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi4 : i < 4 := by omega
      have heq : s[i]'hi = s.getD i 0 := (list_getD_eq_getElem s i hi 0).symm
      rw [heq, hinv_s i hi4]
      exact ⟨hi4, rfl⟩
    refine sumListInt_bij (injFrom_nodup 4 hnd04) (injFrom_nodup 4 hsnd)
      (applyPermList s) (fun θ => θ.map invIdx) ?_ ?_ ?_ ?_
      (fun θ => sumListInt (sublistsInc 2 (eraseList (List.range 8) s)) fun a =>
        evalT4ListAt bs g θ a (eraseList (eraseList (List.range 8) s) a))
    · intro σ hσ
      obtain ⟨hl, hnd, hsub⟩ := (injFrom_mem_iff 4 hnd04 σ).mp hσ
      refine (injFrom_mem_iff 4 hsnd _).mpr ⟨by simp [applyPermList, hl], ?_, ?_⟩
      · apply nodup_map_of_inj_on hnd
        intro a ha b hb hab
        have ha4 : a < 4 := by have := hsub a ha; simp at this; omega
        have hb4 : b < 4 := by have := hsub b hb; simp at this; omega
        rw [list_getD_eq_getElem s a (by omega), list_getD_eq_getElem s b (by omega)] at hab
        exact nodup_getElem_inj hsnd (by omega) (by omega) hab
      · intro y hy; rw [applyPermList, List.mem_map] at hy; rcases hy with ⟨i, hi, rfl⟩
        have hi4 : i < 4 := by have := hsub i hi; simp at this; omega
        rw [list_getD_eq_getElem s i (by omega)]; exact List.getElem_mem (by omega)
    · intro θ hθ
      obtain ⟨hl, hnd, hsub⟩ := (injFrom_mem_iff 4 hsnd θ).mp hθ
      refine (injFrom_mem_iff 4 hnd04 _).mpr ⟨by simp [hl], ?_, ?_⟩
      · apply nodup_map_of_inj_on hnd
        intro a ha b hb hab
        have h1 := (hs_inv a (hsub a ha)).2
        have h2 := (hs_inv b (hsub b hb)).2
        rw [hab] at h1; exact h1.symm.trans h2
      · intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
        have hlt := (hs_inv x (hsub x hx)).1
        match h : invIdx x, hlt with | 0, _ | 1, _ | 2, _ | 3, _ => simp | _ + 4, hlt => omega
    · intro σ hσ
      obtain ⟨_, _, hsub⟩ := (injFrom_mem_iff 4 hnd04 σ).mp hσ
      unfold applyPermList; rw [List.map_map]
      apply list_map_id_of σ; intro i hi
      have hi4 : i < 4 := by have := hsub i hi; simp at this; omega
      exact hinv_s i hi4
    · intro θ hθ
      obtain ⟨_, _, hsub⟩ := (injFrom_mem_iff 4 hsnd θ).mp hθ
      unfold applyPermList; rw [List.map_map]
      apply list_map_id_of θ; intro x hx
      exact (hs_inv x (hsub x hx)).2
  rw [hbij4]
  have hm6_lt : maskOf4 g s < 64 := by
    unfold maskOf4 subMask4
    have h1 : (if hasEdge g (s.getD 0 0) (s.getD 1 0) then 1 else 0) ≤ 1 := by split <;> omega
    have h2 : (if hasEdge g (s.getD 0 0) (s.getD 2 0) then 2 else 0) ≤ 2 := by split <;> omega
    have h3 : (if hasEdge g (s.getD 1 0) (s.getD 2 0) then 4 else 0) ≤ 4 := by split <;> omega
    have h4 : (if hasEdge g (s.getD 0 0) (s.getD 3 0) then 8 else 0) ≤ 8 := by split <;> omega
    have h5 : (if hasEdge g (s.getD 1 0) (s.getD 3 0) then 16 else 0) ≤ 16 := by split <;> omega
    have h6 : (if hasEdge g (s.getD 2 0) (s.getD 3 0) then 32 else 0) ≤ 32 := by split <;> omega
    omega
  let act := canon4Active (maskOf4 g s)
  rw [sumListInt_filter_split (injFrom 4 [0, 1, 2, 3]) (fun σ => act.contains σ)]
  have hzero_rest :
      sumListInt ((injFrom 4 [0, 1, 2, 3]).filter (fun σ => !(act.contains σ))) (fun σ =>
        sumListInt (sublistsInc 2 (eraseList (List.range 8) s)) (fun a =>
          evalT4ListAt bs g (applyPermList s σ) a (eraseList (eraseList (List.range 8) s) a))) = 0 := by
    have h0 : ∀ σ ∈ (injFrom 4 [0, 1, 2, 3]).filter (fun σ => !(act.contains σ)),
        sumListInt (sublistsInc 2 (eraseList (List.range 8) s)) (fun a =>
          evalT4ListAt bs g (applyPermList s σ) a (eraseList (eraseList (List.range 8) s) a)) = 0 := by
      intro σ hσ
      rw [List.mem_filter] at hσ
      have hnot : σ ∉ act := fun hm => by
        have h1 := hσ.2
        rw [List.contains_iff_mem.mpr hm] at h1
        cases h1
      have hterm0 : ∀ a ∈ sublistsInc 2 (eraseList (List.range 8) s),
          evalT4ListAt bs g (applyPermList s σ) a (eraseList (eraseList (List.range 8) s) a) = 0 :=
        fun a _ => hact_zero g s σ hsi hsl hσ.1 hnot a _
      rw [sumListInt_congr _ _ _ hterm0, sumListInt_const]; simp
    rw [sumListInt_congr _ _ _ h0, sumListInt_const]; simp
  rw [hzero_rest, Int.add_zero]
  apply sumListInt_eq_of_nodup_equiv ((injFrom_nodup 4 hnd04).filter _) (hact_nd _ hm6_lt)
  intro σ; rw [List.mem_filter, List.contains_iff_mem]
  exact ⟨fun h => h.2, fun h => ⟨hact_sub _ hm6_lt σ h, h⟩⟩

end C89bRamseyK5
