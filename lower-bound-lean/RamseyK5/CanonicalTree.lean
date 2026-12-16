module


@[expose] public section

namespace C89bRamseyK5

def edgeBit (i j : Nat) : Nat :=
  if i < j then j * (j - 1) / 2 + i else i * (i - 1) / 2 + j

def hasEdge (g i j : Nat) : Bool :=
  Nat.testBit g (edgeBit i j)

def encodeMask (k : Nat) (c : Fin k → Fin k → Bool) : Nat :=
  let rec goJ (j : Nat) (acc : Nat) : Nat :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let rec goI (i : Nat) (accI : Nat) : Nat :=
        match i with
        | 0 => accI
        | i' + 1 =>
          let accI' :=
            if h1 : i' < k then
              if h2 : j' < k then
                if c ⟨i', h1⟩ ⟨j', h2⟩ then accI + (1 <<< edgeBit i' j') else accI
              else accI
            else accI
          goI i' accI'
      goJ j' (goI j' acc)
  goJ k 0

def extendGraph (k g mask : Nat) : Nat :=
  g + (mask <<< (k * (k - 1) / 2))

def complementMask (k g : Nat) : Nat :=
  let full := (1 <<< (k * (k - 1) / 2)) - 1
  Nat.xor g full

def relabelMask (k g : Nat) (perm : Nat → Nat) (sw : Bool) : Nat :=
  let rec goJ (j : Nat) (acc : Nat) : Nat :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let rec goI (i : Nat) (accI : Nat) : Nat :=
        match i with
        | 0 => accI
        | i' + 1 =>
          let bit := Bool.xor sw (hasEdge g (perm i') (perm j'))
          let accI' := if bit then accI + (1 <<< edgeBit i' j') else accI
          goI i' accI'
      goJ j' (goI j' acc)
  goJ k 0

def GraphIso (k : Nat) (g₁ g₂ : Nat) : Prop :=
  ∃ (π : Fin k → Fin k) (πInv : Fin k → Fin k) (sw : Bool),
    (∀ i, πInv (π i) = i) ∧
    (∀ i, π (πInv i) = i) ∧
    ∀ i j : Fin k, i ≠ j → hasEdge g₂ i.val j.val = Bool.xor sw (hasEdge g₁ (π i).val (π j).val)

theorem graphIso_refl (k g : Nat) : GraphIso k g g :=
  ⟨id, id, false, fun _ => rfl, fun _ => rfl, fun _ _ _ => by simp⟩

theorem graphIso_trans {k g₁ g₂ g₃ : Nat}
    (h12 : GraphIso k g₁ g₂) (h23 : GraphIso k g₂ g₃) : GraphIso k g₁ g₃ := by
  rcases h12 with ⟨π1, inv1, sw1, hl1, hr1, he1⟩
  rcases h23 with ⟨π2, inv2, sw2, hl2, hr2, he2⟩
  refine ⟨fun i => π1 (π2 i), fun i => inv2 (inv1 i), Bool.xor sw2 sw1, ?_, ?_, ?_⟩
  · intro i; dsimp only; rw [hl1, hl2]
  · intro i; dsimp only; rw [hr2, hr1]
  · intro i j hij
    have hne : π2 i ≠ π2 j := by
      intro heq; exact hij (by have := congrArg inv2 heq; rw [hl2, hl2] at this; exact this)
    rw [he2 i j hij, he1 (π2 i) (π2 j) hne]
    cases sw2 <;> cases sw1 <;> cases hasEdge g₁ (π1 (π2 i)).val (π1 (π2 j)).val <;> rfl

def liftPerm (k : Nat) (π : Fin k → Fin k) (i : Fin (k + 1)) : Fin (k + 1) :=
  if h : i.val < k then ⟨(π ⟨i.val, h⟩).val, Nat.lt_trans (π ⟨i.val, h⟩).isLt (Nat.lt_succ_self k)⟩
  else ⟨k, Nat.lt_succ_self k⟩

theorem edgeBit_comm (i j : Nat) : edgeBit i j = edgeBit j i := by
  unfold edgeBit
  by_cases h1 : i < j
  · have h2 : ¬(j < i) := by omega
    simp [h1, h2]
  · by_cases h2 : j < i
    · simp [h1, h2]
    · have heq : i = j := by omega
      subst heq; simp

theorem edgeBit_lt_tri {k i j : Nat} (hi : i < k) (hj : j < k) (hij : i ≠ j) :
    edgeBit i j < k * (k - 1) / 2 := by
  unfold edgeBit
  by_cases h : i < j
  · simp only [h, ↓reduceIte]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h1 : j' + 1 ≤ k - 1 := by omega
    have hmono : (j' + 1) * j' + 2 * (j' + 1) = (j' + 2) * (j' + 1) := by grind
    have hle1 : (j' + 2) * (j' + 1) ≤ k * (k - 1) := Nat.mul_le_mul (by omega) h1
    have hsub : j' + 1 - 1 = j' := by omega
    rw [hsub]
    omega
  · simp only [h, ↓reduceIte]
    have hji : j < i := by omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h1 : i' + 1 ≤ k - 1 := by omega
    have hmono : (i' + 1) * i' + 2 * (i' + 1) = (i' + 2) * (i' + 1) := by grind
    have hle1 : (i' + 2) * (i' + 1) ≤ k * (k - 1) := Nat.mul_le_mul (by omega) h1
    have hsub : i' + 1 - 1 = i' := by omega
    rw [hsub]
    omega

theorem edgeBit_top {k i : Nat} (hi : i < k) :
    edgeBit i k = k * (k - 1) / 2 + i := by
  unfold edgeBit; simp [hi]

theorem testBit_add_shiftLeft_low {g mask s b : Nat} (_hg : g < 2 ^ s) (hb : b < s) :
    Nat.testBit (g + (mask <<< s)) b = Nat.testBit g b := by
  have hsh : mask <<< s = 2 ^ s * mask := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [hsh, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ s = 2 ^ b * 2 ^ (s - b) := by rw [← Nat.pow_add]; congr 1; omega
  have hdiv : (g + 2 ^ s * mask) / 2 ^ b = g / 2 ^ b + 2 ^ (s - b) * mask := by
    rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b)]
  rw [hdiv]
  have hge1 : 1 ≤ s - b := by omega
  have h2div : 2 ^ (s - b) = 2 * 2 ^ (s - b - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [h2div, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem testBit_add_shiftLeft_high {g mask s i : Nat} (hg : g < 2 ^ s) :
    Nat.testBit (g + (mask <<< s)) (s + i) = Nat.testBit mask i := by
  have hsh : mask <<< s = 2 ^ s * mask := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [hsh, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have hdiv : (g + 2 ^ s * mask) / 2 ^ s = mask := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hg, Nat.zero_add]
  rw [hdiv]

def buildBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => buildBits f n + (if f n then 2 ^ n else 0)

theorem buildBits_lt (f : Nat → Bool) (n : Nat) : buildBits f n < 2 ^ n := by
  induction n with
  | zero => simp [buildBits]
  | succ n ih =>
    simp only [buildBits, Nat.pow_succ]
    cases f n <;> simp <;> omega

theorem testBit_buildBits (f : Nat → Bool) (n i : Nat) (hi : i < n) :
    Nat.testBit (buildBits f n) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [buildBits]
    by_cases hin : i < n
    · have hlt := buildBits_lt f n
      cases hfn : f n
      · simp [ih hin]
      · simp only [↓reduceIte]
        have heq : buildBits f n + 2 ^ n = buildBits f n + (1 <<< n) := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [heq, testBit_add_shiftLeft_low hlt hin, ih hin]
    · have heq_i : i = n := by omega
      subst heq_i
      have hlt := buildBits_lt f i
      cases hfi : f i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
        rfl
      · simp only [↓reduceIte]
        have heq : buildBits f i + 2 ^ i = buildBits f i + (1 <<< i) := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
        have hth := testBit_add_shiftLeft_high (g := buildBits f i) (mask := 1) (s := i) (i := 0) hlt
        simpa [heq] using hth

theorem graphIso_extend_step {k h g_c : Nat}
    (_hh : h < 2 ^ ((k + 1) * k / 2))
    (hgc : g_c < 2 ^ (k * (k - 1) / 2))
    (hiso : GraphIso k (h % 2 ^ (k * (k - 1) / 2)) g_c) :
    ∃ mask' : Nat, mask' < 2 ^ k ∧ GraphIso (k + 1) h (extendGraph k g_c mask') := by
  rcases hiso with ⟨π, πInv, sw, hL, hR, hE⟩
  let s := k * (k - 1) / 2
  let g := h % 2 ^ s
  let mask := h / 2 ^ s
  have hg_lt : g < 2 ^ s := Nat.mod_lt h (Nat.two_pow_pos s)
  have hh_eq : h = g + (mask <<< s) := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
    have hdm := Nat.div_add_mod h (2 ^ s)
    dsimp only [g, mask]
    omega
  let f : Nat → Bool := fun i =>
    if hi : i < k then Bool.xor sw (Nat.testBit mask (π ⟨i, hi⟩).val) else false
  let mask' := buildBits f k
  refine ⟨mask', buildBits_lt f k, liftPerm k π, liftPerm k πInv, sw, ?_, ?_, ?_⟩
  · intro i
    unfold liftPerm
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte, (π ⟨i.val, hi⟩).isLt, hL]
    · have hik : i.val = k := by omega
      simp only [hi, ↓reduceDIte, Nat.lt_irrefl]
      exact Fin.ext hik.symm
  · intro i
    unfold liftPerm
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte, (πInv ⟨i.val, hi⟩).isLt, hR]
    · have hik : i.val = k := by omega
      simp only [hi, ↓reduceDIte, Nat.lt_irrefl]
      exact Fin.ext hik.symm
  · intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    unfold hasEdge extendGraph
    by_cases hi : i.val < k
    · by_cases hj : j.val < k
      ·
        have hlt1 : edgeBit i.val j.val < s := edgeBit_lt_tri hi hj hne
        have hpi_ne : (π ⟨i.val, hi⟩).val ≠ (π ⟨j.val, hj⟩).val := by
          intro heq
          have hfin : (⟨i.val, hi⟩ : Fin k) = ⟨j.val, hj⟩ := by
            have := congrArg πInv (Fin.ext heq); rw [hL, hL] at this; exact this
          exact hne (congrArg (Fin.val (n := k)) hfin)
        have hlt2 : edgeBit (π ⟨i.val, hi⟩).val (π ⟨j.val, hj⟩).val < s :=
          edgeBit_lt_tri (π ⟨i.val, hi⟩).isLt (π ⟨j.val, hj⟩).isLt hpi_ne
        rw [testBit_add_shiftLeft_low hgc hlt1]
        have hlif : (liftPerm k π i).val = (π ⟨i.val, hi⟩).val ∧
            (liftPerm k π j).val = (π ⟨j.val, hj⟩).val := by simp [liftPerm, hi, hj]
        rw [hlif.1, hlif.2, hh_eq, testBit_add_shiftLeft_low hg_lt hlt2]
        exact hE ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hne (congrArg (Fin.val (n := k)) h))
      ·
        have hjk : j.val = k := by omega
        rw [hjk, edgeBit_top hi, testBit_add_shiftLeft_high hgc]
        have hlif : (liftPerm k π i).val = (π ⟨i.val, hi⟩).val ∧
            (liftPerm k π j).val = k := by simp [liftPerm, hi, hj]
        rw [hlif.1, hlif.2, edgeBit_top (π ⟨i.val, hi⟩).isLt, hh_eq,
            testBit_add_shiftLeft_high hg_lt]
        rw [testBit_buildBits f k i.val hi]
        simp [f, hi]
    ·
      have hik : i.val = k := by omega
      have hj : j.val < k := by omega
      rw [hik, edgeBit_comm k j.val, edgeBit_top hj, testBit_add_shiftLeft_high hgc]
      have hlif : (liftPerm k π i).val = k ∧
          (liftPerm k π j).val = (π ⟨j.val, hj⟩).val := by simp [liftPerm, hi, hj]
      rw [hlif.1, hlif.2, edgeBit_comm k (π ⟨j.val, hj⟩).val,
          edgeBit_top (π ⟨j.val, hj⟩).isLt, hh_eq, testBit_add_shiftLeft_high hg_lt]
      rw [testBit_buildBits f k j.val hj]
      simp [f, hj]

theorem canonical_level_step {k : Nat} {prev next : List Nat}
    (hprev_lt : ∀ g ∈ prev, g < 2 ^ (k * (k - 1) / 2))
    (hprev_cov : ∀ g, g < 2 ^ (k * (k - 1) / 2) → ∃ g_c ∈ prev, GraphIso k g g_c)
    (hstep : ∀ g_c ∈ prev, ∀ mask, mask < 2 ^ k → ∃ g_n ∈ next, GraphIso (k + 1) (extendGraph k g_c mask) g_n) :
    ∀ h, h < 2 ^ ((k + 1) * k / 2) → ∃ g_n ∈ next, GraphIso (k + 1) h g_n := by
  intro h hh
  have hmod : h % 2 ^ (k * (k - 1) / 2) < 2 ^ (k * (k - 1) / 2) :=
    Nat.mod_lt h (Nat.two_pow_pos _)
  obtain ⟨g_c, hgc_mem, hgc_iso⟩ := hprev_cov _ hmod
  obtain ⟨mask', hmask', hext_iso⟩ := graphIso_extend_step hh (hprev_lt g_c hgc_mem) hgc_iso
  obtain ⟨g_n, hgn_mem, hgn_iso⟩ := hstep g_c hgc_mem mask' hmask'
  exact ⟨g_n, hgn_mem, graphIso_trans hext_iso hgn_iso⟩

end C89bRamseyK5
