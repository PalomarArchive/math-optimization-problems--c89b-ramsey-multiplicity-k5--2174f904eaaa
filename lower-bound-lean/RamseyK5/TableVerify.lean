module

public import RamseyK5.CertBridge


@[expose] public section

namespace C89bRamseyK5

def relabel4 (m : Nat) (σ : List Nat) : Nat :=
  subMask4 m (σ.getD 0 0) (σ.getD 1 0) (σ.getD 2 0) (σ.getD 3 0)

def relabel23 (m : Nat) (σ : List Nat) : Nat :=
  subMask5 m 0 1 (2 + σ.getD 0 0) (2 + σ.getD 1 0) (2 + σ.getD 2 0)

def swap42 (att : Nat) : Nat :=
  let lo := att &&& 15
  let hi := (att >>> 4) &&& 15
  let top := (att >>> 8) &&& 1
  hi + lo * 16 + top * 256

private theorem subMask4_lt_64' (g v0 v1 v2 v3 : Nat) : subMask4 g v0 v1 v2 v3 < 64 := by
  unfold subMask4
  have h1 : (if hasEdge g v0 v1 then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if hasEdge g v0 v2 then 2 else 0) ≤ 2 := by split <;> omega
  have h3 : (if hasEdge g v1 v2 then 4 else 0) ≤ 4 := by split <;> omega
  have h4 : (if hasEdge g v0 v3 then 8 else 0) ≤ 8 := by split <;> omega
  have h5 : (if hasEdge g v1 v3 then 16 else 0) ≤ 16 := by split <;> omega
  have h6 : (if hasEdge g v2 v3 then 32 else 0) ≤ 32 := by split <;> omega
  omega

private theorem hasEdge_subMask4 (g v0 v1 v2 v3 : Nat) {i j : Nat}
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j) :
    hasEdge (subMask4 g v0 v1 v2 v3) i j =
      hasEdge g ([v0, v1, v2, v3].getD i 0) ([v0, v1, v2, v3].getD j 0) := by
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (k : Nat), k < 6 →
      Nat.testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
                   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) k =
      match k with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => false := by
    intro b0 b1 b2 b3 b4 b5 k hk
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
    | _ + 6, hk => omega
  unfold hasEdge subMask4
  have hlt : edgeBit i j < 6 := edgeBit_lt_tri hi hj hij
  rw [hbit _ _ _ _ _ _ (edgeBit i j) hlt]
  match i, j, hi, hj, hij with
  | 0, 1, _, _, _ => rfl | 1, 0, _, _, _ => exact hasEdge_comm g _ _
  | 0, 2, _, _, _ => rfl | 2, 0, _, _, _ => exact hasEdge_comm g _ _
  | 1, 2, _, _, _ => rfl | 2, 1, _, _, _ => exact hasEdge_comm g _ _
  | 0, 3, _, _, _ => rfl | 3, 0, _, _, _ => exact hasEdge_comm g _ _
  | 1, 3, _, _, _ => rfl | 3, 1, _, _, _ => exact hasEdge_comm g _ _
  | 2, 3, _, _, _ => rfl | 3, 2, _, _, _ => exact hasEdge_comm g _ _
  | 0, 0, _, _, h | 1, 1, _, _, h | 2, 2, _, _, h | 3, 3, _, _, h => exact absurd rfl h
  | _ + 4, _, hi, _, _ => omega | _, _ + 4, _, hj, _ => omega

private theorem hasEdge_subMask5 (g v0 v1 v2 v3 v4 : Nat) {i j : Nat}
    (hi : i < 5) (hj : j < 5) (hij : i ≠ j) :
    hasEdge (subMask5 g v0 v1 v2 v3 v4) i j =
      hasEdge g ([v0, v1, v2, v3, v4].getD i 0) ([v0, v1, v2, v3, v4].getD j 0) := by
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (k : Nat), k < 10 →
      Nat.testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
                   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
                   (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
                   (if b9 then 512 else 0)) k =
      match k with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5
      | 6 => b6 | 7 => b7 | 8 => b8 | 9 => b9 | _ => false := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 k hk
    have hbitStep : ∀ (b : Bool) (c k : Nat),
        Nat.testBit ((if b then 1 else 0) + 2 * c) k = match k with | 0 => b | k' + 1 => Nat.testBit c k' := by
      intro b c k'
      have hb : (if b then 1 else 0) < 2 ^ 1 := by cases b <;> decide
      have h1 : (if b then 1 else 0) + 2 * c = (if b then 1 else 0) + (c <<< 1) := by
        rw [Nat.shiftLeft_eq]; omega
      rw [h1]
      cases k' with
      | zero => rw [testBit_add_shiftLeft_low hb (by omega)]; cases b <;> rfl
      | succ k'' =>
        have h := testBit_add_shiftLeft_high hb (mask := c) (i := k'')
        rwa [show 1 + k'' = k'' + 1 by omega] at h
    have hpack : ∀ (bs : List Bool) (k : Nat),
        Nat.testBit (bs.foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0) k = bs.getD k false := by
      intro bs; induction bs with
      | nil => intro k; simp [Nat.zero_testBit]
      | cons b rest ih => intro k; simp only [List.foldr_cons]; rw [hbitStep]; cases k with | zero => rfl | succ k' => exact ih k'
    have h2i : ∀ (b : Bool) (c : Nat), 2 * (if b then c else 0) = if b then 2 * c else 0 := fun b c => by cases b <;> rfl
    have hfold :
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
         (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
         (if b9 then 512 else 0)) =
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9].foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0 := by
      simp only [List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero, Nat.mul_add, h2i, Nat.add_assoc]
    rw [hfold, hpack]
    match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl | _ + 10, hk => omega
  unfold hasEdge subMask5 subMask4
  have hlt : edgeBit i j < 10 := edgeBit_lt_tri hi hj hij
  rw [hbit _ _ _ _ _ _ _ _ _ _ (edgeBit i j) hlt]
  match i, j, hi, hj, hij with
  | 0, 1, _, _, _ => rfl | 1, 0, _, _, _ => exact hasEdge_comm g _ _
  | 0, 2, _, _, _ => rfl | 2, 0, _, _, _ => exact hasEdge_comm g _ _
  | 1, 2, _, _, _ => rfl | 2, 1, _, _, _ => exact hasEdge_comm g _ _
  | 0, 3, _, _, _ => rfl | 3, 0, _, _, _ => exact hasEdge_comm g _ _
  | 1, 3, _, _, _ => rfl | 3, 1, _, _, _ => exact hasEdge_comm g _ _
  | 2, 3, _, _, _ => rfl | 3, 2, _, _, _ => exact hasEdge_comm g _ _
  | 0, 4, _, _, _ => rfl | 4, 0, _, _, _ => exact hasEdge_comm g _ _
  | 1, 4, _, _, _ => rfl | 4, 1, _, _, _ => exact hasEdge_comm g _ _
  | 2, 4, _, _, _ => rfl | 4, 2, _, _, _ => exact hasEdge_comm g _ _
  | 3, 4, _, _, _ => rfl | 4, 3, _, _, _ => exact hasEdge_comm g _ _
  | 0, 0, _, _, h | 1, 1, _, _, h | 2, 2, _, _, h | 3, 3, _, _, h | 4, 4, _, _, h => exact absurd rfl h
  | _ + 5, _, hi, _, _ => omega | _, _ + 5, _, hj, _ => omega

theorem maskOf4_applyPermList (g : Nat) (s σ : List Nat) (hσ : σ ∈ injFrom 4 [0, 1, 2, 3]) :
    maskOf4 g (applyPermList s σ) = relabel4 (maskOf4 g s) σ := by
  have hnd04 : ([0, 1, 2, 3] : List Nat).Nodup := by decide
  obtain ⟨hl, hnd, hsub⟩ := (injFrom_mem_iff 4 hnd04 σ).mp hσ
  have hlt (k : Nat) (hk : k < 4) : σ.getD k 0 < 4 := by
    have hkσ : k < σ.length := by omega
    rw [list_getD_eq_getElem σ k hkσ]; have := hsub σ[k] (List.getElem_mem hkσ); simp at this; omega
  have hne (i j : Nat) (hi : i < 4) (hj : j < 4) (hij : i ≠ j) : σ.getD i 0 ≠ σ.getD j 0 := by
    rw [list_getD_eq_getElem σ i (by omega), list_getD_eq_getElem σ j (by omega)]
    intro heq; exact hij (nodup_getElem_inj hnd (by omega) (by omega) heq)
  have hget (k : Nat) (hk : k < 4) : (applyPermList s σ).getD k 0 = s.getD (σ.getD k 0) 0 := by
    have hk1 : k < (applyPermList s σ).length := by simp [applyPermList, hl, hk]
    rw [list_getD_eq_getElem _ k hk1]; simp only [applyPermList, List.getElem_map]
    rw [← list_getD_eq_getElem σ k (by omega) 0]
  have hlist4 (x : Nat) (hx : x < 4) :
      ([s.getD 0 0, s.getD 1 0, s.getD 2 0, s.getD 3 0] : List Nat).getD x 0 = s.getD x 0 := by
    match x, hx with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hx => omega
  let m := subMask4 g (s.getD 0 0) (s.getD 1 0) (s.getD 2 0) (s.getD 3 0)
  have hm (i j : Nat) (hi : i < 4) (hj : j < 4) (hij : i ≠ j) :
      hasEdge g ((applyPermList s σ).getD i 0) ((applyPermList s σ).getD j 0) = hasEdge m (σ.getD i 0) (σ.getD j 0) := by
    rw [hget i hi, hget j hj]; dsimp only [m]
    rw [hasEdge_subMask4 g _ _ _ _ (hlt i hi) (hlt j hj) (hne i j hi hj hij), hlist4 _ (hlt i hi), hlist4 _ (hlt j hj)]
  change subMask4 g ((applyPermList s σ).getD 0 0) ((applyPermList s σ).getD 1 0)
      ((applyPermList s σ).getD 2 0) ((applyPermList s σ).getD 3 0) =
    subMask4 m (σ.getD 0 0) (σ.getD 1 0) (σ.getD 2 0) (σ.getD 3 0)
  unfold subMask4
  rw [hm 0 1 (by omega) (by omega) (by omega), hm 0 2 (by omega) (by omega) (by omega),
      hm 1 2 (by omega) (by omega) (by omega), hm 0 3 (by omega) (by omega) (by omega),
      hm 1 3 (by omega) (by omega) (by omega), hm 2 3 (by omega) (by omega) (by omega)]

theorem lut4_inv_of_check (lut4 : Nat → Nat)
    (hchk : ∀ m, m < 64 → ∀ σ ∈ injFrom 4 [0, 1, 2, 3], lut4 (relabel4 m σ) = lut4 m) :
    ∀ g (a u : List Nat), IsStrictIncNat a → a.length = 4 → u ∈ injFrom 4 a →
      lut4 (maskOf4 g u) = lut4 (maskOf4 g a) := by
  intro g a u hai hal hu
  have hand := strictIncNat_nodup hai
  have hnd04 : ([0, 1, 2, 3] : List Nat).Nodup := by decide
  let invIdx : Nat → Nat := fun x => (([0, 1, 2, 3] : List Nat).find? (fun i => a.getD i 0 == x)).getD 0
  have hinv_a (i : Nat) (hi : i < 4) : invIdx (a.getD i 0) = i := by
    unfold invIdx
    have hmi : i ∈ ([0, 1, 2, 3] : List Nat) := by match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => simp | _ + 4, hi => omega
    have hsome : ∃ j, ([0, 1, 2, 3] : List Nat).find? (fun k => a.getD k 0 == a.getD i 0) = some j := by
      cases hf : ([0, 1, 2, 3] : List Nat).find? (fun k => a.getD k 0 == a.getD i 0) with
      | some j => exact ⟨j, rfl⟩ | none => have := List.find?_eq_none.mp hf i hmi; exact absurd (beq_iff_eq.mpr rfl) this
    rcases hsome with ⟨j, hj⟩; rw [hj, Option.getD_some]
    have hjm := List.mem_of_find?_eq_some hj; have hjp := List.find?_some hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hjm hjp
    have hj4 : j < 4 := by rcases hjm with rfl | rfl | rfl | rfl <;> omega
    rw [list_getD_eq_getElem a j (by omega), list_getD_eq_getElem a i (by omega)] at hjp
    exact nodup_getElem_inj hand (by omega) (by omega) hjp
  have ha_inv (x : Nat) (hx : x ∈ a) : invIdx x < 4 ∧ a.getD (invIdx x) 0 = x := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi4 : i < 4 := by omega
    have heq : a[i]'hi = a.getD i 0 := (list_getD_eq_getElem a i hi 0).symm
    rw [heq, hinv_a i hi4]; exact ⟨hi4, rfl⟩
  let σ := u.map invIdx
  obtain ⟨hul, hund, hus⟩ := (injFrom_mem_iff 4 hand u).mp hu
  have hσ_mem : σ ∈ injFrom 4 [0, 1, 2, 3] := by
    refine (injFrom_mem_iff 4 hnd04 σ).mpr ⟨by simp [σ, hul], ?_, ?_⟩
    · apply nodup_map_of_inj_on hund; intro x hx y hy hxy
      have h1 := (ha_inv x (hus x hx)).2; have h2 := (ha_inv y (hus y hy)).2
      rw [hxy] at h1; exact h1.symm.trans h2
    · intro y hy; simp only [σ, List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
      have hlt := (ha_inv x (hus x hx)).1
      match h : invIdx x, hlt with | 0, _ | 1, _ | 2, _ | 3, _ => simp | _ + 4, hlt => omega
  have hu_eq : u = applyPermList a σ := by
    unfold applyPermList; dsimp only [σ]; rw [List.map_map]
    exact (list_map_id_of u (fun x => a.getD (invIdx x) 0) (fun x hx => (ha_inv x (hus x hx)).2)).symm
  rw [hu_eq, maskOf4_applyPermList g a σ hσ_mem]
  exact hchk (maskOf4 g a) (subMask4_lt_64' g _ _ _ _) σ hσ_mem

theorem canon4Active_zero_of_check (canon4Active : Nat → List (List Nat)) (blockOfRoot4 : Nat → Nat)
    (hchk : ∀ m6, m6 < 64 → ∀ σ ∈ injFrom 4 [0, 1, 2, 3],
      σ ∉ canon4Active m6 → blockOfRoot4 (relabel4 m6 σ) ≥ 7) :
    ∀ g (s σ : List Nat), IsStrictIncNat s → s.length = 4 →
      σ ∈ injFrom 4 [0, 1, 2, 3] → σ ∉ canon4Active (maskOf4 g s) →
      blockOfRoot4 (maskOf4 g (applyPermList s σ)) ≥ 7 := by
  intro g s σ _ _ hσ hnot
  rw [maskOf4_applyPermList g s σ hσ]
  exact hchk (maskOf4 g s) (subMask4_lt_64' g _ _ _ _) σ hσ hnot

theorem lut23_inv_of_check (lut23 : Nat → Nat)
    (hchk : ∀ m, m < 1024 → ∀ σ ∈ injFrom 3 [0, 1, 2], lut23 (relabel23 m σ) = lut23 m) :
    ∀ g θ (a u : List Nat), IsStrictIncNat a → a.length = 3 → u ∈ injFrom 3 a →
      lut23 (maskOf23 g θ u) = lut23 (maskOf23 g θ a) := by
  intro g θ a u hai hal hu
  have hlt1024 : maskOf23 g θ a < 1024 := by
    unfold maskOf23 subMask5
    have h4 := subMask4_lt_64' g (θ.getD 0 0) (θ.getD 1 0) (a.getD 0 0) (a.getD 1 0)
    have h6 : (if hasEdge g (θ.getD 0 0) (a.getD 2 0) then 64 else 0) ≤ 64 := by split <;> omega
    have h7 : (if hasEdge g (θ.getD 1 0) (a.getD 2 0) then 128 else 0) ≤ 128 := by split <;> omega
    have h8 : (if hasEdge g (a.getD 0 0) (a.getD 2 0) then 256 else 0) ≤ 256 := by split <;> omega
    have h9 : (if hasEdge g (a.getD 1 0) (a.getD 2 0) then 512 else 0) ≤ 512 := by split <;> omega
    omega
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hal
  have hne01 : a0 ≠ a1 := by have := hai.1; omega
  have hne02 : a0 ≠ a2 := by have := hai.1; have := hai.2.1; omega
  have hne12 : a1 ≠ a2 := by have := hai.2.1; omega
  have hinj3 : injFrom 3 [a0, a1, a2] =
      [[a0, a1, a2], [a0, a2, a1], [a1, a0, a2], [a1, a2, a0], [a2, a0, a1], [a2, a1, a0]] := by
    simp [injFrom, hne01, hne02, hne12]
  rw [hinj3] at hu
  let t0 := θ.getD 0 0; let t1 := θ.getD 1 0
  let m := subMask5 g t0 t1 a0 a1 a2
  have he (i j : Nat) (hi : i < 5) (hj : j < 5) (hij : i ≠ j) :
      hasEdge m i j = hasEdge g ([t0, t1, a0, a1, a2].getD i 0) ([t0, t1, a0, a1, a2].getD j 0) :=
    hasEdge_subMask5 g t0 t1 a0 a1 a2 hi hj hij
  have hcase (x y z : Nat) (σ : List Nat) (hσ : σ ∈ injFrom 3 [0, 1, 2])
      (heq : maskOf23 g θ [x, y, z] = relabel23 m σ) :
      lut23 (maskOf23 g θ [x, y, z]) = lut23 (maskOf23 g θ [a0, a1, a2]) := by
    rw [heq]; exact hchk m hlt1024 σ hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact hcase a0 a2 a1 [0, 2, 1] (by decide) (by
      unfold maskOf23 relabel23 subMask5 subMask4
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      rw [he 0 1 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
          he 1 2 (by omega) (by omega) (by omega), he 0 4 (by omega) (by omega) (by omega),
          he 1 4 (by omega) (by omega) (by omega), he 2 4 (by omega) (by omega) (by omega),
          he 0 3 (by omega) (by omega) (by omega), he 1 3 (by omega) (by omega) (by omega),
          he 2 3 (by omega) (by omega) (by omega), he 4 3 (by omega) (by omega) (by omega)]; rfl)
  · exact hcase a1 a0 a2 [1, 0, 2] (by decide) (by
      unfold maskOf23 relabel23 subMask5 subMask4
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      rw [he 0 1 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
          he 1 3 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
          he 1 2 (by omega) (by omega) (by omega), he 3 2 (by omega) (by omega) (by omega),
          he 0 4 (by omega) (by omega) (by omega), he 1 4 (by omega) (by omega) (by omega),
          he 3 4 (by omega) (by omega) (by omega), he 2 4 (by omega) (by omega) (by omega)]; rfl)
  · exact hcase a1 a2 a0 [1, 2, 0] (by decide) (by
      unfold maskOf23 relabel23 subMask5 subMask4
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      rw [he 0 1 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
          he 1 3 (by omega) (by omega) (by omega), he 0 4 (by omega) (by omega) (by omega),
          he 1 4 (by omega) (by omega) (by omega), he 3 4 (by omega) (by omega) (by omega),
          he 0 2 (by omega) (by omega) (by omega), he 1 2 (by omega) (by omega) (by omega),
          he 3 2 (by omega) (by omega) (by omega), he 4 2 (by omega) (by omega) (by omega)]; rfl)
  · exact hcase a2 a0 a1 [2, 0, 1] (by decide) (by
      unfold maskOf23 relabel23 subMask5 subMask4
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      rw [he 0 1 (by omega) (by omega) (by omega), he 0 4 (by omega) (by omega) (by omega),
          he 1 4 (by omega) (by omega) (by omega), he 0 2 (by omega) (by omega) (by omega),
          he 1 2 (by omega) (by omega) (by omega), he 4 2 (by omega) (by omega) (by omega),
          he 0 3 (by omega) (by omega) (by omega), he 1 3 (by omega) (by omega) (by omega),
          he 4 3 (by omega) (by omega) (by omega), he 2 3 (by omega) (by omega) (by omega)]; rfl)
  · exact hcase a2 a1 a0 [2, 1, 0] (by decide) (by
      unfold maskOf23 relabel23 subMask5 subMask4
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      rw [he 0 1 (by omega) (by omega) (by omega), he 0 4 (by omega) (by omega) (by omega),
          he 1 4 (by omega) (by omega) (by omega), he 0 3 (by omega) (by omega) (by omega),
          he 1 3 (by omega) (by omega) (by omega), he 4 3 (by omega) (by omega) (by omega),
          he 0 2 (by omega) (by omega) (by omega), he 1 2 (by omega) (by omega) (by omega),
          he 4 2 (by omega) (by omega) (by omega), he 3 2 (by omega) (by omega) (by omega)]; rfl)

theorem lut42_inv_of_check (lut42 : Nat → Nat)
    (hchk : ∀ att, att < 512 → lut42 (swap42 att) = lut42 att) :
    ∀ g θ (a u : List Nat), IsStrictIncNat a → a.length = 2 → u ∈ injFrom 2 a →
      lut42 (maskOf42 g θ u / 64) = lut42 (maskOf42 g θ a / 64) := by
  intro g θ a u hai hal hu
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hal
  have hne : a0 ≠ a1 := by have := hai.1; omega
  have hinj2 : injFrom 2 [a0, a1] = [[a0, a1], [a1, a0]] := by simp [injFrom, hne]
  rw [hinj2] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · rfl
  · have hswap_eq : ∀ (r : Nat) (b0 b1 b2 b3 c0 c1 c2 c3 e : Bool), r < 64 →
        (r + (if c0 then 64 else 0) + (if c1 then 128 else 0) + (if c2 then 256 else 0) +
         (if c3 then 512 else 0) + (if b0 then 1024 else 0) + (if b1 then 2048 else 0) +
         (if b2 then 4096 else 0) + (if b3 then 8192 else 0) + (if e then 16384 else 0)) / 64 =
        swap42 ((r + (if b0 then 64 else 0) + (if b1 then 128 else 0) + (if b2 then 256 else 0) +
         (if b3 then 512 else 0) + (if c0 then 1024 else 0) + (if c1 then 2048 else 0) +
         (if c2 then 4096 else 0) + (if c3 then 8192 else 0) + (if e then 16384 else 0)) / 64) ∧
        (r + (if b0 then 64 else 0) + (if b1 then 128 else 0) + (if b2 then 256 else 0) +
         (if b3 then 512 else 0) + (if c0 then 1024 else 0) + (if c1 then 2048 else 0) +
         (if c2 then 4096 else 0) + (if c3 then 8192 else 0) + (if e then 16384 else 0)) / 64 < 512 := by
      intro r b0 b1 b2 b3 c0 c1 c2 c3 e hr
      let lo := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
      let hi := (if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) + (if c3 then 8 else 0)
      let top := if e then 1 else 0
      have hlo : lo < 16 := by dsimp only [lo]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
      have hhi : hi < 16 := by dsimp only [hi]; cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> decide
      have htop : top < 2 := by dsimp only [top]; cases e <;> decide
      have hlin (x0 x1 x2 x3 y0 y1 y2 y3 z : Bool) :
          r + (if x0 then 64 else 0) + (if x1 then 128 else 0) + (if x2 then 256 else 0) +
          (if x3 then 512 else 0) + (if y0 then 1024 else 0) + (if y1 then 2048 else 0) +
          (if y2 then 4096 else 0) + (if y3 then 8192 else 0) + (if z then 16384 else 0) =
          r + 64 * (((if x0 then 1 else 0) + (if x1 then 2 else 0) + (if x2 then 4 else 0) + (if x3 then 8 else 0)) +
                    ((if y0 then 1 else 0) + (if y1 then 2 else 0) + (if y2 then 4 else 0) + (if y3 then 8 else 0)) * 16 +
                    (if z then 1 else 0) * 256) := by
        have h1 (b : Bool) (m : Nat) : (if b then 64 * m else 0) = 64 * (if b then m else 0) := by cases b <;> rfl
        have h2 (b : Bool) (m : Nat) : (if b then m else 0) * 16 = if b then m * 16 else 0 := by cases b <;> rfl
        have h3 (b : Bool) : (if b then 1 else 0) * 256 = if b then 256 else 0 := by cases b <;> rfl
        simp only [Nat.mul_add, Nat.add_mul, h2, h3, ← h1, Nat.add_assoc]
      have hL := hlin c0 c1 c2 c3 b0 b1 b2 b3 e
      have hR := hlin b0 b1 b2 b3 c0 c1 c2 c3 e
      rw [hL, hR, Nat.add_mul_div_left _ _ (by omega : 0 < 64), Nat.add_mul_div_left _ _ (by omega : 0 < 64),
          Nat.div_eq_of_lt hr, Nat.zero_add, Nat.zero_add]
      change hi + lo * 16 + top * 256 = swap42 (lo + hi * 16 + top * 256) ∧ lo + hi * 16 + top * 256 < 512
      refine ⟨?_, by omega⟩
      unfold swap42
      have ha1 : (lo + hi * 16 + top * 256) &&& 15 = lo := by
        have := land_two_pow_sub_one (lo + hi * 16 + top * 256) 4
        change (lo + hi * 16 + top * 256) &&& 15 = _ at this; rw [this]; omega
      have ha2 : ((lo + hi * 16 + top * 256) >>> 4) &&& 15 = hi := by
        rw [Nat.shiftRight_eq_div_pow]
        have := land_two_pow_sub_one ((lo + hi * 16 + top * 256) / 16) 4
        change ((lo + hi * 16 + top * 256) / 16) &&& 15 = _ at this; rw [this]; omega
      have ha3 : ((lo + hi * 16 + top * 256) >>> 8) &&& 1 = top := by
        rw [Nat.shiftRight_eq_div_pow]
        have := land_two_pow_sub_one ((lo + hi * 16 + top * 256) / 256) 1
        change ((lo + hi * 16 + top * 256) / 256) &&& 1 = _ at this; rw [this]; omega
      rw [ha1, ha2, ha3]
    unfold maskOf42 subMask6 subMask5
    simp only [List.getD_cons_zero, List.getD_cons_succ, hasEdge_comm g a1 a0]
    have hlt := subMask4_lt_64' g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0)
    have h := hswap_eq (subMask4 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0))
      (hasEdge g (θ.getD 0 0) a0) (hasEdge g (θ.getD 1 0) a0) (hasEdge g (θ.getD 2 0) a0) (hasEdge g (θ.getD 3 0) a0)
      (hasEdge g (θ.getD 0 0) a1) (hasEdge g (θ.getD 1 0) a1) (hasEdge g (θ.getD 2 0) a1) (hasEdge g (θ.getD 3 0) a1)
      (hasEdge g a0 a1) hlt
    rw [h.1]; exact hchk _ h.2

theorem evalBlockList_lower_bound {n : Nat} (hn8 : 8 ≤ n) (c : Fin n → Fin n → Bool)
    (bs : List FlagBlock) (errs : List Nat) (hlen : bs.length = errs.length)
    (heach : ∀ k (hk : k < bs.length),
      -((errs[k]'(by omega) : Nat) : Int) * (falling n 7 : Int) ≤
        sumListInt (injTuples n 8) (fun φ => evalBlock (bs[k]'hk) (inducedMask8 (by omega) c φ))) :
    -((sumListNat errs id : Nat) : Int) * (falling n 7 : Int) ≤
      sumListInt (injTuples n 8) (fun φ => evalBlockList bs (inducedMask8 (by omega) c φ)) := by
  induction bs generalizing errs with
  | nil =>
    cases errs with
    | nil =>
      simp only [evalBlockList, sumListInt, sumListNat, Int.natCast_zero, Int.neg_zero, Int.zero_mul]
      rw [sumListInt_zero_fn]; omega
    | cons _ _ => simp at hlen
  | cons b rest ih =>
    cases errs with
    | nil => simp at hlen
    | cons e erest =>
      have hhead := heach 0 (by simp)
      simp only [List.getElem_cons_zero] at hhead
      have htail := ih erest (by simp at hlen; exact hlen) (fun k hk => by
        have := heach (k + 1) (by simp; exact hk)
        simpa using this)
      have hsplit : sumListInt (injTuples n 8) (fun φ => evalBlockList (b :: rest) (inducedMask8 (by omega) c φ)) =
          sumListInt (injTuples n 8) (fun φ => evalBlock b (inducedMask8 (by omega) c φ)) +
          sumListInt (injTuples n 8) (fun φ => evalBlockList rest (inducedMask8 (by omega) c φ)) := by
        rw [← sumListInt_add]; rfl
      rw [hsplit]
      simp only [sumListNat, id_eq, Int.natCast_add]
      have hmul : -((e : Int) + (sumListNat erest id : Int)) * (falling n 7 : Int) =
          -(e : Int) * (falling n 7 : Int) + -(sumListNat erest id : Int) * (falling n 7 : Int) := by grind
      rw [hmul]; omega

def isPerm6Bool (ρ : List Nat) : Bool :=
  (ρ.length == 6) && decide ρ.Nodup && ρ.all (fun x => decide (x < 6))

theorem isPerm6Bool_sound {ρ : List Nat} (h : isPerm6Bool ρ = true) : ρ ∈ allPerms6 := by
  unfold isPerm6Bool at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  refine (injFrom_mem_iff 6 nodup_0to5 ρ).mpr ⟨h.1.1, h.1.2, fun x hx => ?_⟩
  have hlt : x < 6 := h.2 x hx
  match x, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp
  | _ + 6, hlt => omega

def perm6Code (ρ : List Nat) : Nat :=
  match ρ with
  | [a, b, c, d, e, f] => ((((a * 6 + b) * 6 + c) * 6 + d) * 6 + e) * 6 + f
  | _ => 0

def isStrictIncCodeAux (prev : Nat) : List (List Nat) → Bool
  | [] => true
  | x :: xs =>
    let c := perm6Code x
    decide (prev < c) && isStrictIncCodeAux c xs

def isStrictIncCode : List (List Nat) → Bool
  | [] => true
  | x :: xs => isStrictIncCodeAux (perm6Code x) xs

private theorem isStrictIncCodeAux_gt (prev : Nat) (xs : List (List Nat))
    (h : isStrictIncCodeAux prev xs = true) :
    ∀ y ∈ xs, prev < perm6Code y := by
  induction xs generalizing prev with
  | nil => intro _ hy; cases hy
  | cons x xs ih =>
    unfold isStrictIncCodeAux at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans h.1 (ih (perm6Code x) h.2 y hmem)

theorem isStrictIncCode_nodup (xs : List (List Nat))
    (h : isStrictIncCode xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold isStrictIncCode at h
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem
      have hlt := isStrictIncCodeAux_gt (perm6Code x) xs h x hmem
      exact Nat.lt_irrefl _ hlt
    · cases xs with
      | nil => exact List.nodup_nil
      | cons y ys =>
        unfold isStrictIncCodeAux at h
        simp only [Bool.and_eq_true] at h
        exact ih h.2

def checkAut6DisjList (activeIdx : Nat → Nat) (rm τ : Nat) :
    List (List Nat) → List (List Nat) → Bool
  | [], _ => true
  | ρ :: ps, as =>
    let idx := activeIdx (relabel6 rm ρ)
    if idx < 78 then
      if idx == τ then
        match as with
        | [] => false
        | a :: as' => (a == ρ) && checkAut6DisjList activeIdx rm τ ps as'
      else false
    else
      checkAut6DisjList activeIdx rm τ ps as

theorem checkAut6DisjList_sound (activeIdx : Nat → Nat) (rm τ : Nat)
    (ps as : List (List Nat))
    (h : checkAut6DisjList activeIdx rm τ ps as = true) :
    ∀ ρ ∈ ps, activeIdx (relabel6 rm ρ) < 78 →
      activeIdx (relabel6 rm ρ) = τ ∧ ρ ∈ as := by
  induction ps generalizing as with
  | nil => intro _ hρ; cases hρ
  | cons p ps' ih =>
    unfold checkAut6DisjList at h
    dsimp only at h
    split at h
    · rename_i hlt
      split at h
      · rename_i heq
        have heq' : activeIdx (relabel6 rm p) = τ := beq_iff_eq.mp heq
        cases as with
        | nil => cases h
        | cons a as' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          intro ρ hρ hρlt
          rcases List.mem_cons.mp hρ with rfl | hmem
          · refine ⟨heq', ?_⟩
            rw [← h.1]
            exact List.mem_cons_self
          · have hrec := ih as' h.2 ρ hmem hρlt
            exact ⟨hrec.1, List.mem_cons_of_mem a hrec.2⟩
      · cases h
    · rename_i hnlt
      intro ρ hρ hρlt
      rcases List.mem_cons.mp hρ with rfl | hmem
      · exact absurd hρlt hnlt
      · exact ih as h ρ hmem hρlt

end C89bRamseyK5
end
