module

public import RamseyK5.FastSym


@[expose] public section

namespace C89bRamseyK5

def allPerms6 : List (List Nat) :=
  injFrom 6 [0, 1, 2, 3, 4, 5]

theorem nodup_0to5 : ([0, 1, 2, 3, 4, 5] : List Nat).Nodup := by decide

theorem allPerms6_nodup : allPerms6.Nodup :=
  injFrom_nodup 6 nodup_0to5

def maskOf6 (g : Nat) (S : List Nat) : Nat :=
  subMask6 g (S.getD 0 0) (S.getD 1 0) (S.getD 2 0) (S.getD 3 0) (S.getD 4 0) (S.getD 5 0)

def relabel6 (m : Nat) (σ : List Nat) : Nat :=
  subMask6 m (σ.getD 0 0) (σ.getD 1 0) (σ.getD 2 0) (σ.getD 3 0) (σ.getD 4 0) (σ.getD 5 0)

def invPerm6 (π : List Nat) : List Nat :=
  ([0, 1, 2, 3, 4, 5] : List Nat).map fun x =>
    (([0, 1, 2, 3, 4, 5] : List Nat).find? (fun j => π.getD j 0 == x)).getD 0

private theorem hasEdge_subMask6 (g v0 v1 v2 v3 v4 v5 : Nat)
    {i j : Nat} (hi : i < 6) (hj : j < 6) (hij : i ≠ j) :
    hasEdge (subMask6 g v0 v1 v2 v3 v4 v5) i j =
      hasEdge g ([v0, v1, v2, v3, v4, v5].getD i 0) ([v0, v1, v2, v3, v4, v5].getD j 0) := by
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool) (k : Nat),
      k < 15 →
      Nat.testBit
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
         (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
         (if b9 then 512 else 0) + (if b10 then 1024 else 0) + (if b11 then 2048 else 0) +
         (if b12 then 4096 else 0) + (if b13 then 8192 else 0) + (if b14 then 16384 else 0)) k =
      match k with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
      | 8 => b8 | 9 => b9 | 10 => b10 | 11 => b11 | 12 => b12 | 13 => b13 | 14 => b14
      | _ => false := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 k hk
    have hsplit : ∀ (a c : Nat) (m k : Nat), a < 2 ^ m →
        Nat.testBit (a + c * 2 ^ m) k = if k < m then Nat.testBit a k else Nat.testBit c (k - m) := by
      intro a c m k ha
      rw [show c * 2 ^ m = c <<< m from (Nat.shiftLeft_eq c m).symm]
      by_cases hkm : k < m
      · simp only [hkm, ↓reduceIte]; exact testBit_add_shiftLeft_low ha hkm
      · simp only [hkm, ↓reduceIte]
        have h1 := testBit_add_shiftLeft_high ha (mask := c) (i := k - m)
        rwa [show m + (k - m) = k by omega] at h1
    have hbitStep : ∀ (b : Bool) (c k : Nat),
        Nat.testBit ((if b then 1 else 0) + 2 * c) k =
          match k with
          | 0 => b
          | k' + 1 => Nat.testBit c k' := by
      intro b c k
      have hb : (if b then 1 else 0) < 2 ^ 1 := by cases b <;> decide
      have h1 : (if b then 1 else 0) + 2 * c = (if b then 1 else 0) + c * 2 ^ 1 := by omega
      rw [h1, hsplit (if b then 1 else 0) c 1 k hb]
      cases k with
      | zero => cases b <;> rfl
      | succ k' => simp
    have hpack : ∀ (bs : List Bool) (k : Nat),
        Nat.testBit (bs.foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0) k = bs.getD k false := by
      intro bs
      induction bs with
      | nil => intro k; simp [Nat.zero_testBit]
      | cons b rest ih =>
        intro k
        simp only [List.foldr_cons]
        rw [hbitStep]
        cases k with
        | zero => rfl
        | succ k' => exact ih k'
    have h2i : ∀ (b : Bool) (c : Nat), 2 * (if b then c else 0) = if b then 2 * c else 0 := by
      intro b c; cases b <;> rfl
    have hfold :
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
         (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
         (if b9 then 512 else 0) + (if b10 then 1024 else 0) + (if b11 then 2048 else 0) +
         (if b12 then 4096 else 0) + (if b13 then 8192 else 0) + (if b14 then 16384 else 0)) =
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14].foldr
          (fun b acc => (if b then 1 else 0) + 2 * acc) 0 := by
      simp only [List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero, Nat.mul_add, h2i, Nat.add_assoc]
    rw [hfold, hpack]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => rfl
    | _ + 15, hk => omega
  unfold hasEdge subMask6 subMask5 subMask4
  have hlt : edgeBit i j < 15 := edgeBit_lt_tri hi hj hij
  rw [hbit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (edgeBit i j) hlt]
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
  | 0, 5, _, _, _ => rfl | 5, 0, _, _, _ => exact hasEdge_comm g _ _
  | 1, 5, _, _, _ => rfl | 5, 1, _, _, _ => exact hasEdge_comm g _ _
  | 2, 5, _, _, _ => rfl | 5, 2, _, _, _ => exact hasEdge_comm g _ _
  | 3, 5, _, _, _ => rfl | 5, 3, _, _, _ => exact hasEdge_comm g _ _
  | 4, 5, _, _, _ => rfl | 5, 4, _, _, _ => exact hasEdge_comm g _ _
  | 0, 0, _, _, h | 1, 1, _, _, h | 2, 2, _, _, h
  | 3, 3, _, _, h | 4, 4, _, _, h | 5, 5, _, _, h => exact absurd rfl h
  | _ + 6, _, hi, _, _ => omega
  | _, _ + 6, _, hj, _ => omega

theorem maskOf6_applyPermList (g : Nat) (S σ : List Nat) (hσ : σ ∈ allPerms6) :
    maskOf6 g (applyPermList S σ) = relabel6 (maskOf6 g S) σ := by
  obtain ⟨hl, hnd, hsub⟩ := (injFrom_mem_iff 6 nodup_0to5 σ).mp hσ
  have hlt (k : Nat) (hk : k < 6) : σ.getD k 0 < 6 := by
    have hkσ : k < σ.length := by omega
    rw [list_getD_eq_getElem σ k hkσ]
    have hm := hsub σ[k] (List.getElem_mem hkσ)
    simp at hm; omega
  have hne (i j : Nat) (hi : i < 6) (hj : j < 6) (hij : i ≠ j) : σ.getD i 0 ≠ σ.getD j 0 := by
    rw [list_getD_eq_getElem σ i (by omega), list_getD_eq_getElem σ j (by omega)]
    intro heq; exact hij (nodup_getElem_inj hnd (by omega) (by omega) heq)
  have hget (k : Nat) (hk : k < 6) : (applyPermList S σ).getD k 0 = S.getD (σ.getD k 0) 0 := by
    have hk1 : k < (applyPermList S σ).length := by simp [applyPermList, hl, hk]
    rw [list_getD_eq_getElem _ k hk1]
    simp only [applyPermList, List.getElem_map]
    rw [← list_getD_eq_getElem σ k (by omega) 0]
  have hlist6 (x : Nat) (hx : x < 6) :
      ([S.getD 0 0, S.getD 1 0, S.getD 2 0, S.getD 3 0, S.getD 4 0, S.getD 5 0] : List Nat).getD x 0 =
        S.getD x 0 := by
    match x, hx with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, hx => omega
  let m := subMask6 g (S.getD 0 0) (S.getD 1 0) (S.getD 2 0) (S.getD 3 0) (S.getD 4 0) (S.getD 5 0)
  have hm : ∀ i j, i < 6 → j < 6 → i ≠ j →
      hasEdge g ((applyPermList S σ).getD i 0) ((applyPermList S σ).getD j 0) =
        hasEdge m (σ.getD i 0) (σ.getD j 0) := by
    intro i j hi hj hij
    rw [hget i hi, hget j hj]
    dsimp only [m]
    rw [hasEdge_subMask6 g _ _ _ _ _ _ (hlt i hi) (hlt j hj) (hne i j hi hj hij),
        hlist6 _ (hlt i hi), hlist6 _ (hlt j hj)]
  change subMask6 g ((applyPermList S σ).getD 0 0) ((applyPermList S σ).getD 1 0)
      ((applyPermList S σ).getD 2 0) ((applyPermList S σ).getD 3 0)
      ((applyPermList S σ).getD 4 0) ((applyPermList S σ).getD 5 0) =
    subMask6 m (σ.getD 0 0) (σ.getD 1 0) (σ.getD 2 0) (σ.getD 3 0) (σ.getD 4 0) (σ.getD 5 0)
  unfold subMask6 subMask5 subMask4
  rw [hm 0 1 (by omega) (by omega) (by omega), hm 0 2 (by omega) (by omega) (by omega),
      hm 1 2 (by omega) (by omega) (by omega), hm 0 3 (by omega) (by omega) (by omega),
      hm 1 3 (by omega) (by omega) (by omega), hm 2 3 (by omega) (by omega) (by omega),
      hm 0 4 (by omega) (by omega) (by omega), hm 1 4 (by omega) (by omega) (by omega),
      hm 2 4 (by omega) (by omega) (by omega), hm 3 4 (by omega) (by omega) (by omega),
      hm 0 5 (by omega) (by omega) (by omega), hm 1 5 (by omega) (by omega) (by omega),
      hm 2 5 (by omega) (by omega) (by omega), hm 3 5 (by omega) (by omega) (by omega),
      hm 4 5 (by omega) (by omega) (by omega)]

theorem applyPermList_assoc (S π ρ : List Nat) (hπ : π ∈ allPerms6) (hρ : ρ ∈ allPerms6) :
    applyPermList (applyPermList S π) ρ = applyPermList S (applyPermList π ρ) := by
  obtain ⟨hπl, _, _⟩ := (injFrom_mem_iff 6 nodup_0to5 π).mp hπ
  obtain ⟨hρl, _, hρs⟩ := (injFrom_mem_iff 6 nodup_0to5 ρ).mp hρ
  unfold applyPermList
  rw [List.map_map]
  apply List.map_congr_left
  intro k hk
  have hk6 : k < 6 := by have := hρs k hk; simp at this; omega
  have hk1 : k < (π.map fun i => S.getD i 0).length := by simp [hπl, hk6]
  simp only [Function.comp_apply]
  rw [list_getD_eq_getElem _ k hk1, List.getElem_map, ← list_getD_eq_getElem π k (by omega) 0]

theorem relabel6_compose (m : Nat) {π ρ : List Nat} (hπ : π ∈ allPerms6) (hρ : ρ ∈ allPerms6) :
    relabel6 (relabel6 m π) ρ = relabel6 m (applyPermList π ρ) := by
  have h1 : relabel6 m π = maskOf6 m (applyPermList [0, 1, 2, 3, 4, 5] π) := by
    unfold relabel6 maskOf6 applyPermList
    obtain ⟨hπl, _, hπs⟩ := (injFrom_mem_iff 6 nodup_0to5 π).mp hπ
    have hget (k : Nat) (hk : k < 6) :
        (π.map (fun i => ([0, 1, 2, 3, 4, 5] : List Nat).getD i 0)).getD k 0 = π.getD k 0 := by
      have hk1 : k < (π.map (fun i => ([0, 1, 2, 3, 4, 5] : List Nat).getD i 0)).length := by simp [hπl, hk]
      rw [list_getD_eq_getElem _ k hk1, List.getElem_map, ← list_getD_eq_getElem π k (by omega) 0]
      have hpk : π.getD k 0 < 6 := by
        have hkπ : k < π.length := by omega
        rw [list_getD_eq_getElem π k hkπ]; have := hπs π[k] (List.getElem_mem hkπ); simp at this; omega
      match π.getD k 0, hpk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, hpk => omega
    repeat rw [hget _ (by omega)]
  have h2 : relabel6 (relabel6 m π) ρ = maskOf6 m (applyPermList (applyPermList [0, 1, 2, 3, 4, 5] π) ρ) := by
    rw [h1, ← maskOf6_applyPermList m (applyPermList [0, 1, 2, 3, 4, 5] π) ρ hρ]
  rw [h2, applyPermList_assoc [0, 1, 2, 3, 4, 5] π ρ hπ hρ]
  unfold relabel6 maskOf6
  have hget2 (k : Nat) (hk : k < 6) :
      (applyPermList [0, 1, 2, 3, 4, 5] (applyPermList π ρ)).getD k 0 = (applyPermList π ρ).getD k 0 := by
    obtain ⟨hπl, _, hπs⟩ := (injFrom_mem_iff 6 nodup_0to5 π).mp hπ
    obtain ⟨hρl, _, hρs⟩ := (injFrom_mem_iff 6 nodup_0to5 ρ).mp hρ
    let σ := applyPermList π ρ
    have hlen : σ.length = 6 := by simp [σ, applyPermList, hρl]
    have hlt6 : σ.getD k 0 < 6 := by
      have hkσ : k < σ.length := by omega
      rw [list_getD_eq_getElem σ k hkσ]
      simp only [σ, applyPermList, List.getElem_map]
      have hkρ : k < ρ.length := by omega
      have hrk : ρ[k] < 6 := by have := hρs ρ[k] (List.getElem_mem hkρ); simp at this; omega
      have hπk : ρ[k] < π.length := by omega
      rw [list_getD_eq_getElem π ρ[k] hπk]
      have := hπs π[ρ[k]] (List.getElem_mem hπk); simp at this; omega
    have hk1 : k < (applyPermList [0, 1, 2, 3, 4, 5] σ).length := by
      simp [applyPermList, hlen, hk]
    change (applyPermList [0, 1, 2, 3, 4, 5] σ).getD k 0 = σ.getD k 0
    rw [list_getD_eq_getElem _ k hk1]
    simp only [applyPermList, List.getElem_map]
    rw [← list_getD_eq_getElem σ k (by omega) 0]
    match σ.getD k 0, hlt6 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, hlt6 => omega
  repeat rw [hget2 _ (by omega)]

def evalT6At (Q : Array (Array Int)) (g : Nat) (θ : List Nat) (u v : Nat) : Int :=
  let nu := nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) u
  let nv := nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) v
  (Q.getD nu #[]).getD nv 0

def mkBlock6 (rootMask : Nat) (Q : Array (Array Int)) : FlagBlock :=
  ⟨6, 64, fun m => if m / 64 == rootMask then m % 64 else 64, Q⟩

theorem nbhdMask6_lt (g v0 v1 v2 v3 v4 v5 u : Nat) : nbhdMask6 g v0 v1 v2 v3 v4 v5 u < 64 := by
  unfold nbhdMask6
  have h0 : (if hasEdge g v0 u then 1 else 0) ≤ 1 := by split <;> omega
  have h1 : (if hasEdge g v1 u then 2 else 0) ≤ 2 := by split <;> omega
  have h2 : (if hasEdge g v2 u then 4 else 0) ≤ 4 := by split <;> omega
  have h3 : (if hasEdge g v3 u then 8 else 0) ≤ 8 := by split <;> omega
  have h4 : (if hasEdge g v4 u then 16 else 0) ≤ 16 := by split <;> omega
  have h5 : (if hasEdge g v5 u then 32 else 0) ≤ 32 := by split <;> omega
  omega

theorem halfSym8_t6_eq (nAct : Nat) (rootMask6 : Array Nat) (Q6 : Array (Array (Array Int)))
    (aut6 : Array (List (List Nat)))
    (haut_nd : ∀ τ, τ < rootMask6.size → (aut6.getD τ []).Nodup)
    (haut_sub : ∀ τ, τ < rootMask6.size → ∀ ρ ∈ aut6.getD τ [], ρ ∈ allPerms6)
    (haut_fix : ∀ τ, τ < rootMask6.size → ∀ ρ ∈ aut6.getD τ [],
      relabel6 (rootMask6.getD τ 0) ρ = rootMask6.getD τ 0)
    (haut_disj : ∀ τ, τ < rootMask6.size → ∀ ρ ∈ allPerms6, ∀ τ', τ' < nAct →
      relabel6 (rootMask6.getD τ 0) ρ = rootMask6.getD τ' 0 → τ' = τ ∧ ρ ∈ aut6.getD τ [])
    (g : Nat) (wit : List Nat → Nat × List Nat)
    (hwit : ∀ uv ∈ sublistsInc 2 (List.range 8),
      let S := eraseList (List.range 8) uv
      let (τ, π0) := wit S
      τ < rootMask6.size ∧ π0 ∈ allPerms6 ∧ relabel6 (maskOf6 g S) π0 = rootMask6.getD τ 0) :
    halfSym8 (evalBlockList ((List.range nAct).map fun τ => mkBlock6 (rootMask6.getD τ 0) (Q6.getD τ #[]))) g =
      sumListInt (sublistsInc 2 (List.range 8)) (fun uv =>
        let u := uv.getD 0 0
        let v := uv.getD 1 0
        let S := eraseList (List.range 8) uv
        let (τ, π0) := wit S
        if τ < nAct then
          sumListInt (aut6.getD τ []) (fun ρ =>
            let θ := applyPermList (applyPermList S π0) ρ
            evalT6At (Q6.getD τ #[]) g θ u v + evalT6At (Q6.getD τ #[]) g θ v u)
        else 0) := by
  let bs := (List.range nAct).map fun τ => mkBlock6 (rootMask6.getD τ 0) (Q6.getD τ #[])
  unfold halfSym8
  have hswap : sumListInt allPerms8 (fun p => evalBlockList bs (relabel8 g p false)) =
      sumListInt allPerms8 (fun q => evalBlockList bs (relabel8 g (q.drop 2 ++ q.take 2) false)) := by
    symm
    refine sumListInt_bij allPerms8_nodup allPerms8_nodup
      (fun q => q.drop 2 ++ q.take 2) (fun p => p.drop 6 ++ p.take 6) ?_ ?_ ?_ ?_
      (fun p => evalBlockList bs (relabel8 g p false))
    · intro q hq
      obtain ⟨hl, hnd, hlt⟩ := (allPerms8_mem_iff q).mp hq
      rw [allPerms8_mem_iff]
      refine ⟨by simp [hl], ?_, fun x hx => by
        rw [List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hlt x (List.mem_of_mem_drop h1)
        · exact hlt x (List.mem_of_mem_take h2)⟩
      have hnd_sp : (q.take 2 ++ q.drop 2).Nodup := by rwa [List.take_append_drop]
      have hnd1 : (q.take 2).Nodup := (List.nodup_append.mp hnd_sp).1
      have hnd2 : (q.drop 2).Nodup := (List.nodup_append.mp hnd_sp).2.1
      have hdisj := (List.nodup_append.mp hnd_sp).2.2
      exact nodup_append_of hnd2 hnd1 (fun x hx2 hx1 => hdisj x hx1 x hx2 rfl)
    · intro p hp
      obtain ⟨hl, hnd, hlt⟩ := (allPerms8_mem_iff p).mp hp
      rw [allPerms8_mem_iff]
      refine ⟨by simp [hl], ?_, fun x hx => by
        rw [List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hlt x (List.mem_of_mem_drop h1)
        · exact hlt x (List.mem_of_mem_take h2)⟩
      have hnd_sp : (p.take 6 ++ p.drop 6).Nodup := by rwa [List.take_append_drop]
      have hnd1 : (p.take 6).Nodup := (List.nodup_append.mp hnd_sp).1
      have hnd2 : (p.drop 6).Nodup := (List.nodup_append.mp hnd_sp).2.1
      have hdisj := (List.nodup_append.mp hnd_sp).2.2
      exact nodup_append_of hnd2 hnd1 (fun x hx2 hx1 => hdisj x hx1 x hx2 rfl)
    · intro q hq
      obtain ⟨hl, _, _⟩ := (allPerms8_mem_iff q).mp hq
      have hdlen : (q.drop 2).length = 6 := by simp [hl]
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
          ← hdlen, List.drop_length, List.take_length, List.nil_append, List.take_append_drop]
    · intro p hp
      obtain ⟨hl, _, _⟩ := (allPerms8_mem_iff p).mp hp
      have hdlen : (p.drop 6).length = 2 := by simp [hl]
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
          ← hdlen, List.drop_length, List.take_length, List.nil_append, List.take_append_drop]
  rw [hswap]
  unfold allPerms8
  have h26 : (8 : Nat) = 2 + 6 := rfl
  rw [h26, injFrom_add 2 6 (List.range 8), sumListInt_flatMap,
      sumListInt_injFrom_partition 2 range8_strictIncNat]
  apply sumListInt_congr; intro uv huv
  obtain ⟨huvl, huvi, huvs⟩ := (sublistsInc_mem_iff 2 range8_strictIncNat uv).mp huv
  have huvnd := strictIncNat_nodup huvi
  have hS_inc := eraseList_strictIncNat range8_strictIncNat uv
  have huv_inj : uv ∈ injFrom 2 (List.range 8) :=
    (injFrom_mem_iff 2 List.nodup_range uv).mpr ⟨huvl, huvnd, huvs⟩
  have hS_len : (eraseList (List.range 8) uv).length = 6 := by
    rw [length_eraseList_of_injFrom huv_inj, List.length_range]
  have hSnd := strictIncNat_nodup hS_inc
  match uv, huvl, huvi, huvs, huvnd, hS_inc, hS_len, hSnd, hwit uv huv with
  | [u, v], _, huvi', huvs', huvnd', hS_inc', hS_len', hSnd', hw =>
    have huv_ne : u ≠ v := by have := huvi'.1; omega
    have hinj2_eq : injFrom 2 [u, v] = [[u, v], [v, u]] := by
      simp [injFrom, huv_ne]
    have her_swap : eraseList (List.range 8) [v, u] = eraseList (List.range 8) [u, v] :=
      eraseList_eq_of_mem_iff range8_strictIncNat (fun x => by simp; exact Or.comm)
    rw [hinj2_eq]
    simp only [sumListInt, Int.add_zero, her_swap, sumListInt_map]
    rw [← sumListInt_add]
    let S := eraseList (List.range 8) [u, v]
    have hdrop2 : ∀ (a b : Nat) (θ : List Nat),
        (([a, b] ++ θ).drop 2 ++ ([a, b] ++ θ).take 2) = θ ++ [a, b] := fun _ _ _ => rfl
    have hsimp_θ : ∀ θ ∈ injFrom 6 S,
        evalBlockList bs (relabel8 g (([u, v] ++ θ).drop 2 ++ ([u, v] ++ θ).take 2) false) +
        evalBlockList bs (relabel8 g (([v, u] ++ θ).drop 2 ++ ([v, u] ++ θ).take 2) false) =
        sumListInt (List.range nAct) (fun τ' =>
          if maskOf6 g θ == rootMask6.getD τ' 0 then
            evalT6At (Q6.getD τ' #[]) g θ u v + evalT6At (Q6.getD τ' #[]) g θ v u
          else 0) := by
      intro θ hθ
      obtain ⟨hθl, hθnd, hθs⟩ := (injFrom_mem_iff 6 hSnd' θ).mp hθ
      have hp_uv : θ ++ [u, v] ∈ allPerms8 := by
        rw [allPerms8_mem_iff]
        have hSsub : ∀ x ∈ S, x < 8 := fun x hx => by
          dsimp only [S] at hx
          rw [eraseList_eq_filter_not_mem (l := List.range 8) List.nodup_range [u, v], List.mem_filter] at hx
          exact List.mem_range.mp hx.1
        have hSnot : ∀ x ∈ S, x ≠ u ∧ x ≠ v := fun x hx => by
          dsimp only [S] at hx
          rw [eraseList_eq_filter_not_mem (l := List.range 8) List.nodup_range [u, v], List.mem_filter] at hx
          simp at hx; exact hx.2
        refine ⟨by simp [hθl], nodup_append_of hθnd huvnd' (fun x hx hmem => ?_), fun x hx => ?_⟩
        · have hn := hSnot x (hθs x hx); simp at hmem; rcases hmem with rfl | rfl <;> omega
        · rw [List.mem_append] at hx
          rcases hx with h1 | h2
          · exact hSsub x (hθs x h1)
          · exact List.mem_range.mp (huvs' x h2)
      have hp_vu : θ ++ [v, u] ∈ allPerms8 := by
        rw [allPerms8_mem_iff]
        obtain ⟨hl1, hnd1, hlt1⟩ := (allPerms8_mem_iff (θ ++ [u, v])).mp hp_uv
        refine ⟨by simp [hθl], ?_, fun x hx => by
          apply hlt1 x; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with h1 | rfl | rfl
          · exact Or.inl h1
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)⟩
        have hSnot : ∀ x ∈ S, x ≠ u ∧ x ≠ v := fun x hx => by
          dsimp only [S] at hx
          rw [eraseList_eq_filter_not_mem (l := List.range 8) List.nodup_range [u, v], List.mem_filter] at hx
          simp at hx; exact hx.2
        exact nodup_append_of hθnd (by simp [Ne.symm huv_ne]) (fun x hx hmem => by
          have hn := hSnot x (hθs x hx); simp at hmem; rcases hmem with rfl | rfl <;> omega)
      rw [hdrop2, hdrop2]
      unfold evalBlockList
      simp only [bs, sumListInt_map]
      rw [← sumListInt_add]
      apply sumListInt_congr; intro τ' _
      unfold evalBlock mkBlock6
      have hfm1 := flagMask6_relabel8 g hp_uv
      have hfm2 := flagMask6_relabel8 g hp_vu
      have htk1 : (θ ++ [u, v]).take 6 = θ := by rw [List.take_append_of_le_length (by omega), ← hθl, List.take_length]
      have htk2 : (θ ++ [v, u]).take 6 = θ := by rw [List.take_append_of_le_length (by omega), ← hθl, List.take_length]
      have hget_app : ∀ (a b : Nat), (θ ++ [a, b]).getD 6 0 = a ∧ (θ ++ [a, b]).getD 7 0 = b := by
        intro a b
        rcases θ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hθl
        exact ⟨rfl, rfl⟩
      have hg61 := (hget_app u v).1
      have hg71 := (hget_app u v).2
      have hg62 := (hget_app v u).1
      have hg72 := (hget_app v u).2
      rw [hfm1.1, hfm1.2, hfm2.1, hfm2.2, htk1, htk2, hg61, hg71, hg62, hg72]
      unfold maskOf61 evalT6At maskOf6
      dsimp only
      have hnu := nbhdMask6_lt g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) u
      have hnv := nbhdMask6_lt g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) v
      have hdiv1 : (subMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) * 64 +
          nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) u) / 64 =
          subMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) := by omega
      have hmod1 : (subMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) * 64 +
          nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) u) % 64 =
          nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) u := by omega
      have hdiv2 : (subMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) * 64 +
          nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) v) / 64 =
          subMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) := by omega
      have hmod2 : (subMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) * 64 +
          nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) v) % 64 =
          nbhdMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) v := by omega
      rw [hdiv1, hmod1, hdiv2, hmod2]
      cases hcmp : (subMask6 g (θ.getD 0 0) (θ.getD 1 0) (θ.getD 2 0) (θ.getD 3 0) (θ.getD 4 0) (θ.getD 5 0) == rootMask6.getD τ' 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.false_and, Int.add_zero]
      · simp only [↓reduceIte, hnu, hnv, decide_true, Bool.true_and]
    rw [sumListInt_congr _ _ _ hsimp_θ]
    dsimp only [S] at hw ⊢
    rcases hpair : wit S with ⟨τ, π0⟩
    rw [hpair] at hw
    obtain ⟨hτ_lt, hπ0_mem, hπ0_eq⟩ := hw
    let S0 := applyPermList S π0
    have hSl : S.length = 6 := hS_len'
    have hS0_mem : S0 ∈ injFrom 6 S := by
      obtain ⟨hπl, hπnd, hπs⟩ := (injFrom_mem_iff 6 nodup_0to5 π0).mp hπ0_mem
      refine (injFrom_mem_iff 6 hSnd' S0).mpr ⟨by simp [S0, applyPermList, hπl], ?_, ?_⟩
      · apply nodup_map_of_inj_on hπnd
        intro a ha b hb hab
        have ha6 : a < 6 := by have := hπs a ha; simp at this; omega
        have hb6 : b < 6 := by have := hπs b hb; simp at this; omega
        rw [list_getD_eq_getElem S a (by omega), list_getD_eq_getElem S b (by omega)] at hab
        exact nodup_getElem_inj hSnd' (by omega) (by omega) hab
      · intro y hy; dsimp only [S0] at hy; rw [applyPermList, List.mem_map] at hy; rcases hy with ⟨i, hi, rfl⟩
        have hi6 : i < 6 := by have := hπs i hi; simp at this; omega
        have hiS : i < S.length := by omega
        rw [list_getD_eq_getElem S i hiS]; exact List.getElem_mem hiS
    obtain ⟨hS0l, hS0nd, hS0sub⟩ := (injFrom_mem_iff 6 hSnd' S0).mp hS0_mem
    have hS0_iff := mem_iff_of_injFrom_same_len hS_len' hSnd' hS0_mem
    let invIdx6 : Nat → Nat := fun x => (([0, 1, 2, 3, 4, 5] : List Nat).find? (fun i => S0.getD i 0 == x)).getD 0
    have hinv_S0 : ∀ i, i < 6 → invIdx6 (S0.getD i 0) = i := by
      intro i hi; unfold invIdx6
      have hmi : i ∈ ([0, 1, 2, 3, 4, 5] : List Nat) := by
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp | _ + 6, hi => omega
      have hsome : ∃ j, ([0, 1, 2, 3, 4, 5] : List Nat).find? (fun k => S0.getD k 0 == S0.getD i 0) = some j := by
        cases hf : ([0, 1, 2, 3, 4, 5] : List Nat).find? (fun k => S0.getD k 0 == S0.getD i 0) with
        | some j => exact ⟨j, rfl⟩
        | none => have := List.find?_eq_none.mp hf i hmi; exact absurd (beq_iff_eq.mpr rfl) this
      rcases hsome with ⟨j, hj⟩; rw [hj, Option.getD_some]
      have hjm := List.mem_of_find?_eq_some hj; have hjp := List.find?_some hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hjm hjp
      have hj6 : j < 6 := by rcases hjm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      rw [list_getD_eq_getElem S0 j (by omega), list_getD_eq_getElem S0 i (by omega)] at hjp
      exact nodup_getElem_inj hS0nd (by omega) (by omega) hjp
    have hS0_inv : ∀ x ∈ S, invIdx6 x < 6 ∧ S0.getD (invIdx6 x) 0 = x := by
      intro x hx
      have hx0 : x ∈ S0 := (hS0_iff x).mpr hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx0
      have hi6 : i < 6 := by omega
      have heq : S0[i]'hi = S0.getD i 0 := (list_getD_eq_getElem S0 i hi 0).symm
      rw [heq, hinv_S0 i hi6]; exact ⟨hi6, rfl⟩
    have hbij6 :
        sumListInt (injFrom 6 S) (fun θ =>
          sumListInt (List.range nAct) (fun τ' =>
            if maskOf6 g θ == rootMask6.getD τ' 0 then
              evalT6At (Q6.getD τ' #[]) g θ u v + evalT6At (Q6.getD τ' #[]) g θ v u
            else 0)) =
        sumListInt allPerms6 (fun ρ =>
          let θ := applyPermList S0 ρ
          sumListInt (List.range nAct) (fun τ' =>
            if maskOf6 g θ == rootMask6.getD τ' 0 then
              evalT6At (Q6.getD τ' #[]) g θ u v + evalT6At (Q6.getD τ' #[]) g θ v u
            else 0)) := by
      symm
      refine sumListInt_bij allPerms6_nodup (injFrom_nodup 6 hSnd')
        (applyPermList S0) (fun θ => θ.map invIdx6) ?_ ?_ ?_ ?_
        (fun θ => sumListInt (List.range nAct) fun τ' =>
          if maskOf6 g θ == rootMask6.getD τ' 0 then
            evalT6At (Q6.getD τ' #[]) g θ u v + evalT6At (Q6.getD τ' #[]) g θ v u
          else 0)
      · intro ρ hρ
        obtain ⟨hl, hnd, hsub⟩ := (injFrom_mem_iff 6 nodup_0to5 ρ).mp hρ
        refine (injFrom_mem_iff 6 hSnd' _).mpr ⟨by simp [applyPermList, hl], ?_, ?_⟩
        · apply nodup_map_of_inj_on hnd; intro a ha b hb hab
          have ha6 : a < 6 := by have := hsub a ha; simp at this; omega
          have hb6 : b < 6 := by have := hsub b hb; simp at this; omega
          rw [list_getD_eq_getElem S0 a (by omega), list_getD_eq_getElem S0 b (by omega)] at hab
          exact nodup_getElem_inj hS0nd (by omega) (by omega) hab
        · intro y hy; rw [applyPermList, List.mem_map] at hy; rcases hy with ⟨i, hi, rfl⟩
          have hi6 : i < 6 := by have := hsub i hi; simp at this; omega
          have hiS0 : i < S0.length := by omega
          rw [list_getD_eq_getElem S0 i hiS0]; exact hS0sub S0[i] (List.getElem_mem hiS0)
      · intro θ hθ
        obtain ⟨hl, hnd, hsub⟩ := (injFrom_mem_iff 6 hSnd' θ).mp hθ
        refine (injFrom_mem_iff 6 nodup_0to5 _).mpr ⟨by simp [hl], ?_, ?_⟩
        · apply nodup_map_of_inj_on hnd; intro a ha b hb hab
          have h1 := (hS0_inv a (hsub a ha)).2; have h2 := (hS0_inv b (hsub b hb)).2
          rw [hab] at h1; exact h1.symm.trans h2
        · intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
          have hlt := (hS0_inv x (hsub x hx)).1
          match h : invIdx6 x, hlt with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp | _ + 6, hlt => omega
      · intro ρ hρ
        obtain ⟨_, _, hsub⟩ := (injFrom_mem_iff 6 nodup_0to5 ρ).mp hρ
        unfold applyPermList; rw [List.map_map]; apply list_map_id_of ρ; intro i hi
        have hi6 : i < 6 := by have := hsub i hi; simp at this; omega
        exact hinv_S0 i hi6
      · intro θ hθ
        obtain ⟨_, _, hsub⟩ := (injFrom_mem_iff 6 hSnd' θ).mp hθ
        unfold applyPermList; rw [List.map_map]; apply list_map_id_of θ; intro x hx
        exact (hS0_inv x (hsub x hx)).2
    rw [hbij6]
    have hmask_ρ : ∀ ρ ∈ allPerms6,
        maskOf6 g (applyPermList S0 ρ) = relabel6 (rootMask6.getD τ 0) ρ := by
      intro ρ hρ
      dsimp only [S0]
      rw [applyPermList_assoc S π0 ρ hπ0_mem hρ,
          maskOf6_applyPermList g S (applyPermList π0 ρ) (by
            obtain ⟨hl1, hnd1, hs1⟩ := (injFrom_mem_iff 6 nodup_0to5 π0).mp hπ0_mem
            obtain ⟨hl2, hnd2, hs2⟩ := (injFrom_mem_iff 6 nodup_0to5 ρ).mp hρ
            refine (injFrom_mem_iff 6 nodup_0to5 _).mpr ⟨by simp [applyPermList, hl2], ?_, ?_⟩
            · apply nodup_map_of_inj_on hnd2; intro a ha b hb hab
              have ha6 : a < 6 := by have := hs2 a ha; simp at this; omega
              have hb6 : b < 6 := by have := hs2 b hb; simp at this; omega
              rw [list_getD_eq_getElem π0 a (by omega), list_getD_eq_getElem π0 b (by omega)] at hab
              exact nodup_getElem_inj hnd1 (by omega) (by omega) hab
            · intro y hy; rw [applyPermList, List.mem_map] at hy; rcases hy with ⟨i, hi, rfl⟩
              have hi6 : i < 6 := by have := hs2 i hi; simp at this; omega
              have hiπ0 : i < π0.length := by omega
              rw [list_getD_eq_getElem π0 i hiπ0]; exact hs1 π0[i] (List.getElem_mem hiπ0)),
          ← relabel6_compose (maskOf6 g S) hπ0_mem hρ, hπ0_eq]
    by_cases hact : τ < nAct
    · simp only [hact, ↓reduceIte]
      have hρ_val : ∀ ρ ∈ allPerms6,
          sumListInt (List.range nAct) (fun τ' =>
            if maskOf6 g (applyPermList S0 ρ) == rootMask6.getD τ' 0 then
              evalT6At (Q6.getD τ' #[]) g (applyPermList S0 ρ) u v +
              evalT6At (Q6.getD τ' #[]) g (applyPermList S0 ρ) v u
            else 0) =
          if (aut6.getD τ []).contains ρ then
            evalT6At (Q6.getD τ #[]) g (applyPermList S0 ρ) u v +
            evalT6At (Q6.getD τ #[]) g (applyPermList S0 ρ) v u
          else 0 := by
        intro ρ hρ
        rw [hmask_ρ ρ hρ]
        have hτ_mem : τ ∈ List.range nAct := List.mem_range.mpr hact
        rw [sumListInt_eq_add_erase hτ_mem]
        have hrest0 : sumListInt ((List.range nAct).erase τ) (fun τ' =>
            if relabel6 (rootMask6.getD τ 0) ρ == rootMask6.getD τ' 0 then
              evalT6At (Q6.getD τ' #[]) g (applyPermList S0 ρ) u v +
              evalT6At (Q6.getD τ' #[]) g (applyPermList S0 ρ) v u
            else 0) = 0 := by
          have hz : ∀ τ' ∈ (List.range nAct).erase τ,
              (if relabel6 (rootMask6.getD τ 0) ρ == rootMask6.getD τ' 0 then
                evalT6At (Q6.getD τ' #[]) g (applyPermList S0 ρ) u v +
                evalT6At (Q6.getD τ' #[]) g (applyPermList S0 ρ) v u
               else 0) = 0 := by
            intro τ' hτ'
            have hne : τ' ≠ τ := fun h => not_mem_erase_of_nodup List.nodup_range τ (by rw [h] at hτ'; exact hτ')
            have hlt' : τ' < nAct := List.mem_range.mp (List.mem_of_mem_erase hτ')
            cases heq : (relabel6 (rootMask6.getD τ 0) ρ == rootMask6.getD τ' 0)
            · rfl
            · exact absurd (haut_disj τ hτ_lt ρ hρ τ' hlt' (beq_iff_eq.mp heq)).1 hne
          rw [sumListInt_congr _ _ _ hz, sumListInt_zero_fn]
        rw [hrest0, Int.add_zero]
        by_cases hmem : ρ ∈ aut6.getD τ []
        · have hcont : (aut6.getD τ []).contains ρ = true := List.contains_iff_mem.mpr hmem
          have hfix := haut_fix τ hτ_lt ρ hmem
          simp only [hcont, hfix, beq_self_eq_true, ↓reduceIte]
        · have hcont : (aut6.getD τ []).contains ρ = false := by
            cases hc : (aut6.getD τ []).contains ρ with
            | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc) hmem
          cases heq : (relabel6 (rootMask6.getD τ 0) ρ == rootMask6.getD τ 0)
          · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
          · exact absurd (haut_disj τ hτ_lt ρ hρ τ hact (beq_iff_eq.mp heq)).2 hmem
      rw [sumListInt_congr _ _ _ hρ_val, sumListInt_filter_split allPerms6 (fun ρ => (aut6.getD τ []).contains ρ)]
      have hzero_out : sumListInt (allPerms6.filter (fun ρ => !((aut6.getD τ []).contains ρ))) (fun ρ =>
          if (aut6.getD τ []).contains ρ then
            evalT6At (Q6.getD τ #[]) g (applyPermList S0 ρ) u v +
            evalT6At (Q6.getD τ #[]) g (applyPermList S0 ρ) v u
          else 0) = 0 := by
        have hz : ∀ ρ ∈ allPerms6.filter (fun ρ => !((aut6.getD τ []).contains ρ)),
            (if (aut6.getD τ []).contains ρ then
              evalT6At (Q6.getD τ #[]) g (applyPermList S0 ρ) u v +
              evalT6At (Q6.getD τ #[]) g (applyPermList S0 ρ) v u
            else 0) = 0 := by
          intro ρ hρ; rw [List.mem_filter] at hρ
          have h1 := hρ.2; cases hc : (aut6.getD τ []).contains ρ <;> simp_all
        rw [sumListInt_congr _ _ _ hz, sumListInt_zero_fn]
      rw [hzero_out, Int.add_zero]
      have hkeep : ∀ ρ ∈ allPerms6.filter (fun ρ => (aut6.getD τ []).contains ρ),
          (if (aut6.getD τ []).contains ρ then
            evalT6At (Q6.getD τ #[]) g (applyPermList S0 ρ) u v +
            evalT6At (Q6.getD τ #[]) g (applyPermList S0 ρ) v u
          else 0) =
          evalT6At (Q6.getD τ #[]) g (applyPermList S0 ρ) u v +
          evalT6At (Q6.getD τ #[]) g (applyPermList S0 ρ) v u := by
        intro ρ hρ; rw [List.mem_filter] at hρ; simp only [hρ.2, ↓reduceIte]
      rw [sumListInt_congr _ _ _ hkeep]
      apply sumListInt_eq_of_nodup_equiv (allPerms6_nodup.filter _) (haut_nd τ hτ_lt)
      intro ρ; rw [List.mem_filter, List.contains_iff_mem]
      exact ⟨fun h => h.2, fun h => ⟨haut_sub τ hτ_lt ρ h, h⟩⟩
    · simp only [hact, ↓reduceIte]
      have hz_all : ∀ ρ ∈ allPerms6,
          sumListInt (List.range nAct) (fun τ' =>
            if maskOf6 g (applyPermList S0 ρ) == rootMask6.getD τ' 0 then
              evalT6At (Q6.getD τ' #[]) g (applyPermList S0 ρ) u v +
              evalT6At (Q6.getD τ' #[]) g (applyPermList S0 ρ) v u
            else 0) = 0 := by
        intro ρ hρ; rw [hmask_ρ ρ hρ]
        have hz : ∀ τ' ∈ List.range nAct,
            (if relabel6 (rootMask6.getD τ 0) ρ == rootMask6.getD τ' 0 then
              evalT6At (Q6.getD τ' #[]) g (applyPermList S0 ρ) u v +
              evalT6At (Q6.getD τ' #[]) g (applyPermList S0 ρ) v u
            else 0) = 0 := by
          intro τ' hτ'
          have hlt' : τ' < nAct := List.mem_range.mp hτ'
          cases heq : (relabel6 (rootMask6.getD τ 0) ρ == rootMask6.getD τ' 0)
          · rfl
          · have heq' := (haut_disj τ hτ_lt ρ hρ τ' hlt' (beq_iff_eq.mp heq)).1
            omega
        rw [sumListInt_congr _ _ _ hz, sumListInt_zero_fn]
      rw [sumListInt_congr _ _ _ hz_all, sumListInt_zero_fn]

end C89bRamseyK5
