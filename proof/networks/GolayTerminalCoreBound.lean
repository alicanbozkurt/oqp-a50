import Proof.GolayLightconeBounds

/-! # EXP-065: Conditional terminal-core lower bound (`G ≥ 35`)

EXP-082 discharges the core and cut premises for arbitrary valid circuits
in Proof.GolayCircuitCoreBound and proves Golay.circuit_cnot_ge_35.

Directly over the canonical full ancilla-free 23-qubit Clifford model (`Proof.Core`,
`Proof.Lemmas.Code`, `Proof.Lemmas.Linear`, `Proof.Lemmas.Exact`), we formalize:

1. **Exact Algebraic Golay Entropy Floor (`golay_target_shortened_card_le`)**:
   Using ONLY `minimal_zero` (`d(S) ≥ 8`) and `minimal_word` (`d(C) ≥ 7`), we prove that
   for EVERY output subset `A : Wire → Bool` with `|A| ≤ 11`, every duplicate-free list `L`
   of target stabilizers `TargetPa` supported inside `A` satisfies:
     `L.length ≤ 2 ^ (subsetCard A - exactSizeFloor (subsetCard A))`
   where `exactSizeFloor` is the exact Golay minimum entropy by subset cardinality
   `[0, 1, 2, 3, 4, 5, 6, 6, 6, 7, 8, 8]`, dominating `entropyFloor k = min 6 (min k (23 - k))`.

2. **Terminal-Marked Cubic Multigraph Cluster Inequalities (Loops & Parallel Edges Preserved)**:
   Representing ANY terminal-marked cubic multigraph on `B` core vertices via `3 * B` half-edges
   with a fixed-point-free involution `mate` (allowing arbitrary self-loops and parallel edges)
   and symmetric edge mark counts `m_e ∈ {0, 1, 2}` totaling `23` marks (`∑_{h} m(h) = 46`), we
   derive from `2 * L(U) ≤ 2 * b(U)` for connected sets `U` of size `1 ≤ |U| ≤ 3`:
     - `load v ≤ 3`,
     - `m(h) ≤ load (oppV h)` and `load (vOf h) + load (oppV h) ≤ m(h) + 4` (including loops),
     - `load v + load (oppV e) + load (oppV f) ≤ m(e) + m(f) + 5` for distinct half-edges `e ≠ f`
       (including all parallel-edge, loop+edge, and double-loop cases).

3. **Exact Antisymmetric Discharging Certificate & Universal Bound `G ≥ 35`**:
   Over all `73` admissible unordered local types (out of `364` triples from `{0,1,2} × {0,1,2,3}`,
   with exactly `20` tight types), we prove `3 * s + ∑_{i < 3} beta s t_i m_i ≤ 6` in the Lean
   kernel (without external trust), prove global involution cancellation `∑_h beta(h) = 0`
   (including loops), deduce `23 ≤ B`, and for even `B = 2 * G - 46` prove `24 ≤ B` and **`35 ≤ G`**.

4. **Degree-2 Suppression Cut Preservation (`suppress_deg2_exact_cut`) & Circuit-Core Accounting**:
   We formally prove that suppressing any degree-2 vertex in a finite multigraph preserves exact
   cut capacity on all remaining vertices (preserving loops and parallel edges), and that `2G` gate
   endpoints minus `23` wire starts minus `23` leaf neighbors yields even `B = 2 * G - 46`.

5. **Exact Full-Clifford Spacetime Cut-Capacity Steps on `Proof.Core.Circuit`**:
   Directly over `Proof.Core.Circuit` (`oneP`, `cxP`, `flattenCircuit`), we prove exact image-size
   bounds for local Cliffords (`0` cost), CNOT gates (`0` local / `1` crossing), and temporal wire
   flips (`1` bond cost).

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace Golay

/-! ## Section 0: Pure Lean 4 Std Finite-Equality & List Helpers -/

private theorem fin_fn_eq_iff {α : Type} [DecidableEq α] (f g : Wire → α) :
    f = g ↔ wires.all (fun i => decide (f i = g i)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i _; subst h; simp
  · intro h; funext i
    exact of_decide_eq_true (h i (List.mem_finRange i))

instance decEqBits : DecidableEq Bits := fun f g =>
  if h : wires.all (fun i => decide (f i = g i)) = true then
    isTrue ((fin_fn_eq_iff f g).mpr h)
  else
    isFalse (fun e => h ((fin_fn_eq_iff f g).mp e))

instance decEqPa : DecidableEq Pa := fun f g =>
  if h : wires.all (fun i => decide (f i = g i)) = true then
    isTrue ((fin_fn_eq_iff f g).mpr h)
  else
    isFalse (fun e => h ((fin_fn_eq_iff f g).mp e))

/-- Simple structural deduplication preserving exact membership and `Nodup`. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedupList xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedupList {α : Type} [DecidableEq α] (x : α) (L : List α) :
    x ∈ dedupList L ↔ x ∈ L := by
  induction L with
  | nil => simp [dedupList]
  | cons a xs ih =>
    simp only [dedupList]
    by_cases h : a ∈ dedupList xs
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx)
        · exact ih.mp h
        · exact hx
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedupList {α : Type} [DecidableEq α] (L : List α) : (dedupList L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    simp only [dedupList]
    by_cases h : a ∈ dedupList xs
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, ↓reduceIte]; exact List.nodup_cons.mpr ⟨h, ih⟩

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {L : List α} (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, heq⟩ := hmem
    exact ha (hinj y a heq ▸ hy)

theorem not_mem_erase_self_of_nodup {α : Type} [DecidableEq α] {a : α} {L : List α}
    (hnd : L.Nodup) : a ∉ L.erase a := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, hx]
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      rw [List.erase_cons, hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rintro (rfl | hm)
      · exact hxa rfl
      · exact ih hxs hm

theorem nodup_subset_len_le {α : Type} [DecidableEq α]
    {S N : List α} (hS : S.Nodup) (hsub : ∀ x ∈ S, x ∈ N) : S.length ≤ N.length := by
  induction S generalizing N with
  | nil => simp
  | cons a sa ih =>
    obtain ⟨ha, hsa⟩ := List.nodup_cons.mp hS
    have haN := hsub a (by simp)
    have hle := List.length_erase_of_mem haN
    have hpos := List.length_pos_of_mem haN
    have hrec := ih hsa (fun y hy =>
      (List.mem_erase_of_ne (fun e => by subst e; exact ha hy)).mpr (hsub y (by simp [hy])))
    simp only [List.length_cons]
    omega

/-! ## Section 1: Exact Algebraic Golay Shortened-Code & Entropy Floor Bounds -/

/-- Exact entropy floor `min(6, |A|, 23 - |A|)` for any subset size `k`. -/
def entropyFloor (k : Nat) : Nat :=
  min 6 (min k (23 - k))

/-- Sharp cardinality-only Golay entropy floor `[0,1,2,3,4,5,6,6,6,7,8,8,8,8,7,6,6,6,5,4,3,2,1,0]`. -/
def exactSizeFloor (k : Nat) : Nat :=
  let m := min k (23 - k)
  if m ≤ 6 then m
  else if m ≤ 8 then 6
  else if m = 9 then 7
  else 8

theorem entropyFloor_le_exactSizeFloor (k : Nat) :
    entropyFloor k ≤ exactSizeFloor k := by
  unfold entropyFloor exactSizeFloor
  dsimp only
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- Bit-vector support containment inside boolean subset `A`. -/
def BitsInside (A : Wire → Bool) (w : Bits) : Prop :=
  ∀ i : Wire, A i = false → w i = false

theorem bw_le_subsetCard {A : Wire → Bool} {w : Bits} (h : BitsInside A w) :
    bw w ≤ subsetCard A := by
  unfold bw subsetCard
  have aux : ∀ l : List Wire, over l (fun i => (w i).toNat) ≤ (l.filter A).length := by
    intro l
    induction l with
    | nil => simp [over]
    | cons x l ih =>
      rw [over_cons, List.filter_cons]
      cases hA : A x
      · have hx : w x = false := h x hA
        simp only [Bool.false_eq_true, ↓reduceIte, hx, Bool.toNat_false, Nat.zero_add]
        exact ih
      · have hle : (w x).toNat ≤ 1 := by cases w x <;> decide
        simp only [↓reduceIte, List.length_cons]
        omega
  exact aux wires

theorem no_nonzero_C_of_card_le_6 {A : Wire → Bool} {w : Bits}
    (hcard : subsetCard A ≤ 6) (hin : BitsInside A w) (hC : Orth w) :
    w = emptyW := by
  rcases minimal_word w (parity w 0) (orth_constant hC) with h0 | h7
  · exact h0
  · have := bw_le_subsetCard hin
    omega

theorem no_nonzero_S_of_card_le_7 {A : Wire → Bool} {w : Bits}
    (hcard : subsetCard A ≤ 7) (hin : BitsInside A w) (hS : dual w) :
    w = emptyW := by
  rcases minimal_zero w hS with h0 | h8
  · exact h0
  · have := bw_le_subsetCard hin
    omega

theorem orth_bx {u v : Bits} (hu : Orth u) (hv : Orth v) : Orth (bx u v) := by
  intro s hs
  rw [dot_comm, dot_second, dot_comm s u, dot_comm s v, hu s hs, hv s hs]
  rfl

theorem dual_bx {u v : Bits} (hu : dual u) (hv : dual v) : dual (bx u v) := by
  intro j
  rw [parity_add, hu j, hv j]
  rfl

theorem bx_eq_empty_iff (u v : Bits) : bx u v = emptyW ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp [bx, emptyW] at hi
    cases hu : u i <;> cases hv : v i <;> simp_all
  · intro h
    subst h
    funext i
    simp [bx, emptyW]

private theorem sum_3_xor_le_2 (a b : Bool) :
    a.toNat + b.toNat + (a ^^ b).toNat ≤ 2 := by
  cases a <;> cases b <;> decide

private theorem sum_7_xor_le_4 (a b c : Bool) :
    a.toNat + b.toNat + c.toNat + (a ^^ b).toNat + (a ^^ c).toNat +
      (b ^^ c).toNat + ((a ^^ b) ^^ c).toNat ≤ 4 := by
  cases a <;> cases b <;> cases c <;> decide

private theorem bw_triple_sum_le {A : Wire → Bool} {u v : Bits}
    (hu : BitsInside A u) (hv : BitsInside A v) :
    bw u + bw v + bw (bx u v) ≤ 2 * subsetCard A := by
  unfold bw subsetCard
  have aux : ∀ l : List Wire,
      over l (fun i => (u i).toNat) + over l (fun i => (v i).toNat) +
        over l (fun i => (bx u v i).toNat) ≤ 2 * (l.filter A).length := by
    intro l
    induction l with
    | nil => simp [over]
    | cons x l ih =>
      rw [over_cons, over_cons, over_cons, List.filter_cons]
      cases hA : A x
      · have hux := hu x hA
        have hvx := hv x hA
        have hbx : bx u v x = false := by simp [bx, hux, hvx]
        simp only [Bool.false_eq_true, ↓reduceIte, hux, hvx, hbx, Bool.toNat_false]
        omega
      · have h3 : (u x).toNat + (v x).toNat + (bx u v x).toNat ≤ 2 := sum_3_xor_le_2 (u x) (v x)
        simp only [↓reduceIte, List.length_cons]
        omega
  exact aux wires

private theorem bw_seven_sum_le {A : Wire → Bool} {u v w : Bits}
    (hu : BitsInside A u) (hv : BitsInside A v) (hw : BitsInside A w) :
    bw u + bw v + bw w + bw (bx u v) + bw (bx u w) + bw (bx v w) + bw (bx (bx u v) w) ≤
      4 * subsetCard A := by
  unfold bw subsetCard
  have aux : ∀ l : List Wire,
      over l (fun i => (u i).toNat) + over l (fun i => (v i).toNat) +
        over l (fun i => (w i).toNat) + over l (fun i => (bx u v i).toNat) +
        over l (fun i => (bx u w i).toNat) + over l (fun i => (bx v w i).toNat) +
        over l (fun i => (bx (bx u v) w i).toNat) ≤ 4 * (l.filter A).length := by
    intro l
    induction l with
    | nil => simp [over]
    | cons x l ih =>
      simp only [over_cons, List.filter_cons]
      cases hA : A x
      · have hux := hu x hA
        have hvx := hv x hA
        have hwx := hw x hA
        have h1 : bx u v x = false := by simp [bx, hux, hvx]
        have h2 : bx u w x = false := by simp [bx, hux, hwx]
        have h3 : bx v w x = false := by simp [bx, hvx, hwx]
        have h4 : bx (bx u v) w x = false := by simp [bx, hux, hvx, hwx]
        simp only [Bool.false_eq_true, ↓reduceIte, hux, hvx, hwx, h1, h2, h3, h4, Bool.toNat_false]
        omega
      · have h7 : (u x).toNat + (v x).toNat + (w x).toNat +
            (bx u v x).toNat + (bx u w x).toNat + (bx v w x).toNat +
            (bx (bx u v) w x).toNat ≤ 4 := sum_7_xor_le_4 (u x) (v x) (w x)
        simp only [↓reduceIte, List.length_cons]
        omega
  exact aux wires

/-- For `|A| ≤ 10`, `C[A]` has at most one nonzero word (`dim C[A] ≤ 1`). -/
theorem uniq_nonzero_C_of_card_le_10 {A : Wire → Bool} {u v : Bits}
    (hcard : subsetCard A ≤ 10)
    (hu : BitsInside A u) (hv : BitsInside A v)
    (hCu : Orth u) (hCv : Orth v)
    (hnu : u ≠ emptyW) (hnv : v ≠ emptyW) : u = v := by
  apply Classical.byContradiction
  intro hne
  have hnuv : bx u v ≠ emptyW := fun h => hne ((bx_eq_empty_iff u v).mp h)
  have wu : 7 ≤ bw u := (minimal_word u _ (orth_constant hCu)).resolve_left hnu
  have wv : 7 ≤ bw v := (minimal_word v _ (orth_constant hCv)).resolve_left hnv
  have wuv : 7 ≤ bw (bx u v) :=
    (minimal_word (bx u v) _ (orth_constant (orth_bx hCu hCv))).resolve_left hnuv
  have hsum := bw_triple_sum_le hu hv
  omega

/-- For `|A| ≤ 11`, `S[A]` has at most one nonzero word (`dim S[A] ≤ 1`). -/
theorem uniq_nonzero_S_of_card_le_11 {A : Wire → Bool} {u v : Bits}
    (hcard : subsetCard A ≤ 11)
    (hu : BitsInside A u) (hv : BitsInside A v)
    (hSu : dual u) (hSv : dual v)
    (hnu : u ≠ emptyW) (hnv : v ≠ emptyW) : u = v := by
  apply Classical.byContradiction
  intro hne
  have hnuv : bx u v ≠ emptyW := fun h => hne ((bx_eq_empty_iff u v).mp h)
  have wu : 8 ≤ bw u := (minimal_zero u hSu).resolve_left hnu
  have wv : 8 ≤ bw v := (minimal_zero v hSv).resolve_left hnv
  have wuv : 8 ≤ bw (bx u v) := (minimal_zero (bx u v) (dual_bx hSu hSv)).resolve_left hnuv
  have hsum := bw_triple_sum_le hu hv
  omega

/-- For `|A| ≤ 11`, any three words in `C[A]` are linearly dependent (`dim C[A] ≤ 2`). -/
theorem dep_three_C_of_card_le_11 {A : Wire → Bool} {u v w : Bits}
    (hcard : subsetCard A ≤ 11)
    (hu : BitsInside A u) (hv : BitsInside A v) (hw : BitsInside A w)
    (hCu : Orth u) (hCv : Orth v) (hCw : Orth w) :
    u = emptyW ∨ v = emptyW ∨ w = emptyW ∨
      u = v ∨ u = w ∨ v = w ∨ bx u v = w := by
  apply Classical.byContradiction
  intro h
  have h1 : u ≠ emptyW := fun e => h (Or.inl e)
  have h2 : v ≠ emptyW := fun e => h (Or.inr (Or.inl e))
  have h3 : w ≠ emptyW := fun e => h (Or.inr (Or.inr (Or.inl e)))
  have h4 : bx u v ≠ emptyW := fun e => h (Or.inr (Or.inr (Or.inr (Or.inl ((bx_eq_empty_iff u v).mp e)))))
  have h5 : bx u w ≠ emptyW := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((bx_eq_empty_iff u w).mp e))))))
  have h6 : bx v w ≠ emptyW := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((bx_eq_empty_iff v w).mp e)))))))
  have h7 : bx (bx u v) w ≠ emptyW := fun e =>
    h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((bx_eq_empty_iff (bx u v) w).mp e)))))))
  have w1 : 7 ≤ bw u := (minimal_word u _ (orth_constant hCu)).resolve_left h1
  have w2 : 7 ≤ bw v := (minimal_word v _ (orth_constant hCv)).resolve_left h2
  have w3 : 7 ≤ bw w := (minimal_word w _ (orth_constant hCw)).resolve_left h3
  have w4 : 7 ≤ bw (bx u v) := (minimal_word _ _ (orth_constant (orth_bx hCu hCv))).resolve_left h4
  have w5 : 7 ≤ bw (bx u w) := (minimal_word _ _ (orth_constant (orth_bx hCu hCw))).resolve_left h5
  have w6 : 7 ≤ bw (bx v w) := (minimal_word _ _ (orth_constant (orth_bx hCv hCw))).resolve_left h6
  have w7 : 7 ≤ bw (bx (bx u v) w) :=
    (minimal_word _ _ (orth_constant (orth_bx (orth_bx hCu hCv) hCw))).resolve_left h7
  have hsum := bw_seven_sum_le hu hv hw
  omega

private theorem nodup_len_le_two {α : Type} {z : α} {P : α → Prop}
    (huniq : ∀ a b, P a → P b → a ≠ z → b ≠ z → a = b)
    {L : List α} (hnd : L.Nodup) (hP : ∀ x ∈ L, P x) : L.length ≤ 2 := by
  match L with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | a :: b :: c :: _ =>
    exfalso
    have hab : a ≠ b := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
    have hac : a ≠ c := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
    have hnd1 := (List.nodup_cons.mp hnd).2
    have hbc : b ≠ c := fun e => (List.nodup_cons.mp hnd1).1 (by simp [e])
    have haP := hP a (by simp)
    have hbP := hP b (by simp)
    have hcP := hP c (by simp)
    by_cases haz : a = z
    · exact hbc (huniq b c hbP hcP (fun h => hab (haz.trans h.symm)) (fun h => hac (haz.trans h.symm)))
    · by_cases hbz : b = z
      · exact hac (huniq a c haP hcP haz (fun h => hbc (hbz.trans h.symm)))
      · exact hab (huniq a b haP hbP haz hbz)

private theorem nodup_len_le_one {α : Type} {z : α} {P : α → Prop}
    (huniq : ∀ a, P a → a = z)
    {L : List α} (hnd : L.Nodup) (hP : ∀ x ∈ L, P x) : L.length ≤ 1 := by
  match L with
  | [] => simp
  | [_] => simp
  | a :: b :: _ =>
    exfalso
    have hab : a ≠ b := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
    exact hab ((huniq a (hP a (by simp))).trans (huniq b (hP b (by simp))).symm)

private theorem nodup_len_le_four_C {A : Wire → Bool} (hcard : subsetCard A ≤ 11)
    {L : List Bits} (hnd : L.Nodup)
    (hP : ∀ w ∈ L, BitsInside A w ∧ Orth w) : L.length ≤ 4 := by
  let Lnz := L.filter (fun w => decide (w ≠ emptyW))
  have hnd_nz : Lnz.Nodup := hnd.filter _
  have hL_le : L.length ≤ Lnz.length + 1 := by
    have aux : ∀ M : List Bits, M.Nodup →
        M.length ≤ (M.filter (fun w => decide (w ≠ emptyW))).length + 1 := by
      intro M hM
      induction M with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hM
        rw [List.filter_cons]
        by_cases hxe : x = emptyW
        · subst hxe
          have hdec : decide (emptyW ≠ emptyW) = false := by simp
          rw [hdec]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hfil : xs.filter (fun w => decide (w ≠ emptyW)) = xs := by
            apply List.filter_eq_self.mpr
            intro y hy
            simp only [decide_eq_true_eq]
            intro heq
            exact hx (heq ▸ hy)
          rw [hfil]
          omega
        · have hdec : decide (x ≠ emptyW) = true := decide_eq_true hxe
          rw [hdec]
          simp only [↓reduceIte, List.length_cons]
          have := ih hxs
          omega
    exact aux L hnd
  have hnz_le : Lnz.length ≤ 3 := by
    match hM : Lnz with
    | [] => simp
    | [_] => simp
    | [_, _] => simp
    | [_, _, _] => simp
    | u :: v :: w :: t :: rest =>
      exfalso
      have hnd_m : (u :: v :: w :: t :: rest).Nodup := hM ▸ hnd_nz
      have hmem : ∀ x ∈ (u :: v :: w :: t :: rest), x ∈ L ∧ x ≠ emptyW := by
        intro x hx
        have hmf := List.mem_filter.mp (hM ▸ hx)
        exact ⟨hmf.1, of_decide_eq_true hmf.2⟩
      have hu := hmem u (by simp)
      have hv := hmem v (by simp)
      have hw := hmem w (by simp)
      have ht := hmem t (by simp)
      have hPu := hP u hu.1
      have hPv := hP v hv.1
      have hPw := hP w hw.1
      have hPt := hP t ht.1
      have huv : u ≠ v := fun e => (List.nodup_cons.mp hnd_m).1 (by simp [e])
      have huw : u ≠ w := fun e => (List.nodup_cons.mp hnd_m).1 (by simp [e])
      have hut : u ≠ t := fun e => (List.nodup_cons.mp hnd_m).1 (by simp [e])
      have hnd1 := (List.nodup_cons.mp hnd_m).2
      have hvw : v ≠ w := fun e => (List.nodup_cons.mp hnd1).1 (by simp [e])
      have hvt : v ≠ t := fun e => (List.nodup_cons.mp hnd1).1 (by simp [e])
      have hnd2 := (List.nodup_cons.mp hnd1).2
      have hwt : w ≠ t := fun e => (List.nodup_cons.mp hnd2).1 (by simp [e])
      have hw_eq : bx u v = w := by
        rcases dep_three_C_of_card_le_11 hcard hPu.1 hPv.1 hPw.1 hPu.2 hPv.2 hPw.2 with
          h | h | h | h | h | h | h
        · exact False.elim (hu.2 h)
        · exact False.elim (hv.2 h)
        · exact False.elim (hw.2 h)
        · exact False.elim (huv h)
        · exact False.elim (huw h)
        · exact False.elim (hvw h)
        · exact h
      have ht_eq : bx u v = t := by
        rcases dep_three_C_of_card_le_11 hcard hPu.1 hPv.1 hPt.1 hPu.2 hPv.2 hPt.2 with
          h | h | h | h | h | h | h
        · exact False.elim (hu.2 h)
        · exact False.elim (hv.2 h)
        · exact False.elim (ht.2 h)
        · exact False.elim (huv h)
        · exact False.elim (hut h)
        · exact False.elim (hvt h)
        · exact h
      exact hwt (hw_eq.symm.trans ht_eq)
  omega

private theorem nodup_prod_len_le {α β : Type} [DecidableEq α] [DecidableEq β]
    {L : List (α × β)} (hnd : L.Nodup) {nx nz : Nat}
    (hx : (dedupList (L.map Prod.fst)).length ≤ nx)
    (hz : (dedupList (L.map Prod.snd)).length ≤ nz) :
    L.length ≤ nx * nz := by
  let Xs := dedupList (L.map Prod.fst)
  let Zs := dedupList (L.map Prod.snd)
  have hsub : ∀ p ∈ L, p ∈ Xs.flatMap (fun x => Zs.map (fun z => (x, z))) := by
    intro p hp
    rw [List.mem_flatMap]
    refine ⟨p.1, (mem_dedupList _ _).mpr (List.mem_map_of_mem hp), ?_⟩
    rw [List.mem_map]
    exact ⟨p.2, (mem_dedupList _ _).mpr (List.mem_map_of_mem hp), rfl⟩
  have hle_prod := nodup_subset_len_le hnd hsub
  have hflat_len : (Xs.flatMap (fun x => Zs.map (fun z => (x, z)))).length = Xs.length * Zs.length := by
    induction Xs with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
  rw [hflat_len] at hle_prod
  exact Nat.le_trans hle_prod (Nat.mul_le_mul hx hz)

private theorem pa_inj_xz {p q : Pa} (hx : Xs p = Xs q) (hz : Zs p = Zs q) : p = q := by
  funext i
  exact Prod.ext (congrFun hx i) (congrFun hz i)

/-- **Theorem 1 (`EXP-065` Algebraic Golay Entropy Floor)**:
    For ANY subset `A : Wire → Bool` with `|A| ≤ 11`, every `Nodup` list `L` of Golay target
    stabilizers (`TargetPa`) supported strictly inside `A` has cardinality at most
    `2 ^ (subsetCard A - exactSizeFloor (subsetCard A))` (dominating `entropyFloor`). -/
theorem golay_target_shortened_card_le {A : Wire → Bool} (hcard : subsetCard A ≤ 11)
    {L : List Pa} (hnd : L.Nodup)
    (hT : ∀ p ∈ L, TargetPa p ∧ Inside (fun i => A i = true) p) :
    L.length ≤ 2 ^ (subsetCard A - exactSizeFloor (subsetCard A)) := by
  let pairs := L.map (fun p => (Xs p, Zs p))
  have hnd_p : pairs.Nodup :=
    nodup_map_inj (fun _ _ heq => pa_inj_xz (congrArg Prod.fst heq) (congrArg Prod.snd heq)) hnd
  have hX_prop : ∀ x ∈ dedupList (pairs.map Prod.fst), BitsInside A x ∧ dual x := by
    intro x hx
    have hx' := (mem_dedupList _ _).mp hx
    rw [List.mem_map] at hx'
    obtain ⟨ab, hab, rfl⟩ := hx'
    rw [List.mem_map] at hab
    obtain ⟨p, hp, rfl⟩ := hab
    obtain ⟨hpT, hpIn⟩ := hT p hp
    refine ⟨fun i hi => ?_, hpT.1⟩
    have h0 : p i = off := hpIn i (by simp [hi])
    simp [Xs, h0, off]
  have hZ_prop : ∀ z ∈ dedupList (pairs.map Prod.snd), BitsInside A z ∧ Orth z := by
    intro z hz
    have hz' := (mem_dedupList _ _).mp hz
    rw [List.mem_map] at hz'
    obtain ⟨ab, hab, rfl⟩ := hz'
    rw [List.mem_map] at hab
    obtain ⟨p, hp, rfl⟩ := hab
    obtain ⟨hpT, hpIn⟩ := hT p hp
    refine ⟨fun i hi => ?_, hpT.2⟩
    have h0 : p i = off := hpIn i (by simp [hi])
    simp [Zs, h0, off]
  have hndX : (dedupList (pairs.map Prod.fst)).Nodup := nodup_dedupList _
  have hndZ : (dedupList (pairs.map Prod.snd)).Nodup := nodup_dedupList _
  have hLlen : L.length = pairs.length := (List.length_map _).symm
  rw [hLlen]
  by_cases h6 : subsetCard A ≤ 6
  · have hx1 : (dedupList (pairs.map Prod.fst)).length ≤ 1 :=
      nodup_len_le_one (fun w hw => no_nonzero_S_of_card_le_7 (by omega) hw.1 hw.2) hndX hX_prop
    have hz1 : (dedupList (pairs.map Prod.snd)).length ≤ 1 :=
      nodup_len_le_one (fun w hw => no_nonzero_C_of_card_le_6 h6 hw.1 hw.2) hndZ hZ_prop
    have h1 := nodup_prod_len_le hnd_p hx1 hz1
    have hf : exactSizeFloor (subsetCard A) = subsetCard A := by
      unfold exactSizeFloor; dsimp only; split <;> omega
    rw [hf, Nat.sub_self]
    simpa using h1
  · by_cases h7 : subsetCard A = 7
    · have hx1 : (dedupList (pairs.map Prod.fst)).length ≤ 1 :=
        nodup_len_le_one (fun w hw => no_nonzero_S_of_card_le_7 (by omega) hw.1 hw.2) hndX hX_prop
      have hz2 : (dedupList (pairs.map Prod.snd)).length ≤ 2 :=
        nodup_len_le_two (fun a b ha hb hna hnb =>
          uniq_nonzero_C_of_card_le_10 (by omega) ha.1 hb.1 ha.2 hb.2 hna hnb) hndZ hZ_prop
      have h2 := nodup_prod_len_le hnd_p hx1 hz2
      have hf : exactSizeFloor (subsetCard A) = 6 := by
        rw [h7]; rfl
      rw [hf, h7]
      simpa using h2
    · by_cases h10 : subsetCard A ≤ 10
      · have hx2 : (dedupList (pairs.map Prod.fst)).length ≤ 2 :=
          nodup_len_le_two (fun a b ha hb hna hnb =>
            uniq_nonzero_S_of_card_le_11 (by omega) ha.1 hb.1 ha.2 hb.2 hna hnb) hndX hX_prop
        have hz2 : (dedupList (pairs.map Prod.snd)).length ≤ 2 :=
          nodup_len_le_two (fun a b ha hb hna hnb =>
            uniq_nonzero_C_of_card_le_10 h10 ha.1 hb.1 ha.2 hb.2 hna hnb) hndZ hZ_prop
        have h4 := nodup_prod_len_le hnd_p hx2 hz2
        have hpow : 4 ≤ 2 ^ (subsetCard A - exactSizeFloor (subsetCard A)) := by
          have heq : subsetCard A = 8 ∨ subsetCard A = 9 ∨ subsetCard A = 10 := by omega
          rcases heq with h | h | h <;> rw [h] <;> decide
        omega
      · have h11 : subsetCard A = 11 := by omega
        have hx2 : (dedupList (pairs.map Prod.fst)).length ≤ 2 :=
          nodup_len_le_two (fun a b ha hb hna hnb =>
            uniq_nonzero_S_of_card_le_11 hcard ha.1 hb.1 ha.2 hb.2 hna hnb) hndX hX_prop
        have hz4 : (dedupList (pairs.map Prod.snd)).length ≤ 4 :=
          nodup_len_le_four_C hcard hndZ hZ_prop
        have h8 := nodup_prod_len_le hnd_p hx2 hz4
        have hf : exactSizeFloor (subsetCard A) = 8 := by
          rw [h11]; rfl
        rw [hf, h11]
        simpa using h8

/-! ## Section 2: Terminal-Marked Cubic Multigraphs (Loops & Parallel Edges Preserved)
    and Exact Local Cluster Cut Inequalities -/

/-- A terminal-marked cubic multigraph on `B` core vertices, represented canonically via `3 * B`
    half-edges (`h.val / 3` = incident core vertex, `h.val % 3` = slot `0, 1, 2`) and a
    fixed-point-free involution `mate`. Preserves arbitrary self-loops and parallel edges. -/
structure TerminalCore (B : Nat) where
  mate : Fin (3 * B) → Fin (3 * B)
  mate_inv : ∀ h, mate (mate h) = h
  mate_ne : ∀ h, mate h ≠ h
  marks : Fin (3 * B) → Nat
  marks_symm : ∀ h, marks (mate h) = marks h
  marks_le_two : ∀ h, marks h ≤ 2
  sum_marks : ((List.finRange (3 * B)).map marks).sum = 46

namespace TerminalCore

def vOf {B : Nat} (h : Fin (3 * B)) : Fin B :=
  ⟨h.val / 3, by omega⟩

def heOf {B : Nat} (v : Fin B) (i : Fin 3) : Fin (3 * B) :=
  ⟨3 * v.val + i.val, by omega⟩

theorem vOf_heOf {B : Nat} (v : Fin B) (i : Fin 3) : vOf (heOf v i) = v := by
  apply Fin.ext
  change (3 * v.val + i.val) / 3 = v.val
  omega

/-- Vertex load `s_v` = sum of edge mark counts on the 3 half-edges at `v` (counting a loop twice). -/
def load {B : Nat} (H : TerminalCore B) (v : Fin B) : Nat :=
  H.marks (heOf v ⟨0, by decide⟩) +
  H.marks (heOf v ⟨1, by decide⟩) +
  H.marks (heOf v ⟨2, by decide⟩)

/-- Opposite vertex of half-edge `h`. -/
def oppV {B : Nat} (H : TerminalCore B) (h : Fin (3 * B)) : Fin B :=
  vOf (H.mate h)

def isInternalHalf {B : Nat} (H : TerminalCore B) (U : Fin B → Bool) (h : Fin (3 * B)) : Bool :=
  U (vOf h) && U (H.oppV h)

def isBoundaryHalf {B : Nat} (H : TerminalCore B) (U : Fin B → Bool) (h : Fin (3 * B)) : Bool :=
  U (vOf h) && !(U (H.oppV h))

def sumLoadU {B : Nat} (H : TerminalCore B) (U : Fin B → Bool) : Nat :=
  (((List.finRange B).filter U).map H.load).sum

def twiceInternalEdges {B : Nat} (H : TerminalCore B) (U : Fin B → Bool) : Nat :=
  ((List.finRange (3 * B)).filter (H.isInternalHalf U)).length

def twiceInternalMarks {B : Nat} (H : TerminalCore B) (U : Fin B → Bool) : Nat :=
  (((List.finRange (3 * B)).filter (H.isInternalHalf U)).map H.marks).sum

def boundaryMarks {B : Nat} (H : TerminalCore B) (U : Fin B → Bool) : Nat :=
  (((List.finRange (3 * B)).filter (H.isBoundaryHalf U)).map H.marks).sum

def boundaryCap {B : Nat} (H : TerminalCore B) (U : Fin B → Bool) : Nat :=
  ((List.finRange (3 * B)).filter (H.isBoundaryHalf U)).length

/-- Exact grouping of `List.finRange (3 * n)` into triples `(3*k, 3*k+1, 3*k+2)`. -/
private theorem finRange_triple_step {B : Nat} (k : Nat) (hk : k + 1 ≤ B) :
    (List.finRange (3 * (k + 1))).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B))) =
    (List.finRange (3 * k)).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B))) ++
      [heOf ⟨k, by omega⟩ ⟨0, by decide⟩,
       heOf ⟨k, by omega⟩ ⟨1, by decide⟩,
       heOf ⟨k, by omega⟩ ⟨2, by decide⟩] := by
  have hcast : ∀ a b : Nat, (hab : a = b) → (ha : a ≤ 3 * B) → (hb : b ≤ 3 * B) →
      (List.finRange a).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B))) =
      (List.finRange b).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B))) := by
    intro a b hab _ _; subst hab; rfl
  rw [hcast (3 * (k + 1)) (3 * k + 3) (by omega) (by omega) (by omega)]
  rw [List.finRange_succ_last, List.finRange_succ_last, List.finRange_succ_last]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.map_map, Function.comp_def, List.cons_append, List.nil_append, heOf]
  rfl

theorem twice_load_eq_internal_plus_boundary {B : Nat} (H : TerminalCore B) (U : Fin B → Bool) :
    H.sumLoadU U = H.twiceInternalMarks U + H.boundaryMarks U := by
  have hsplit : ∀ l : List (Fin (3 * B)),
      ((l.filter (fun h => U (vOf h))).map H.marks).sum =
      ((l.filter (H.isInternalHalf U)).map H.marks).sum +
      ((l.filter (H.isBoundaryHalf U)).map H.marks).sum := by
    intro l
    induction l with
    | nil => simp
    | cons h tl ih =>
      simp only [List.filter_cons, isInternalHalf, isBoundaryHalf]
      by_cases h1 : U (vOf h) = true <;> by_cases h2 : U (H.oppV h) = true <;>
        simp [h1, h2] <;> omega
  have hsum_v : H.sumLoadU U = (((List.finRange (3 * B)).filter (fun h => U (vOf h))).map H.marks).sum := by
    unfold sumLoadU load
    have htriple : ∀ n : Nat, (hn : n ≤ B) →
        ((((List.finRange n).map (fun x => (⟨x.val, by omega⟩ : Fin B))).filter U).map
          (fun v => H.marks (heOf v ⟨0, by decide⟩) + H.marks (heOf v ⟨1, by decide⟩) + H.marks (heOf v ⟨2, by decide⟩))).sum =
        ((((List.finRange (3 * n)).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B)))).filter
          (fun h => U (vOf h))).map H.marks).sum := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        have ihk := ih (by omega)
        rw [List.finRange_succ_last, List.map_append, List.filter_append, List.map_append, List.sum_append]
        rw [finRange_triple_step k hn, List.filter_append, List.map_append, List.sum_append]
        have hih_eq : (List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin B)) =
            ((List.finRange k).map Fin.castSucc).map (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin B)) := by
          rw [List.map_map]; rfl
        rw [← hih_eq, ihk]
        congr 1
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, vOf_heOf]
        cases hUk : U ⟨k, by omega⟩ <;> simp [hUk, Nat.add_assoc]
    have hfull := htriple B (Nat.le_refl B)
    have hmap_idB : (List.finRange B).map (fun x : Fin B => (⟨x.val, x.isLt⟩ : Fin B)) = List.finRange B := by simp
    have hmap_id3B : (List.finRange (3 * B)).map (fun h : Fin (3 * B) => (⟨h.val, h.isLt⟩ : Fin (3 * B))) = List.finRange (3 * B) := by simp
    rw [hmap_idB, hmap_id3B] at hfull
    exact hfull
  rw [hsum_v]
  exact hsplit (List.finRange (3 * B))

theorem sum_all_loads_eq_46 {B : Nat} (H : TerminalCore B) :
    ((List.finRange B).map H.load).sum = 46 := by
  have h1 := H.twice_load_eq_internal_plus_boundary (fun _ => true)
  unfold sumLoadU twiceInternalMarks boundaryMarks isInternalHalf isBoundaryHalf at h1
  simp only [Bool.and_self, Bool.not_true, Bool.and_false] at h1
  have hfT : (List.finRange B).filter (fun _ => true) = List.finRange B := List.filter_eq_self.mpr (fun _ _ => rfl)
  have hfT3 : (List.finRange (3 * B)).filter (fun _ => true) = List.finRange (3 * B) := List.filter_eq_self.mpr (fun _ _ => rfl)
  have hfF3 : (List.finRange (3 * B)).filter (fun _ => false) = [] := by
    induction (List.finRange (3 * B)) with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hfT, hfT3, hfF3] at h1
  simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h1
  rw [h1, H.sum_marks]

/-- Exact local cluster cut condition for connected subsets `U` of size `1 ≤ |U| ≤ 3`:
    `2 * L(U) ≤ 2 * b(U)`, i.e. `2 * sumLoadU U ≤ 2 * boundaryCap U + twiceInternalMarks U`. -/
def SatisfiesSmallClusterCuts {B : Nat} (H : TerminalCore B) : Prop :=
  ∀ U : Fin B → Bool,
    let sz := ((List.finRange B).filter U).length
    1 ≤ sz → sz ≤ 3 →
    (sz = 2 → 2 ≤ H.twiceInternalEdges U) →
    (sz = 3 → 4 ≤ H.twiceInternalEdges U) →
    2 * H.sumLoadU U ≤ 2 * H.boundaryCap U + H.twiceInternalMarks U

theorem three_sz_eq_internal_plus_boundary {B : Nat} (H : TerminalCore B) (U : Fin B → Bool) :
    3 * ((List.finRange B).filter U).length = H.twiceInternalEdges U + H.boundaryCap U := by
  have hsplit : ∀ l : List (Fin (3 * B)),
      (l.filter (fun h => U (vOf h))).length =
      (l.filter (H.isInternalHalf U)).length + (l.filter (H.isBoundaryHalf U)).length := by
    intro l
    induction l with
    | nil => simp
    | cons h tl ih =>
      simp only [List.filter_cons, isInternalHalf, isBoundaryHalf]
      by_cases h1 : U (vOf h) = true <;> by_cases h2 : U (H.oppV h) = true <;>
        simp [h1, h2] <;> omega
  have h3sz : 3 * ((List.finRange B).filter U).length =
      ((List.finRange (3 * B)).filter (fun h => U (vOf h))).length := by
    have htriple : ∀ n : Nat, (hn : n ≤ B) →
        3 * (((List.finRange n).map (fun x => (⟨x.val, by omega⟩ : Fin B))).filter U).length =
        (((List.finRange (3 * n)).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B)))).filter
          (fun h => U (vOf h))).length := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        have ihk := ih (by omega)
        rw [List.finRange_succ_last, List.map_append, List.filter_append, List.length_append]
        rw [finRange_triple_step k hn, List.filter_append, List.length_append]
        have hih_eq : (List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin B)) =
            ((List.finRange k).map Fin.castSucc).map (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin B)) := by
          rw [List.map_map]; rfl
        rw [← hih_eq]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, vOf_heOf]
        cases hUk : U ⟨k, by omega⟩ <;> simp [hUk] <;> omega
    have hfull := htriple B (Nat.le_refl B)
    have hmap_idB : (List.finRange B).map (fun x : Fin B => (⟨x.val, x.isLt⟩ : Fin B)) = List.finRange B := by simp
    have hmap_id3B : (List.finRange (3 * B)).map (fun h : Fin (3 * B) => (⟨h.val, h.isLt⟩ : Fin (3 * B))) = List.finRange (3 * B) := by simp
    rw [hmap_idB, hmap_id3B] at hfull
    exact hfull
  rw [h3sz]
  exact hsplit (List.finRange (3 * B))

theorem twiceInternalMarks_le_twice_edges {B : Nat} (H : TerminalCore B) (U : Fin B → Bool) :
    H.twiceInternalMarks U ≤ 2 * H.twiceInternalEdges U := by
  unfold twiceInternalMarks twiceInternalEdges
  have aux : ∀ l : List (Fin (3 * B)), (l.map H.marks).sum ≤ 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons h tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := H.marks_le_two h; omega
  exact aux _

private theorem sum_marks_sub_subset_le {B : Nat} (H : TerminalCore B)
    {S L : List (Fin (3 * B))} (hSnd : S.Nodup) (hLnd : L.Nodup) (hsub : ∀ x ∈ S, x ∈ L) :
    (L.map H.marks).sum + 2 * S.length ≤ (S.map H.marks).sum + 2 * L.length := by
  induction S generalizing L with
  | nil =>
    simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    have aux : ∀ M : List (Fin (3 * B)), (M.map H.marks).sum ≤ 2 * M.length := by
      intro M; induction M with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := H.marks_le_two x; omega
    exact aux L
  | cons a sa ih =>
    obtain ⟨ha, hsa⟩ := List.nodup_cons.mp hSnd
    have haL : a ∈ L := hsub a (by simp)
    have hL_er_len : (L.erase a).length + 1 = L.length := by
      have := List.length_erase_of_mem haL
      have hpos : 0 < L.length := List.length_pos_of_mem haL
      omega
    have hL_er_sum : ((L.erase a).map H.marks).sum + H.marks a = (L.map H.marks).sum := by
      clear ih hsa hsub hL_er_len
      induction L with
      | nil => cases haL
      | cons x xs ihl =>
        by_cases hxa : x = a
        · subst hxa; simp [List.erase_cons_head, Nat.add_comm]
        · have hxmem : a ∈ xs := by
            rcases List.mem_cons.mp haL with h | h
            · exact False.elim (hxa h.symm)
            · exact h
          have hbeq : (x == a) = false := beq_false_of_ne hxa
          rw [List.erase_cons, hbeq]
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have := ihl (List.nodup_cons.mp hLnd).2 hxmem
          omega
    have hrec := ih hsa (hLnd.erase a) (fun y hy => by
      have hyL : y ∈ L := hsub y (by simp [hy])
      have hya : y ≠ a := fun e => ha (e ▸ hy)
      exact (List.mem_erase_of_ne hya).mpr hyL)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem filter_eq1_len {B : Nat} (u : Fin B) :
    ((List.finRange B).filter (fun x => decide (x = u))).length = 1 := by
  have aux : ∀ l : List (Fin B), l.Nodup → u ∈ l →
      (l.filter (fun x => decide (x = u))).length = 1 := by
    intro l hnd' hmem'
    induction l with
    | nil => cases hmem'
    | cons a tl ih =>
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd'
      rw [List.filter_cons]
      by_cases hau : a = u
      · subst hau
        simp only [decide_true, ↓reduceIte, List.length_cons]
        have hf : tl.filter (fun x => decide (x = a)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy; simp only [decide_eq_true_eq]; intro e; exact ha (e ▸ hy)
        rw [hf]; rfl
      · simp only [decide_eq_false hau, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hmem' with h | h
        · exact False.elim (hau h.symm)
        · exact ih htl h
  exact aux (List.finRange B) (List.nodup_finRange B) (List.mem_finRange u)

private theorem filter_eq1_sum {B : Nat} (u : Fin B) (f : Fin B → Nat) :
    (((List.finRange B).filter (fun x => decide (x = u))).map f).sum = f u := by
  have aux : ∀ l : List (Fin B), l.Nodup → u ∈ l →
      ((l.filter (fun x => decide (x = u))).map f).sum = f u := by
    intro l hnd' hmem'
    induction l with
    | nil => cases hmem'
    | cons a tl ih =>
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd'
      rw [List.filter_cons]
      by_cases hau : a = u
      · subst hau
        simp only [decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
        have hf : tl.filter (fun x => decide (x = a)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy; simp only [decide_eq_true_eq]; intro e; exact ha (e ▸ hy)
        rw [hf]; simp
      · simp only [decide_eq_false hau, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hmem' with h | h
        · exact False.elim (hau h.symm)
        · exact ih htl h
  exact aux (List.finRange B) (List.nodup_finRange B) (List.mem_finRange u)

private theorem filter_eq2_len {B : Nat} {u v : Fin B} (huv : u ≠ v) :
    ((List.finRange B).filter (fun x => decide (x = u) || decide (x = v))).length = 2 := by
  have h1 := filter_eq1_len u
  have h2 := filter_eq1_len v
  have hadd : ∀ l : List (Fin B),
      (l.filter (fun x => decide (x = u) || decide (x = v))).length =
      (l.filter (fun x => decide (x = u))).length + (l.filter (fun x => decide (x = v))).length := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons]
      by_cases hau : a = u
      · subst hau; simp [huv, ih]; omega
      · by_cases hav : a = v
        · subst hav; simp [Ne.symm huv, ih]; omega
        · simp [hau, hav, ih]
  rw [hadd, h1, h2]

private theorem filter_eq2_sum {B : Nat} {u v : Fin B} (huv : u ≠ v) (f : Fin B → Nat) :
    (((List.finRange B).filter (fun x => decide (x = u) || decide (x = v))).map f).sum = f u + f v := by
  have h1 := filter_eq1_sum u f
  have h2 := filter_eq1_sum v f
  have hadd : ∀ l : List (Fin B),
      ((l.filter (fun x => decide (x = u) || decide (x = v))).map f).sum =
      ((l.filter (fun x => decide (x = u))).map f).sum + ((l.filter (fun x => decide (x = v))).map f).sum := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons]
      by_cases hau : a = u
      · subst hau; simp [huv, ih, Nat.add_assoc]
      · by_cases hav : a = v
        · subst hav; simp [Ne.symm huv, ih]; omega
        · simp [hau, hav, ih]
  rw [hadd, h1, h2]

private theorem filter_eq3_len {B : Nat} {u v w : Fin B} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ((List.finRange B).filter (fun x => decide (x = u) || decide (x = v) || decide (x = w))).length = 3 := by
  have h1 := filter_eq1_len u
  have h2 := filter_eq1_len v
  have h3 := filter_eq1_len w
  have hadd : ∀ l : List (Fin B),
      (l.filter (fun x => decide (x = u) || decide (x = v) || decide (x = w))).length =
      (l.filter (fun x => decide (x = u))).length +
      (l.filter (fun x => decide (x = v))).length +
      (l.filter (fun x => decide (x = w))).length := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons]
      by_cases hau : a = u
      · subst hau; simp [huv, huw, ih]; omega
      · by_cases hav : a = v
        · subst hav; simp [Ne.symm huv, hvw, ih]; omega
        · by_cases haw : a = w
          · subst haw; simp [Ne.symm huw, Ne.symm hvw, ih]; omega
          · simp [hau, hav, haw, ih]
  rw [hadd, h1, h2, h3]

private theorem filter_eq3_sum {B : Nat} {u v w : Fin B} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (f : Fin B → Nat) :
    (((List.finRange B).filter (fun x => decide (x = u) || decide (x = v) || decide (x = w))).map f).sum =
      f u + f v + f w := by
  have h1 := filter_eq1_sum u f
  have h2 := filter_eq1_sum v f
  have h3 := filter_eq1_sum w f
  have hadd : ∀ l : List (Fin B),
      ((l.filter (fun x => decide (x = u) || decide (x = v) || decide (x = w))).map f).sum =
      ((l.filter (fun x => decide (x = u))).map f).sum +
      ((l.filter (fun x => decide (x = v))).map f).sum +
      ((l.filter (fun x => decide (x = w))).map f).sum := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons]
      by_cases hau : a = u
      · subst hau; simp [huv, huw, ih]; omega
      · by_cases hav : a = v
        · subst hav; simp [Ne.symm huv, hvw, ih]; omega
        · by_cases haw : a = w
          · subst haw; simp [Ne.symm huw, Ne.symm hvw, ih]; omega
          · simp [hau, hav, haw, ih]
  rw [hadd, h1, h2, h3]

/-- Local Constraint 1: Every core vertex `v` has `load v ≤ 3` (including vertices with a self-loop). -/
theorem load_le_three {B : Nat} (H : TerminalCore B) (hcut : H.SatisfiesSmallClusterCuts)
    (v : Fin B) : H.load v ≤ 3 := by
  let U : Fin B → Bool := fun x => decide (x = v)
  have hsz : ((List.finRange B).filter U).length = 1 := filter_eq1_len v
  have hc := hcut U (by omega) (by omega) (by omega) (by omega)
  have hs : H.sumLoadU U = H.load v := filter_eq1_sum v H.load
  have h3 := H.three_sz_eq_internal_plus_boundary U
  have hm := H.twiceInternalMarks_le_twice_edges U
  rw [hsz] at h3
  rw [hs] at hc
  omega

/-- Local Constraint 1b: `marks h ≤ load (oppV h)`. -/
theorem marks_le_opp_load {B : Nat} (H : TerminalCore B) (h : Fin (3 * B)) :
    H.marks h ≤ H.load (H.oppV h) := by
  have hsym : H.marks h = H.marks (H.mate h) := (H.marks_symm h).symm
  rw [hsym]
  have hlt := (H.mate h).isLt
  have hmod : (H.mate h).val % 3 = 0 ∨ (H.mate h).val % 3 = 1 ∨ (H.mate h).val % 3 = 2 := by omega
  unfold load
  rcases hmod with h0 | h1 | h2
  · have heq : H.mate h = heOf (H.oppV h) ⟨0, by decide⟩ := by
      apply Fin.ext; change (H.mate h).val = 3 * ((H.mate h).val / 3) + 0; omega
    rw [heq]; omega
  · have heq : H.mate h = heOf (H.oppV h) ⟨1, by decide⟩ := by
      apply Fin.ext; change (H.mate h).val = 3 * ((H.mate h).val / 3) + 1; omega
    rw [heq]; omega
  · have heq : H.mate h = heOf (H.oppV h) ⟨2, by decide⟩ := by
      apply Fin.ext; change (H.mate h).val = 3 * ((H.mate h).val / 3) + 2; omega
    rw [heq]; omega

/-- Local Constraint 2: Every half-edge `h` (distinct endpoints with parallel edges OR self-loop)
    satisfies `load (vOf h) + load (oppV h) ≤ marks h + 4`. -/
theorem edge_load_bound {B : Nat} (H : TerminalCore B) (hcut : H.SatisfiesSmallClusterCuts)
    (h : Fin (3 * B)) :
    H.load (vOf h) + H.load (H.oppV h) ≤ H.marks h + 4 := by
  let u := vOf h
  let v := H.oppV h
  change H.load u + H.load v ≤ H.marks h + 4
  have hne_he : h ≠ H.mate h := (H.mate_ne h).symm
  by_cases huv : u = v
  · let U : Fin B → Bool := fun x => decide (x = u)
    have hsz : ((List.finRange B).filter U).length = 1 := filter_eq1_len u
    have hc := hcut U (by omega) (by omega) (by omega) (by omega)
    have hs : H.sumLoadU U = H.load u := filter_eq1_sum u H.load
    have h3 := H.three_sz_eq_internal_plus_boundary U
    rw [hsz] at h3; rw [hs] at hc
    have hh_in : h ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
      rw [List.mem_filter]; exact ⟨List.mem_finRange h, by simp [isInternalHalf, U, u, v, huv]⟩
    have hmh_in : H.mate h ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
      rw [List.mem_filter]; exact ⟨List.mem_finRange _, by simp [isInternalHalf, U, oppV, H.mate_inv, u, v, huv]⟩
    have hSnd : ([h, H.mate h] : List (Fin (3 * B))).Nodup := by simp [hne_he]
    have hsub : ∀ x ∈ ([h, H.mate h] : List (Fin (3 * B))),
        x ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hh_in
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hmh_in
        · cases hx''
    have hbd := sum_marks_sub_subset_le H hSnd ((List.nodup_finRange _).filter _) hsub
    change H.twiceInternalMarks U + 2 * 2 ≤ (H.marks h + H.marks (H.mate h) + 0) + 2 * H.twiceInternalEdges U at hbd
    rw [H.marks_symm h] at hbd
    have h2 : H.load u = H.load v := congrArg H.load huv
    have hml2 := H.marks_le_two h
    omega
  · let U : Fin B → Bool := fun x => decide (x = u) || decide (x = v)
    have hsz : ((List.finRange B).filter U).length = 2 := filter_eq2_len huv
    have hh_in : h ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
      rw [List.mem_filter]; exact ⟨List.mem_finRange h, by simp [isInternalHalf, U, u, v]⟩
    have hmh_in : H.mate h ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
      rw [List.mem_filter]; exact ⟨List.mem_finRange _, by simp [isInternalHalf, U, oppV, H.mate_inv, u, v]⟩
    have hSnd : ([h, H.mate h] : List (Fin (3 * B))).Nodup := by simp [hne_he]
    have hsub : ∀ x ∈ ([h, H.mate h] : List (Fin (3 * B))),
        x ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hh_in
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hmh_in
        · cases hx''
    have hge2 : 2 ≤ H.twiceInternalEdges U := by
      unfold twiceInternalEdges; simpa using nodup_subset_len_le hSnd hsub
    have hc := hcut U (by omega) (by omega) (fun _ => hge2) (by omega)
    have hs : H.sumLoadU U = H.load u + H.load v := filter_eq2_sum huv H.load
    have h3 := H.three_sz_eq_internal_plus_boundary U
    rw [hsz] at h3; rw [hs] at hc
    have hbd := sum_marks_sub_subset_le H hSnd ((List.nodup_finRange _).filter _) hsub
    change H.twiceInternalMarks U + 2 * 2 ≤ (H.marks h + H.marks (H.mate h) + 0) + 2 * H.twiceInternalEdges U at hbd
    rw [H.marks_symm h] at hbd
    omega

/-- Local Constraint 3: For EVERY core vertex `v` and ANY two distinct half-edges `e = heOf v i`,
    `f = heOf v j` (`i ≠ j`), covering ALL multigraph cases (3 distinct vertices, parallel edges,
    loop + edge, and traversing the same loop twice):
      `load v + load (oppV e) + load (oppV f) ≤ marks e + marks f + 5`. -/
theorem walk2_load_bound {B : Nat} (H : TerminalCore B) (hcut : H.SatisfiesSmallClusterCuts)
    (v : Fin B) {i j : Fin 3} (hij : i ≠ j) :
    H.load v + H.load (H.oppV (heOf v i)) + H.load (H.oppV (heOf v j)) ≤
      H.marks (heOf v i) + H.marks (heOf v j) + 5 := by
  let e := heOf v i
  let f := heOf v j
  let u := H.oppV e
  let w := H.oppV f
  change H.load v + H.load u + H.load w ≤ H.marks e + H.marks f + 5
  have hef : e ≠ f := by
    intro h
    have hval := congrArg Fin.val h
    change 3 * v.val + i.val = 3 * v.val + j.val at hval
    exact hij (Fin.ext (by omega))
  have hve : vOf e = v := vOf_heOf v i
  have hvf : vOf f = v := vOf_heOf v j
  have hlv := H.load_le_three hcut v
  have hlu := H.load_le_three hcut u
  have hlw := H.load_le_three hcut w
  by_cases hloop_same : H.mate e = f
  · have hu_eq : u = v := by unfold u oppV; rw [hloop_same, hvf]
    have hw_eq : w = v := by unfold w oppV; rw [← hloop_same, H.mate_inv, hve]
    have hme_eq : H.marks e = H.marks f := by rw [← hloop_same, H.marks_symm]
    let U : Fin B → Bool := fun x => decide (x = v)
    have hsz : ((List.finRange B).filter U).length = 1 := filter_eq1_len v
    have hc := hcut U (by omega) (by omega) (by omega) (by omega)
    have hs : H.sumLoadU U = H.load v := filter_eq1_sum v H.load
    have h3 := H.three_sz_eq_internal_plus_boundary U
    rw [hsz] at h3; rw [hs] at hc
    have he_in : e ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
      rw [List.mem_filter]; exact ⟨List.mem_finRange e, by simp [isInternalHalf, U, hve, u, hu_eq]⟩
    have hf_in : f ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
      rw [List.mem_filter]; exact ⟨List.mem_finRange f, by simp [isInternalHalf, U, hvf, w, hw_eq]⟩
    have hSnd : ([e, f] : List (Fin (3 * B))).Nodup := by simp [hef]
    have hsub : ∀ x ∈ ([e, f] : List (Fin (3 * B))),
        x ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact he_in
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hf_in
        · cases hx''
    have hbd := sum_marks_sub_subset_le H hSnd ((List.nodup_finRange _).filter _) hsub
    change H.twiceInternalMarks U + 4 ≤ (H.marks e + H.marks f + 0) + 2 * H.twiceInternalEdges U at hbd
    have hm_le_lv : H.marks e + H.marks f ≤ H.load v := by
      have hi_lt := i.isLt; have hj_lt := j.isLt
      have hne_v : i.val ≠ j.val := fun h => hij (Fin.ext h)
      unfold load
      have hcases : (i = ⟨0, by decide⟩ ∧ j = ⟨1, by decide⟩) ∨
                    (i = ⟨0, by decide⟩ ∧ j = ⟨2, by decide⟩) ∨
                    (i = ⟨1, by decide⟩ ∧ j = ⟨0, by decide⟩) ∨
                    (i = ⟨1, by decide⟩ ∧ j = ⟨2, by decide⟩) ∨
                    (i = ⟨2, by decide⟩ ∧ j = ⟨0, by decide⟩) ∨
                    (i = ⟨2, by decide⟩ ∧ j = ⟨1, by decide⟩) := by
        have h012 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        have j012 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases h012 with hi | hi | hi <;> rcases j012 with hj | hj | hj
        · exact False.elim (hne_v (by omega))
        · exact Or.inl ⟨Fin.ext hi, Fin.ext hj⟩
        · exact Or.inr (Or.inl ⟨Fin.ext hi, Fin.ext hj⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext hi, Fin.ext hj⟩))
        · exact False.elim (hne_v (by omega))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext hi, Fin.ext hj⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext hi, Fin.ext hj⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext hi, Fin.ext hj⟩))))
        · exact False.elim (hne_v (by omega))
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp only [e, f]; omega)
    rw [hu_eq, hw_eq]
    omega
  · have h4nd : ([e, H.mate e, f, H.mate f] : List (Fin (3 * B))).Nodup := by
      have h1 : e ≠ H.mate e := (H.mate_ne e).symm
      have h2 : e ≠ H.mate f := fun h => hloop_same (by rw [h, H.mate_inv])
      have h3 : H.mate e ≠ f := hloop_same
      have h4 : H.mate e ≠ H.mate f := fun h => hef (by rw [← H.mate_inv e, h, H.mate_inv])
      have h5 : f ≠ H.mate f := (H.mate_ne f).symm
      simp [h1, hef, h2, h3, h4, h5]
    have hnot_both_v : ¬(u = v ∧ w = v) := by
      rintro ⟨huv, hwv⟩
      have hslot : ∀ h : Fin (3 * B), vOf h = v →
          h.val = 3 * v.val ∨ h.val = 3 * v.val + 1 ∨ h.val = 3 * v.val + 2 := by
        intro h hv; unfold vOf at hv; have := congrArg Fin.val hv; dsimp at this; omega
      have s1 := hslot e hve
      have s2 := hslot (H.mate e) huv
      have s3 := hslot f hvf
      have s4 := hslot (H.mate f) hwv
      have h1 : e.val ≠ (H.mate e).val := fun h => (H.mate_ne e).symm (Fin.ext h)
      have h2 : e.val ≠ f.val := fun h => hef (Fin.ext h)
      have h3 : e.val ≠ (H.mate f).val := fun h => hloop_same (by rw [show e = H.mate f from Fin.ext h, H.mate_inv])
      have h4 : (H.mate e).val ≠ f.val := fun h => hloop_same (Fin.ext h)
      have h5 : (H.mate e).val ≠ (H.mate f).val := fun h => hef (by rw [← H.mate_inv e, show H.mate e = H.mate f from Fin.ext h, H.mate_inv])
      have h6 : f.val ≠ (H.mate f).val := fun h => (H.mate_ne f).symm (Fin.ext h)
      omega
    by_cases huv : u = v
    · have hwv : w ≠ v := fun h => hnot_both_v ⟨huv, h⟩
      let U : Fin B → Bool := fun x => decide (x = v) || decide (x = w)
      have hsz : ((List.finRange B).filter U).length = 2 := filter_eq2_len (Ne.symm hwv)
      have hsub : ∀ x ∈ ([e, H.mate e, f, H.mate f] : List (Fin (3 * B))),
          x ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
        intro x hx
        rw [List.mem_filter]; refine ⟨List.mem_finRange x, ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [isInternalHalf, U, hve, u, huv]
        · rcases List.mem_cons.mp hx with rfl | hx
          · have hme : vOf (H.mate e) = v := huv
            simp [isInternalHalf, U, oppV, H.mate_inv, hve, hme]
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp [isInternalHalf, U, hvf, w]
            · rcases List.mem_cons.mp hx with rfl | hx
              · have hmf : vOf (H.mate f) = w := rfl
                simp [isInternalHalf, U, oppV, H.mate_inv, hvf, hmf]
              · cases hx
      have hge4 : 4 ≤ H.twiceInternalEdges U := by
        unfold twiceInternalEdges; simpa using nodup_subset_len_le h4nd hsub
      have hc := hcut U (by omega) (by omega) (fun _ => by omega) (by omega)
      have hs : H.sumLoadU U = H.load v + H.load w := filter_eq2_sum (Ne.symm hwv) H.load
      have h3 := H.three_sz_eq_internal_plus_boundary U
      rw [hsz] at h3; rw [hs] at hc
      have hbd := sum_marks_sub_subset_le H h4nd ((List.nodup_finRange _).filter _) hsub
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hbd
      change H.twiceInternalMarks U + 2 * 4 ≤
        (H.marks e + (H.marks (H.mate e) + (H.marks f + (H.marks (H.mate f) + 0)))) + 2 * H.twiceInternalEdges U at hbd
      rw [H.marks_symm e, H.marks_symm f] at hbd
      rw [huv]; omega
    · by_cases hwv : w = v
      · let U : Fin B → Bool := fun x => decide (x = v) || decide (x = u)
        have hsz : ((List.finRange B).filter U).length = 2 := filter_eq2_len (Ne.symm huv)
        have hsub : ∀ x ∈ ([e, H.mate e, f, H.mate f] : List (Fin (3 * B))),
            x ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
          intro x hx
          rw [List.mem_filter]; refine ⟨List.mem_finRange x, ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · simp [isInternalHalf, U, hve, u]
          · rcases List.mem_cons.mp hx with rfl | hx
            · have hme : vOf (H.mate e) = u := rfl
              simp [isInternalHalf, U, oppV, H.mate_inv, hve, hme]
            · rcases List.mem_cons.mp hx with rfl | hx
              · simp [isInternalHalf, U, hvf, w, hwv]
              · rcases List.mem_cons.mp hx with rfl | hx
                · have hmf : vOf (H.mate f) = v := hwv
                  simp [isInternalHalf, U, oppV, H.mate_inv, hvf, hmf]
                · cases hx
        have hge4 : 4 ≤ H.twiceInternalEdges U := by
          unfold twiceInternalEdges; simpa using nodup_subset_len_le h4nd hsub
        have hc := hcut U (by omega) (by omega) (fun _ => by omega) (by omega)
        have hs : H.sumLoadU U = H.load v + H.load u := filter_eq2_sum (Ne.symm huv) H.load
        have h3 := H.three_sz_eq_internal_plus_boundary U
        rw [hsz] at h3; rw [hs] at hc
        have hbd := sum_marks_sub_subset_le H h4nd ((List.nodup_finRange _).filter _) hsub
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hbd
        change H.twiceInternalMarks U + 2 * 4 ≤
          (H.marks e + (H.marks (H.mate e) + (H.marks f + (H.marks (H.mate f) + 0)))) + 2 * H.twiceInternalEdges U at hbd
        rw [H.marks_symm e, H.marks_symm f] at hbd
        rw [hwv]; omega
      · by_cases huw : u = w
        · let U : Fin B → Bool := fun x => decide (x = v) || decide (x = u)
          have hsz : ((List.finRange B).filter U).length = 2 := filter_eq2_len (Ne.symm huv)
          have hsub : ∀ x ∈ ([e, H.mate e, f, H.mate f] : List (Fin (3 * B))),
              x ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
            intro x hx
            rw [List.mem_filter]; refine ⟨List.mem_finRange x, ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · simp [isInternalHalf, U, hve, u]
            · rcases List.mem_cons.mp hx with rfl | hx
              · have hme : vOf (H.mate e) = u := rfl
                simp [isInternalHalf, U, oppV, H.mate_inv, hve, hme]
              · rcases List.mem_cons.mp hx with rfl | hx
                · simp [isInternalHalf, U, hvf, w, ← huw]
                · rcases List.mem_cons.mp hx with rfl | hx
                  · have hmf : vOf (H.mate f) = u := huw.symm
                    simp [isInternalHalf, U, oppV, H.mate_inv, hvf, hmf]
                  · cases hx
          have hge4 : 4 ≤ H.twiceInternalEdges U := by
            unfold twiceInternalEdges; simpa using nodup_subset_len_le h4nd hsub
          have hc := hcut U (by omega) (by omega) (fun _ => by omega) (by omega)
          have hs : H.sumLoadU U = H.load v + H.load u := filter_eq2_sum (Ne.symm huv) H.load
          have h3 := H.three_sz_eq_internal_plus_boundary U
          rw [hsz] at h3; rw [hs] at hc
          have hbd := sum_marks_sub_subset_le H h4nd ((List.nodup_finRange _).filter _) hsub
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hbd
          change H.twiceInternalMarks U + 2 * 4 ≤
            (H.marks e + (H.marks (H.mate e) + (H.marks f + (H.marks (H.mate f) + 0)))) + 2 * H.twiceInternalEdges U at hbd
          rw [H.marks_symm e, H.marks_symm f] at hbd
          omega
        · let U : Fin B → Bool := fun x => decide (x = v) || decide (x = u) || decide (x = w)
          have hsz : ((List.finRange B).filter U).length = 3 :=
            filter_eq3_len (Ne.symm huv) (Ne.symm hwv) huw
          have hsub : ∀ x ∈ ([e, H.mate e, f, H.mate f] : List (Fin (3 * B))),
              x ∈ (List.finRange (3 * B)).filter (H.isInternalHalf U) := by
            intro x hx
            rw [List.mem_filter]; refine ⟨List.mem_finRange x, ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · simp [isInternalHalf, U, hve, u]
            · rcases List.mem_cons.mp hx with rfl | hx
              · have hme : vOf (H.mate e) = u := rfl
                simp [isInternalHalf, U, oppV, H.mate_inv, hve, hme]
              · rcases List.mem_cons.mp hx with rfl | hx
                · simp [isInternalHalf, U, hvf, w]
                · rcases List.mem_cons.mp hx with rfl | hx
                  · have hmf : vOf (H.mate f) = w := rfl
                    simp [isInternalHalf, U, oppV, H.mate_inv, hvf, hmf]
                  · cases hx
          have hge4 : 4 ≤ H.twiceInternalEdges U := by
            unfold twiceInternalEdges; simpa using nodup_subset_len_le h4nd hsub
          have hc := hcut U (by omega) (by omega) (by omega) (fun _ => hge4)
          have hs : H.sumLoadU U = H.load v + H.load u + H.load w :=
            filter_eq3_sum (Ne.symm huv) (Ne.symm hwv) huw H.load
          have h3 := H.three_sz_eq_internal_plus_boundary U
          rw [hsz] at h3; rw [hs] at hc
          have hbd := sum_marks_sub_subset_le H h4nd ((List.nodup_finRange _).filter _) hsub
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hbd
          change H.twiceInternalMarks U + 2 * 4 ≤
            (H.marks e + (H.marks (H.mate e) + (H.marks f + (H.marks (H.mate f) + 0)))) + 2 * H.twiceInternalEdges U at hbd
          rw [H.marks_symm e, H.marks_symm f] at hbd
          omega

/-! ## Section 3: Exact Finite Antisymmetric Discharging Certificate (`73` Local Types -> `G ≥ 35`) -/

def betaPos (s t m : Nat) : Int :=
  match s, t, m with
  | 0, 2, 0 => 1
  | 0, 3, 0 => 2
  | 1, 2, 0 => 1
  | 1, 3, 0 => 2
  | 1, 3, 1 => 1
  | 2, 3, 1 => 1
  | _, _, _ => 0

def beta (s t m : Nat) : Int :=
  betaPos s t m - betaPos t s m

theorem beta_antisymm (s t m : Nat) : beta s t m + beta t s m = 0 := by
  unfold beta
  omega

def localAdmissible (m0 t0 m1 t1 m2 t2 : Nat) : Bool :=
  let s := m0 + m1 + m2
  decide (s ≤ 3) &&
  decide (m0 ≤ t0) && decide (m1 ≤ t1) && decide (m2 ≤ t2) &&
  decide (s + t0 ≤ m0 + 4) && decide (s + t1 ≤ m1 + 4) && decide (s + t2 ≤ m2 + 4) &&
  decide (s + t0 + t1 ≤ m0 + m1 + 5) &&
  decide (s + t0 + t2 ≤ m0 + m2 + 5) &&
  decide (s + t1 + t2 ≤ m1 + m2 + 5)

set_option maxHeartbeats 2000000 in
/-- **Exact Kernel Discharging Verification**:
    For EVERY admissible ordered triple of half-edge types `(m_i ∈ Fin 3, t_i ∈ Fin 4)`,
    `3 * s + beta(s, t0, m0) + beta(s, t1, m1) + beta(s, t2, m2) ≤ 6`. -/
theorem local_discharge_le_6 :
    ∀ (m0 m1 m2 : Fin 3) (t0 t1 t2 : Fin 4),
      localAdmissible m0.val t0.val m1.val t1.val m2.val t2.val = true →
      (3 * ((m0.val + m1.val + m2.val : Nat) : Int)) +
        beta (m0.val + m1.val + m2.val) t0.val m0.val +
        beta (m0.val + m1.val + m2.val) t1.val m1.val +
        beta (m0.val + m1.val + m2.val) t2.val m2.val ≤ 6 := by
  decide +kernel

def unorderedTypeStats : Nat × Nat :=
  let pairs := (List.finRange 3).flatMap (fun m => (List.finRange 4).map (fun t => (m.val, t.val)))
  let rec go : List (Nat × Nat) → Nat × Nat
    | [] => (0, 0)
    | p0 :: ps =>
      let rec go2 : List (Nat × Nat) → Nat × Nat
        | [] => (0, 0)
        | p1 :: qs =>
          let (c3, z3) := (p1 :: qs).foldl (fun (acc : Nat × Nat) p2 =>
            if localAdmissible p0.1 p0.2 p1.1 p1.2 p2.1 p2.2 then
              let s := p0.1 + p1.1 + p2.1
              let val : Int := (3 * (s : Int)) + beta s p0.2 p0.1 + beta s p1.2 p1.1 + beta s p2.2 p2.1
              (acc.1 + 1, acc.2 + if val == 6 then 1 else 0)
            else acc) (0, 0)
          let (c2, z2) := go2 qs
          (c3 + c2, z3 + z2)
      let (ca, za) := go2 (p0 :: ps)
      let (cb, zb) := go ps
      (ca + cb, za + zb)
  go pairs

theorem unordered_admissible_types_eq_73_tight_20 : unorderedTypeStats = (73, 20) := by
  decide +kernel

/-- General involution cancellation lemma: for ANY involution `mate : Fin N → Fin N` and ANY
    antisymmetric function `f : Fin N → Int` (`∀ h, f h + f (mate h) = 0`), the sum over
    all `Fin N` vanishes identically (including loops). -/
theorem sum_int_involution_zero {N : Nat} (mate : Fin N → Fin N)
    (hmate : ∀ h, mate (mate h) = h)
    (f : Fin N → Int) (hanti : ∀ h, f h + f (mate h) = 0) :
    ((List.finRange N).map f).sum = 0 := by
  have hperm : ((List.finRange N).map (fun h => f (mate h))).sum = ((List.finRange N).map f).sum := by
    have hinj : ∀ a b : Fin N, mate a = mate b → a = b := by
      intro a b hab; rw [← hmate a, hab, hmate b]
    have hnd_m : ((List.finRange N).map mate).Nodup :=
      nodup_map_inj hinj (List.nodup_finRange N)
    have hmem_m : ∀ x : Fin N, x ∈ (List.finRange N).map mate := by
      intro x; rw [List.mem_map]; exact ⟨mate x, List.mem_finRange _, hmate x⟩
    have hperm_list : ∀ (A B : List (Fin N)), A.Nodup → B.Nodup → (∀ x, x ∈ A ↔ x ∈ B) →
        (A.map f).sum = (B.map f).sum := by
      intro A B hA hB hiff
      induction A generalizing B with
      | nil =>
        have hBnil : B = [] := by
          cases B with
          | nil => rfl
          | cons b _ => exact False.elim (List.not_mem_nil ((hiff b).mpr (by simp)))
        subst hBnil; rfl
      | cons a as ih =>
        obtain ⟨ha, has⟩ := List.nodup_cons.mp hA
        have haB : a ∈ B := (hiff a).mp (by simp)
        have hBer_sum : ((B.erase a).map f).sum + f a = (B.map f).sum := by
          clear ih has hiff
          induction B with
          | nil => cases haB
          | cons x xs ihb =>
            by_cases hxa : x = a
            · subst hxa; simp [List.erase_cons_head]; omega
            · have hxmem : a ∈ xs := by
                rcases List.mem_cons.mp haB with h | h
                · exact False.elim (hxa h.symm)
                · exact h
              have hbeq : (x == a) = false := beq_false_of_ne hxa
              rw [List.erase_cons, hbeq]
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              have := ihb (List.nodup_cons.mp hB).2 hxmem
              omega
        have hrec := ih (B.erase a) has (hB.erase a) (fun y => by
          constructor
          · intro hy
            have hya : y ≠ a := fun e => ha (e ▸ hy)
            exact (List.mem_erase_of_ne hya).mpr ((hiff y).mp (by simp [hy]))
          · intro hy
            have hya : y ≠ a := fun e => not_mem_erase_self_of_nodup hB (e ▸ hy)
            rcases List.mem_cons.mp ((hiff y).mpr (List.mem_of_mem_erase hy)) with rfl | hyas
            · exact False.elim (hya rfl)
            · exact hyas)
        simp only [List.map_cons, List.sum_cons]
        omega
    have hmap_eq := hperm_list ((List.finRange N).map mate) (List.finRange N) hnd_m (List.nodup_finRange N)
      (fun x => ⟨fun _ => List.mem_finRange x, fun _ => hmem_m x⟩)
    rw [List.map_map] at hmap_eq
    exact hmap_eq
  have hsum_add : ∀ l : List (Fin N),
      (l.map f).sum + (l.map (fun h => f (mate h))).sum = (l.map (fun h => f h + f (mate h))).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega
  have hzero : ((List.finRange N).map (fun h => f h + f (mate h))).sum = 0 := by
    have aux : ∀ l : List (Fin N), (l.map (fun h => f h + f (mate h))).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, hanti x, ih]; rfl
    exact aux _
  have h2 := hsum_add (List.finRange N)
  rw [hperm, hzero] at h2
  omega

def heCharge {B : Nat} (H : TerminalCore B) (h : Fin (3 * B)) : Int :=
  beta (H.load (vOf h)) (H.load (H.oppV h)) (H.marks h)

def vertexCharge {B : Nat} (H : TerminalCore B) (v : Fin B) : Int :=
  H.heCharge (heOf v ⟨0, by decide⟩) +
  H.heCharge (heOf v ⟨1, by decide⟩) +
  H.heCharge (heOf v ⟨2, by decide⟩)

theorem sum_vertexCharge_zero {B : Nat} (H : TerminalCore B) :
    ((List.finRange B).map H.vertexCharge).sum = 0 := by
  have htriple : ∀ n : Nat, (hn : n ≤ B) →
      (((List.finRange n).map (fun x => (⟨x.val, by omega⟩ : Fin B))).map H.vertexCharge).sum =
      (((List.finRange (3 * n)).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B)))).map H.heCharge).sum := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      have ihk := ih (by omega)
      rw [List.finRange_succ_last, List.map_append, List.map_append, List.sum_append]
      rw [finRange_triple_step k hn, List.map_append, List.sum_append]
      have hih_eq : (List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin B)) =
          ((List.finRange k).map Fin.castSucc).map (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin B)) := by
        rw [List.map_map]; rfl
      rw [← hih_eq, ihk]
      simp [vertexCharge, Int.add_assoc]
  have hfull := htriple B (Nat.le_refl B)
  have hmap_idB : (List.finRange B).map (fun x : Fin B => (⟨x.val, x.isLt⟩ : Fin B)) = List.finRange B := by simp
  have hmap_id3B : (List.finRange (3 * B)).map (fun h : Fin (3 * B) => (⟨h.val, h.isLt⟩ : Fin (3 * B))) = List.finRange (3 * B) := by simp
  rw [hmap_idB, hmap_id3B] at hfull
  rw [hfull]
  apply sum_int_involution_zero H.mate H.mate_inv H.heCharge
  intro h
  unfold heCharge oppV
  rw [H.mate_inv h, H.marks_symm h]
  exact beta_antisymm _ _ _

/-- **Theorem 2 (`EXP-065` Core Vertex Discharging Bound `B ≥ 23`)**:
    Every terminal-marked cubic multigraph (allowing loops and parallel edges) obeying the
    local small-cluster cut inequalities (`|U| ≤ 3`) has at least `23` core vertices. -/
theorem core_vertices_ge_23 {B : Nat} (H : TerminalCore B) (hcut : H.SatisfiesSmallClusterCuts) :
    23 ≤ B := by
  have hv_le : ∀ v : Fin B, (3 * (H.load v : Int)) + H.vertexCharge v ≤ 6 := by
    intro v
    let h0 := heOf v ⟨0, by decide⟩
    let h1 := heOf v ⟨1, by decide⟩
    let h2 := heOf v ⟨2, by decide⟩
    have hm0 : H.marks h0 < 3 := Nat.lt_succ_of_le (H.marks_le_two h0)
    have hm1 : H.marks h1 < 3 := Nat.lt_succ_of_le (H.marks_le_two h1)
    have hm2 : H.marks h2 < 3 := Nat.lt_succ_of_le (H.marks_le_two h2)
    have ht0 : H.load (H.oppV h0) < 4 := Nat.lt_succ_of_le (H.load_le_three hcut _)
    have ht1 : H.load (H.oppV h1) < 4 := Nat.lt_succ_of_le (H.load_le_three hcut _)
    have ht2 : H.load (H.oppV h2) < 4 := Nat.lt_succ_of_le (H.load_le_three hcut _)
    have hadm : localAdmissible (H.marks h0) (H.load (H.oppV h0))
                                (H.marks h1) (H.load (H.oppV h1))
                                (H.marks h2) (H.load (H.oppV h2)) = true := by
      have hs3 := H.load_le_three hcut v
      have hmo0 := H.marks_le_opp_load h0
      have hmo1 := H.marks_le_opp_load h1
      have hmo2 := H.marks_le_opp_load h2
      have he0 := H.edge_load_bound hcut h0; rw [vOf_heOf] at he0
      have he1 := H.edge_load_bound hcut h1; rw [vOf_heOf] at he1
      have he2 := H.edge_load_bound hcut h2; rw [vOf_heOf] at he2
      have hw01 := H.walk2_load_bound hcut v (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
      have hw02 := H.walk2_load_bound hcut v (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
      have hw12 := H.walk2_load_bound hcut v (i := ⟨1, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
      unfold localAdmissible
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs3, hmo0⟩, hmo1⟩, hmo2⟩, he0⟩, he1⟩, he2⟩, hw01⟩, hw02⟩, hw12⟩
    have hdis := local_discharge_le_6 ⟨H.marks h0, hm0⟩ ⟨H.marks h1, hm1⟩ ⟨H.marks h2, hm2⟩
                   ⟨H.load (H.oppV h0), ht0⟩ ⟨H.load (H.oppV h1), ht1⟩ ⟨H.load (H.oppV h2), ht2⟩ hadm
    have hchg : H.vertexCharge v =
        beta (H.load v) (H.load (H.oppV h0)) (H.marks h0) +
        beta (H.load v) (H.load (H.oppV h1)) (H.marks h1) +
        beta (H.load v) (H.load (H.oppV h2)) (H.marks h2) := by
      unfold vertexCharge heCharge
      rw [vOf_heOf, vOf_heOf, vOf_heOf]
    have hload_def : H.marks h0 + H.marks h1 + H.marks h2 = H.load v := rfl
    dsimp only at hdis
    rw [hload_def] at hdis
    rw [hchg]
    omega
  have hsum_le : ∀ l : List (Fin B),
      (l.map (fun v => (3 * (H.load v : Int)) + H.vertexCharge v)).sum ≤ 6 * (l.length : Int) := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := hv_le x
      omega
  have hsplit_sum : ∀ l : List (Fin B),
      (l.map (fun v => (3 * (H.load v : Int)) + H.vertexCharge v)).sum =
      3 * ((l.map H.load).sum : Int) + (l.map H.vertexCharge).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      omega
  have hmain := hsum_le (List.finRange B)
  rw [hsplit_sum, H.sum_all_loads_eq_46, H.sum_vertexCharge_zero, List.length_finRange] at hmain
  omega

/-- **Theorem 3 (`EXP-065` Terminal-core CNOT bound `G ≥ 35`)**:
    Since `B = 2 * G - 46` is even, `B ≥ 23` implies `B ≥ 24` and hence **`35 ≤ G`**. -/
theorem terminal_core_cnot_ge_35 {G B : Nat} (hB : B + 46 = 2 * G)
    (H : TerminalCore B) (hcut : H.SatisfiesSmallClusterCuts) :
    24 ≤ B ∧ 35 ≤ G := by
  have h23 := H.core_vertices_ge_23 hcut
  omega

end TerminalCore

/-! ## Section 4: Degree-2 Suppression Preserves Cut Capacities (Multigraph Compression Lemma) -/

structure MEdge where
  u : Nat
  v : Nat
  m : Nat

def multigraphCut (S : Nat → Bool) (es : List MEdge) : Nat :=
  (es.filter (fun e => S e.u != S e.v)).length

theorem suppress_deg2_exact_cut (S : Nat → Bool) (x a b m1 m2 : Nat)
    (hax : a ≠ x) (hbx : b ≠ x) (rest : List MEdge)
    (hrest : ∀ e ∈ rest, e.u ≠ x ∧ e.v ≠ x) :
    ∃ S' : Nat → Bool,
      (∀ y, y ≠ x → S' y = S y) ∧
      multigraphCut S' (⟨a, x, m1⟩ :: ⟨x, b, m2⟩ :: rest) =
      multigraphCut S (⟨a, b, m1 + m2⟩ :: rest) := by
  let S' : Nat → Bool := fun y => if y = x then S a else S y
  refine ⟨S', fun y hy => by simp [S', hy], ?_⟩
  unfold multigraphCut
  have hrest_eq : rest.filter (fun e => S' e.u != S' e.v) = rest.filter (fun e => S e.u != S e.v) := by
    apply List.filter_congr
    intro e he
    obtain ⟨hu, hv⟩ := hrest e he
    simp [S', hu, hv]
  simp only [List.filter_cons, S', hax, hbx, ↓reduceIte, bne_self_eq_false]
  rw [hrest_eq]
  cases (S a != S b) <;> simp

theorem circuit_core_vertex_count (G : Nat) (hG : 23 ≤ G) :
    (2 * G - 23) - 23 + 46 = 2 * G := by
  omega

theorem small_cluster_floor_implies_le (L b : Nat) (hb : b ≤ 5) (hL : L ≤ 14)
    (hfloor : entropyFloor L ≤ b) : L ≤ b := by
  unfold entropyFloor at hfloor
  omega

/-! ## Section 5: Direct Full-Clifford Spacetime Cut-Capacity Steps on `Proof.Core.Circuit` -/

inductive AtomicOp where
  | loc (op : Local)
  | cx (e : Pair)

def applyAtomicP (p : Pa) : AtomicOp → Pa
  | .loc o => oneP p o
  | .cx e => cxP p e

def flattenLayer (l : Layer) : List AtomicOp :=
  l.gates.map AtomicOp.cx ++ l.afterGates.map AtomicOp.loc

def flattenCircuit (c : Circuit) : List AtomicOp :=
  c.before.map AtomicOp.loc ++ c.layers.flatMap flattenLayer

theorem applyAtomicP_foldl_eq_circuitP (c : Circuit) (p : Pa) :
    (flattenCircuit c).foldl applyAtomicP p = circuitP c p := by
  unfold flattenCircuit circuitP
  rw [List.foldl_append]
  have hloc : ∀ (ls : List Local) (q : Pa),
      (ls.map AtomicOp.loc).foldl applyAtomicP q = localsP q ls := by
    intro ls; induction ls with
    | nil => intro q; rfl
    | cons o os ih => intro q; exact ih (oneP q o)
  have hcx : ∀ (gs : List Pair) (q : Pa),
      (gs.map AtomicOp.cx).foldl applyAtomicP q = gatesP q gs := by
    intro gs; induction gs with
    | nil => intro q; rfl
    | cons e es ih => intro q; exact ih (cxP q e)
  rw [hloc]
  have hlay : ∀ (ls : List Layer) (q : Pa),
      (ls.flatMap flattenLayer).foldl applyAtomicP q = layersP ls q := by
    intro ls; induction ls with
    | nil => intro q; rfl
    | cons l rest ih =>
      intro q
      simp only [List.flatMap_cons, List.foldl_append, flattenLayer, layersP]
      rw [hcx, hloc]
      exact ih _
  exact hlay c.layers _

def restrictPa (A : Wire → Bool) (p : Pa) : Pa :=
  fun i => if A i then p i else off

def opCutCost (A : Wire → Bool) : AtomicOp → Nat
  | .loc _ => 0
  | .cx e => if A e.1 != A e.2 then 1 else 0

def imageCard {α β : Type} [DecidableEq β] (f : α → β) (L : List α) : Nat :=
  (dedupList (L.map f)).length

private theorem imageCard_comp_le {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (g : β → γ) (f : α → β) (L : List α) :
    imageCard (fun x => g (f x)) L ≤ imageCard f L := by
  unfold imageCard
  have hsub : ∀ y ∈ dedupList (L.map (fun x => g (f x))),
      y ∈ (dedupList (L.map f)).map g := by
    intro y hy
    have hy' := (mem_dedupList _ _).mp hy
    rw [List.mem_map] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact List.mem_map_of_mem ((mem_dedupList _ _).mpr (List.mem_map_of_mem hx))
  have hle := nodup_subset_len_le (nodup_dedupList _) hsub
  simpa using hle

private theorem imageCard_one_bit_le {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (f : α → β) (b : α → Bool) (g : β → Bool → γ) (L : List α) :
    imageCard (fun x => g (f x) (b x)) L ≤ 2 * imageCard f L := by
  unfold imageCard
  let img := dedupList (L.map f)
  let pool := img.map (fun y => g y false) ++ img.map (fun y => g y true)
  have hsub : ∀ z ∈ dedupList (L.map (fun x => g (f x) (b x))), z ∈ pool := by
    intro z hz
    have hz' := (mem_dedupList _ _).mp hz
    rw [List.mem_map] at hz'
    obtain ⟨x, hx, rfl⟩ := hz'
    have hfx : f x ∈ img := (mem_dedupList _ _).mpr (List.mem_map_of_mem hx)
    cases b x
    · exact List.mem_append_left _ (List.mem_map_of_mem hfx)
    · exact List.mem_append_right _ (List.mem_map_of_mem hfx)
  have hle := nodup_subset_len_le (nodup_dedupList _) hsub
  have hplen : pool.length = 2 * (dedupList (L.map f)).length := by
    simp [pool, img, List.length_append]; omega
  omega

theorem imageCard_loc_le (A : Wire → Bool) (o : Local) (L : List Pa) :
    imageCard (fun p => restrictPa A (oneP p o)) L ≤ imageCard (restrictPa A) L := by
  let g : Pa → Pa := fun r => match o with
    | .h q => if A q then oneP r (.h q) else r
    | .s q => if A q then oneP r (.s q) else r
  have hg : ∀ p, restrictPa A (oneP p o) = g (restrictPa A p) := by
    intro p; cases o with
    | h q =>
      funext i; by_cases hAq : A q = true <;> by_cases hiq : i = q
      · subst hiq; simp [g, restrictPa, oneP, hAq]
      · simp [g, restrictPa, oneP, hAq, hiq]
      · subst hiq; simp [g, restrictPa, hAq]
      · simp [g, restrictPa, oneP, hAq, hiq]
    | s q =>
      funext i; by_cases hAq : A q = true <;> by_cases hiq : i = q
      · subst hiq; simp [g, restrictPa, oneP, hAq]
      · simp [g, restrictPa, oneP, hAq, hiq]
      · subst hiq; simp [g, restrictPa, hAq]
      · simp [g, restrictPa, oneP, hAq, hiq]
  have hEq : (fun p => restrictPa A (oneP p o)) = (fun p => g (restrictPa A p)) := funext hg
  rw [hEq]
  exact imageCard_comp_le g (restrictPa A) L

theorem imageCard_cx_le (A : Wire → Bool) (e : Pair) (L : List Pa) :
    imageCard (fun p => restrictPa A (cxP p e)) L ≤
      2 ^ (opCutCost A (.cx e)) * imageCard (restrictPa A) L := by
  cases h1 : A e.1 <;> cases h2 : A e.2
  · have hcost : opCutCost A (.cx e) = 0 := by simp [opCutCost, h1, h2]
    rw [hcost, Nat.pow_zero, Nat.one_mul]
    have hEq : (fun p => restrictPa A (cxP p e)) = restrictPa A := by
      funext p i; by_cases hi1 : i = e.1
      · subst hi1; simp [restrictPa, h1]
      · by_cases hi2 : i = e.2
        · subst hi2; simp [restrictPa, h2]
        · simp [restrictPa, cxP, hi1, hi2]
    rw [hEq]; exact Nat.le_refl _
  · have hcost : opCutCost A (.cx e) = 1 := by simp [opCutCost, h1, h2]
    rw [hcost, Nat.pow_one]
    let g : Pa → Bool → Pa := fun r bit i =>
      if i = e.2 then (bit ^^ (r e.2).1, (r e.2).2) else r i
    have hEq : (fun p => restrictPa A (cxP p e)) = (fun p => g (restrictPa A p) (p e.1).1) := by
      funext p i
      by_cases hi2 : i = e.2
      · subst hi2
        have hne : e.2 ≠ e.1 := fun h => by rw [h] at h2; simp [h1] at h2
        simp [g, restrictPa, cxP, targ, h2, hne]
      · by_cases hi1 : i = e.1
        · subst hi1; simp [g, restrictPa, h1, hi2]
        · simp [g, restrictPa, cxP, hi1, hi2]
    rw [hEq]
    exact imageCard_one_bit_le (restrictPa A) (fun p => (p e.1).1) g L
  · have hcost : opCutCost A (.cx e) = 1 := by simp [opCutCost, h1, h2]
    rw [hcost, Nat.pow_one]
    let g : Pa → Bool → Pa := fun r bit i =>
      if i = e.1 then ((r e.1).1, (r e.1).2 ^^ bit) else r i
    have hEq : (fun p => restrictPa A (cxP p e)) = (fun p => g (restrictPa A p) (p e.2).2) := by
      funext p i
      by_cases hi1 : i = e.1
      · subst hi1; simp [g, restrictPa, cxP, ctrl, h1]
      · by_cases hi2 : i = e.2
        · subst hi2; simp [g, restrictPa, h2, hi1]
        · simp [g, restrictPa, cxP, hi1, hi2]
    rw [hEq]
    exact imageCard_one_bit_le (restrictPa A) (fun p => (p e.2).2) g L
  · have hcost : opCutCost A (.cx e) = 0 := by simp [opCutCost, h1, h2]
    rw [hcost, Nat.pow_zero, Nat.one_mul]
    have hEq : (fun p => restrictPa A (cxP p e)) = (fun p => cxP (restrictPa A p) e) := by
      funext p i
      by_cases hi1 : i = e.1
      · subst hi1; simp [restrictPa, cxP, h1, h2]
      · by_cases hi2 : i = e.2
        · subst hi2; simp [restrictPa, cxP, hi1, h1, h2]
        · simp [restrictPa, cxP, hi1, hi2]
    rw [hEq]
    exact imageCard_comp_le (fun r => cxP r e) (restrictPa A) L

theorem imageCard_flip_one_wire_le (A : Wire → Bool) (q : Wire) (L : List Pa) :
    let B : Wire → Bool := fun i => if i = q then !A q else A i
    imageCard (restrictPa B) L * 2 ^ (subsetCard A) ≤
      imageCard (restrictPa A) L * 2 ^ (subsetCard B + 1) := by
  intro B
  cases hAq : A q
  · have hcard : subsetCard B = subsetCard A + 1 := by
      unfold subsetCard
      have aux : ∀ l : List Wire, l.Nodup → q ∈ l →
          (l.filter B).length = (l.filter A).length + 1 := by
        intro l hnd hm; induction l with
        | nil => cases hm
        | cons x xs ih =>
          obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
          simp only [List.filter_cons]
          by_cases hxq : x = q
          · subst hxq
            have hBf : xs.filter B = xs.filter A := List.filter_congr (fun y hy => by
              have hyx : y ≠ x := fun e => hx (e ▸ hy)
              simp [B, hyx])
            have hBx : B x = true := by simp [B, hAq]
            rw [hBx, hAq, hBf]
            simp
          · have hBx : B x = A x := by simp [B, hxq]
            rw [hBx]
            rcases List.mem_cons.mp hm with h | h
            · exact False.elim (hxq h.symm)
            · have := ih hxs h
              cases A x <;> simp <;> omega
      exact aux wires (List.nodup_finRange 23) (List.mem_finRange q)
    have h4 : imageCard (restrictPa B) L ≤ 4 * imageCard (restrictPa A) L := by
      let f1 : Pa → Pa × Bool := fun p => (restrictPa A p, (p q).1)
      have h1 : imageCard f1 L ≤ 2 * imageCard (restrictPa A) L :=
        imageCard_one_bit_le (restrictPa A) (fun p => (p q).1) (fun r b => (r, b)) L
      let g2 : (Pa × Bool) → Bool → Pa := fun rb b2 i =>
        if i = q then (rb.2, b2) else rb.1 i
      have hEq : restrictPa B = (fun p => g2 (f1 p) (p q).2) := by
        funext p i
        by_cases hiq : i = q
        · subst hiq; simp [restrictPa, B, hAq, g2, f1]
        · simp [restrictPa, B, hiq, g2, f1]
      rw [hEq]
      have h2 := imageCard_one_bit_le f1 (fun p => (p q).2) g2 L
      omega
    rw [hcard]
    have hpow : 2 ^ (subsetCard A + 1 + 1) = 4 * 2 ^ (subsetCard A) := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    rw [hpow]
    have hm := Nat.mul_le_mul_right (2 ^ subsetCard A) h4
    calc imageCard (restrictPa B) L * 2 ^ subsetCard A
        ≤ (4 * imageCard (restrictPa A) L) * 2 ^ subsetCard A := hm
      _ = imageCard (restrictPa A) L * (4 * 2 ^ subsetCard A) := by
            rw [Nat.mul_comm 4 _, Nat.mul_assoc]
  · have hcard : subsetCard A = subsetCard B + 1 := by
      unfold subsetCard
      have aux : ∀ l : List Wire, l.Nodup → q ∈ l →
          (l.filter A).length = (l.filter B).length + 1 := by
        intro l hnd hm; induction l with
        | nil => cases hm
        | cons x xs ih =>
          obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
          simp only [List.filter_cons]
          by_cases hxq : x = q
          · subst hxq
            have hBf : xs.filter B = xs.filter A := List.filter_congr (fun y hy => by
              have hyx : y ≠ x := fun e => hx (e ▸ hy)
              simp [B, hyx])
            have hBx : B x = false := by simp [B, hAq]
            rw [hBx, hAq, hBf]
            simp
          · have hBx : B x = A x := by simp [B, hxq]
            rw [hBx]
            rcases List.mem_cons.mp hm with h | h
            · exact False.elim (hxq h.symm)
            · have := ih hxs h
              cases A x <;> simp <;> omega
      exact aux wires (List.nodup_finRange 23) (List.mem_finRange q)
    have h1 : imageCard (restrictPa B) L ≤ imageCard (restrictPa A) L := by
      have hEq : restrictPa B = (fun p => restrictPa B (restrictPa A p)) := by
        funext p i; by_cases hiq : i = q
        · subst hiq; simp [restrictPa, B, hAq]
        · simp only [restrictPa, B, hiq, ↓reduceIte]; cases A i <;> rfl
      rw [hEq]
      exact imageCard_comp_le (restrictPa B) (restrictPa A) L
    rw [hcard]
    exact Nat.mul_le_mul_right _ h1

end Golay
