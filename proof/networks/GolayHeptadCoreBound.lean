import Proof.GolayTerminalCoreBound
import Proof.GolayHeptadTables

/-! # EXP-071: Conditional heptad-overlap discharging lower bound (`G ≥ 36`)

EXP-082 constructs the required labeled core from the original circuit in
Proof.GolayCircuitCoreBound and proves Golay.circuit_cnot_ge_36.

Directly over the canonical full ancilla-free 23-qubit Clifford model (`Proof.Core`,
`Proof.Lemmas.Code`, `Proof.Lemmas.Linear`, `Proof.GolayTerminalCoreBound`) and the
kernel-checked finite radius-two discharging tables (`Proof.GolayHeptadTables`), we formalize:

1. **Golay Heptad & Octad Rigidity** (directly from `minimal_word` and `minimal_zero`):
   - `heptad_not_subset_octad`: no weight-7 word of `C` is contained in a weight-8 word of `S`.
   - `distinct_heptads_inter_le_3`: two distinct weight-7 words of `C` intersect in at most `3` wires.
   - `golay_card7_shortened_le_1_of_not_heptad`: non-heptad 7-subsets have shortened stabilizer
     cardinality `≤ 1` (entropy `7 > 6`).
   - `golay_card8_shortened_le_2_of_not_octad`: non-octad 8-subsets have shortened stabilizer
     cardinality `≤ 2` (entropy `≥ 7 > 6`).

2. **Labeled Terminal-Marked Cubic Multigraph (`LabeledCore B`) with Ordered Boundary Marks**:
   - Extends `TerminalCore B` with ordered terminal lists `edgeMarks : Fin (3 * B) → List Wire`
     satisfying `edgeMarks (mate h) = (edgeMarks h).reverse`, pairwise disjointness across edges,
     connectedness, and exact Golay entropy bounds on every ordered boundary-prefix cut.
   - Explicitly preserves self-loops, parallel edges, and repeated-image tree maps.

3. **Locally Injective 4-Vertex Tree Bound & Heptad Uniqueness Lemmas**:
   - `four_path_load_le_7` & `four_star_load_le_7`: every locally injective 4-vertex tree has
     unfolded load `W ≤ 7`, and `W = 7` forces an induced tree on 4 distinct vertices whose `7`
     incident marks form a Golay heptad (`Orth`).
   - `unique_high_ext_of_walk2`: any locally injective 3-vertex path has at most `1` high (`W ≥ 7`)
     4-vertex tree extension among its `5` unused incident half-edges.
   - `unique_high_ext_of_saturated_edge`: any saturated edge (`s_u + s_v - m_e = 4`) has at most `1`
     high 4-vertex path extension across BOTH endpoints combined (including self-loop handling).

4. **Global Radius-Two Discharging & Universal Full-Model Bound `G ≥ 36`**:
   - Global antisymmetric transfer cancellation `sum_alpha_zero` (`∑ α = 0`, including loops).
   - Global extension bound `sum_extCharge_le_zero` (`∑ c_v ≤ 0`, including loops).
   - Combining with `HeptadTables.star_discharge_ineq` yields `54 * 46 ≤ 102 * B`, hence
     `25 ≤ B` (`core_vertices_ge_25`), and by even parity `B + 46 = 2 * G`,
     **`26 ≤ B ∧ 36 ≤ G`** (`heptad_terminal_core_cnot_ge_36`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace Golay

open TerminalCore
open HeptadTables

/-! ## Section 1: Algebraic Golay Heptad & Octad Rigidity -/

theorem bw_eq_subsetCard (A : Bits) : bw A = subsetCard A := by
  unfold bw subsetCard
  have aux : ∀ l : List Wire, over l (fun i => (A i).toNat) = (l.filter A).length := by
    intro l
    induction l with
    | nil => simp [over]
    | cons x xs ih =>
      rw [over_cons, List.filter_cons]
      cases A x <;> simp [ih] <;> omega
  exact aux wires

theorem subsetCard_le_23 (A : Wire → Bool) : subsetCard A ≤ 23 := by
  unfold subsetCard
  have h1 : (wires.filter A).length ≤ wires.length := List.length_filter_le A wires
  have h2 : wires.length = 23 := by simp [wires]
  omega

/-- No Golay heptad (`w ∈ C`, `|w| = 7`) can be contained inside a Golay octad (`u ∈ S`, `|u| = 8`). -/
theorem heptad_not_subset_octad {A B : Bits}
    (hA : Orth A) (hcA : subsetCard A = 7)
    (hB : dual B) (hcB : subsetCard B = 8) :
    ¬ BitsInside B A := by
  intro hsub
  have hconst : ConstCheck (bx A B) (parity A 0) := by
    intro j
    rw [parity_add, orth_constant hA j, hB j, Bool.xor_false]
  have hbw_add : bw (bx A B) + bw A = bw B := by
    unfold bw
    have aux : ∀ l : List Wire,
        over l (fun i => (bx A B i).toNat) + over l (fun i => (A i).toNat) =
        over l (fun i => (B i).toNat) := by
      intro l
      induction l with
      | nil => simp [over]
      | cons x xs ih =>
        rw [over_cons, over_cons, over_cons]
        cases hBx : B x
        · have hAx : A x = false := hsub x hBx
          simp [bx, hAx, hBx]
          exact ih
        · cases hAx : A x <;> simp [bx, hAx, hBx] at ih ⊢ <;> omega
    exact aux wires
  rw [bw_eq_subsetCard, bw_eq_subsetCard, bw_eq_subsetCard, hcA, hcB] at hbw_add
  have hbw1 : subsetCard (bx A B) = 1 := by omega
  rcases minimal_word (bx A B) (parity A 0) hconst with hz | h7
  · have : bw (bx A B) = 0 := by rw [hz]; decide
    rw [bw_eq_subsetCard] at this; omega
  · rw [bw_eq_subsetCard] at h7; omega

/-- Two distinct Golay heptads (`u, v ∈ C`, `|u| = |v| = 7`) intersect in at most `3` wires. -/
theorem distinct_heptads_inter_le_3 {A B : Bits}
    (hA : Orth A) (hcA : subsetCard A = 7)
    (hB : Orth B) (hcB : subsetCard B = 7)
    (hne : A ≠ B) :
    subsetCard (fun i => A i && B i) ≤ 3 := by
  have hne_bx : bx A B ≠ emptyW := fun h => hne ((bx_eq_empty_iff A B).mp h)
  have h7 : 7 ≤ bw (bx A B) :=
    (minimal_word (bx A B) _ (orth_constant (orth_bx hA hB))).resolve_left hne_bx
  have hid : bw (bx A B) + 2 * bw (fun i => A i && B i) = bw A + bw B := by
    unfold bw
    have aux : ∀ l : List Wire,
        over l (fun i => (bx A B i).toNat) + 2 * over l (fun i => (A i && B i).toNat) =
        over l (fun i => (A i).toNat) + over l (fun i => (B i).toNat) := by
      intro l
      induction l with
      | nil => simp [over]
      | cons x xs ih =>
        rw [over_cons, over_cons, over_cons, over_cons]
        cases hAx : A x <;> cases hBx : B x <;> simp [bx, hAx, hBx] at ih ⊢ <;> omega
    exact aux wires
  rw [bw_eq_subsetCard, bw_eq_subsetCard, bw_eq_subsetCard, bw_eq_subsetCard, hcA, hcB] at hid
  rw [bw_eq_subsetCard] at h7
  omega

private theorem bitsInside_eq_of_bw_ge {A w : Bits}
    (hin : BitsInside A w) (hge : subsetCard A ≤ bw w) : w = A := by
  rw [← bw_eq_subsetCard A] at hge
  have aux : ∀ l : List Wire,
      (∀ i ∈ l, A i = false → w i = false) →
      over l (fun i => (A i).toNat) ≤ over l (fun i => (w i).toNat) →
      ∀ i ∈ l, w i = A i := by
    intro l
    induction l with
    | nil => intro _ _ _ hm; cases hm
    | cons x xs ih =>
      intro hsub hle
      rw [over_cons, over_cons] at hle
      have hxs_le : over xs (fun i => (w i).toNat) ≤ over xs (fun i => (A i).toNat) := by
        clear hle ih
        induction xs with
        | nil => simp [over]
        | cons y ys ihy =>
          rw [over_cons, over_cons]
          have hy := hsub y (by simp)
          have hrest := ihy (fun z hz => hsub z (by
            rcases List.mem_cons.mp hz with rfl | h
            · simp
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
          cases hAy : A y
          · have hwy := hy hAy; simp [hwy]; exact hrest
          · have h1 : (w y).toNat ≤ 1 := by cases w y <;> decide
            simp; omega
      have hx_eq : w x = A x := by
        have hsubx := hsub x (by simp)
        cases hAx : A x
        · exact hsubx hAx
        · cases hwx : w x
          · simp [hAx, hwx] at hle; omega
          · rfl
      have hxs_ge : over xs (fun i => (A i).toNat) ≤ over xs (fun i => (w i).toNat) := by
        rw [hx_eq] at hle; omega
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact hx_eq
      · exact ih (fun z hz => hsub z (by simp [hz])) hxs_ge i hmem
  funext i
  exact aux wires (fun j _ => hin j) hge i (List.mem_finRange i)

private theorem nodup_len_le_one_h {α : Type} {z : α} {P : α → Prop}
    (huniq : ∀ a, P a → a = z) {L : List α} (hnd : L.Nodup) (hP : ∀ x ∈ L, P x) : L.length ≤ 1 := by
  match L with
  | [] => simp
  | [_] => simp
  | a :: b :: _ =>
    exfalso
    have hab : a ≠ b := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
    exact hab ((huniq a (hP a (by simp))).trans (huniq b (hP b (by simp))).symm)

private theorem nodup_len_le_two_h {α : Type} {z : α} {P : α → Prop}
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
    by_cases haz : a = z
    · exact hbc (huniq b c (hP b (by simp)) (hP c (by simp))
        (fun h => hab (haz.trans h.symm)) (fun h => hac (haz.trans h.symm)))
    · by_cases hbz : b = z
      · exact hac (huniq a c (hP a (by simp)) (hP c (by simp)) haz (fun h => hbc (hbz.trans h.symm)))
      · exact hab (huniq a b (hP a (by simp)) (hP b (by simp)) haz hbz)

private theorem nodup_prod_len_le_h {α β : Type} [DecidableEq α] [DecidableEq β]
    {L : List (α × β)} (hnd : L.Nodup) {na nb : Nat}
    (ha : (dedupList (L.map Prod.fst)).length ≤ na)
    (hb : (dedupList (L.map Prod.snd)).length ≤ nb) :
    L.length ≤ na * nb := by
  let A := dedupList (L.map Prod.fst)
  let B := dedupList (L.map Prod.snd)
  let prodList := A.flatMap (fun a => B.map (fun b => (a, b)))
  have hsub : ∀ p ∈ L, p ∈ prodList := by
    intro p hp
    rw [List.mem_flatMap]
    refine ⟨p.1, (mem_dedupList _ _).mpr (List.mem_map_of_mem hp), ?_⟩
    rw [List.mem_map]
    exact ⟨p.2, (mem_dedupList _ _).mpr (List.mem_map_of_mem hp), rfl⟩
  have hle := nodup_subset_len_le hnd hsub
  have hplen : prodList.length = A.length * B.length := by
    have aux : ∀ xs : List α, (xs.flatMap (fun a => B.map (fun b => (a, b)))).length = xs.length * B.length := by
      intro xs; induction xs with
      | nil => simp
      | cons x tl ih => simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    exact aux A
  have hmul : A.length * B.length ≤ na * nb := Nat.mul_le_mul ha hb
  omega

/-- If `|A| = 7` and `A` is NOT a Golay heptad (`¬ Orth A`), then at most `1` target stabilizer
    is supported inside `A` (i.e. entropy `= 7 > 6`). -/
theorem golay_card7_shortened_le_1_of_not_heptad {A : Wire → Bool}
    (hcard : subsetCard A = 7) (hnot : ¬ Orth A)
    {L : List Pa} (hnd : L.Nodup)
    (hT : ∀ p ∈ L, TargetPa p ∧ ∀ i : Wire, A i = false → p i = off) :
    L.length ≤ 1 := by
  apply nodup_len_le_one_h (z := fun _ => off) (P := fun p => TargetPa p ∧ ∀ i, A i = false → p i = off)
  · intro p ⟨ht, hsupp⟩
    have hXin : BitsInside A (Xs p) := fun i hi => by simp [Xs, hsupp i hi, off]
    have hZin : BitsInside A (Zs p) := fun i hi => by simp [Zs, hsupp i hi, off]
    have hx0 : Xs p = emptyW := no_nonzero_S_of_card_le_7 (by omega) hXin ht.1
    have hz0 : Zs p = emptyW := by
      rcases minimal_word (Zs p) _ (orth_constant ht.2) with h0 | h7
      · exact h0
      · exfalso
        have heq : Zs p = A := bitsInside_eq_of_bw_ge hZin (by omega)
        exact hnot (heq ▸ ht.2)
    funext i
    have hxi := congrFun hx0 i
    have hzi := congrFun hz0 i
    simp [Xs, Zs, emptyW] at hxi hzi
    cases hp : p i with
    | mk x z =>
      simp [hp] at hxi hzi
      subst hxi; subst hzi; rfl
  · exact hnd
  · exact hT

/-- If `|A| = 8` and `A` is NOT a Golay octad (`¬ dual A`), then at most `2` target stabilizers
    are supported inside `A` (i.e. entropy `≥ 7 > 6`). -/
theorem golay_card8_shortened_le_2_of_not_octad {A : Wire → Bool}
    (hcard : subsetCard A = 8) (hnot : ¬ dual A)
    {L : List Pa} (hnd : L.Nodup)
    (hT : ∀ p ∈ L, TargetPa p ∧ ∀ i : Wire, A i = false → p i = off) :
    L.length ≤ 2 := by
  let pairs := L.map (fun p => (Xs p, Zs p))
  have hinj : ∀ p q : Pa, (Xs p, Zs p) = (Xs q, Zs q) → p = q := by
    intro p q heq
    have hx := congrArg Prod.fst heq
    have hz := congrArg Prod.snd heq
    funext i
    have hxi := congrFun hx i
    have hzi := congrFun hz i
    cases hp : p i; cases hq : q i
    simp [Xs, Zs, hp, hq] at hxi hzi
    simp [hxi, hzi]
  have hnd_p : pairs.Nodup := nodup_map_inj hinj hnd
  have hlen_p : L.length = pairs.length := by simp [pairs]
  have hX1 : (dedupList (pairs.map Prod.fst)).length ≤ 1 := by
    apply nodup_len_le_one_h (z := emptyW) (P := fun x => BitsInside A x ∧ dual x)
    · intro x ⟨hin, hd⟩
      rcases minimal_zero x hd with h0 | h8
      · exact h0
      · exfalso
        have heq : x = A := bitsInside_eq_of_bw_ge hin (by omega)
        exact hnot (heq ▸ hd)
    · exact nodup_dedupList _
    · intro x hx
      have hx' := (mem_dedupList _ _).mp hx
      rw [List.mem_map] at hx'; obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx'
      rw [List.mem_map] at hab; obtain ⟨p, hp, hpq⟩ := hab
      have hpa : Xs p = a := congrArg Prod.fst hpq
      subst hpa
      exact ⟨fun i hi => by simp [Xs, (hT p hp).2 i hi, off], (hT p hp).1.1⟩
  have hZ2 : (dedupList (pairs.map Prod.snd)).length ≤ 2 := by
    apply nodup_len_le_two_h (z := emptyW) (P := fun z => BitsInside A z ∧ Orth z)
    · intro a b ha hb hna hnb
      exact uniq_nonzero_C_of_card_le_10 (by omega) ha.1 hb.1 ha.2 hb.2 hna hnb
    · exact nodup_dedupList _
    · intro z hz
      have hz' := (mem_dedupList _ _).mp hz
      rw [List.mem_map] at hz'; obtain ⟨⟨a, b⟩, hab, rfl⟩ := hz'
      rw [List.mem_map] at hab; obtain ⟨p, hp, hpq⟩ := hab
      have hpb : Zs p = b := congrArg Prod.snd hpq
      subst hpb
      exact ⟨fun i hi => by simp [Zs, (hT p hp).2 i hi, off], (hT p hp).1.2⟩
  have hprod := nodup_prod_len_le_h hnd_p hX1 hZ2
  omega

/-! ## Section 2: Labeled Terminal-Marked Cubic Multigraph (`LabeledCore B`) with Ordered Boundary Marks -/

/-- Exact terminal-marked cubic multigraph carrying ordered distinct `Wire` labels along every
    edge (reversing under `mate`), preserving self-loops and parallel edges, and obeying exact
    Golay entropy cut demands on all ordered boundary prefixes. -/
structure LabeledCore (B : Nat) where
  core : TerminalCore B
  edgeMarks : Fin (3 * B) → List Wire
  edgeMarks_len : ∀ h, (edgeMarks h).length = core.marks h
  edgeMarks_rev : ∀ h, edgeMarks (core.mate h) = (edgeMarks h).reverse
  edgeMarks_nodup : ∀ h, (edgeMarks h).Nodup
  edgeMarks_disjoint : ∀ h1 h2 w, w ∈ edgeMarks h1 → w ∈ edgeMarks h2 → h1 = h2 ∨ h1 = core.mate h2
  connected : ∀ U : Fin B → Bool, (∃ u, U u = true) → (∃ v, U v = false) → 1 ≤ core.boundaryCap U
  ordered_prefix_floor :
    ∀ (U : Fin B → Bool) (k : Fin (3 * B) → Nat), (∀ h, k h ≤ core.marks h) →
      let A : Wire → Bool := fun w =>
        (List.finRange (3 * B)).any (fun h =>
          if core.isInternalHalf U h then decide (w ∈ edgeMarks h)
          else if core.isBoundaryHalf U h then decide (w ∈ (edgeMarks h).take (k h))
          else false)
      exactSizeFloor (subsetCard A) ≤ core.boundaryCap U
  ordered_prefix_card7 :
    ∀ (U : Fin B → Bool) (k : Fin (3 * B) → Nat), (∀ h, k h ≤ core.marks h) →
      let A : Wire → Bool := fun w =>
        (List.finRange (3 * B)).any (fun h =>
          if core.isInternalHalf U h then decide (w ∈ edgeMarks h)
          else if core.isBoundaryHalf U h then decide (w ∈ (edgeMarks h).take (k h))
          else false)
      subsetCard A = 7 → core.boundaryCap U ≤ 6 → Orth A
  ordered_prefix_card8 :
    ∀ (U : Fin B → Bool) (k : Fin (3 * B) → Nat), (∀ h, k h ≤ core.marks h) →
      let A : Wire → Bool := fun w =>
        (List.finRange (3 * B)).any (fun h =>
          if core.isInternalHalf U h then decide (w ∈ edgeMarks h)
          else if core.isBoundaryHalf U h then decide (w ∈ (edgeMarks h).take (k h))
          else false)
      subsetCard A = 8 → core.boundaryCap U ≤ 6 → dual A

namespace LabeledCore

def cutTerminals {B : Nat} (H : LabeledCore B) (U : Fin B → Bool) (k : Fin (3 * B) → Nat) : Wire → Bool :=
  fun w =>
    (List.finRange (3 * B)).any (fun h =>
      if H.core.isInternalHalf U h then decide (w ∈ H.edgeMarks h)
      else if H.core.isBoundaryHalf U h then decide (w ∈ (H.edgeMarks h).take (k h))
      else false)

def incidentTerminals {B : Nat} (H : LabeledCore B) (U : Fin B → Bool) : Wire → Bool :=
  H.cutTerminals U H.core.marks

theorem mem_incidentTerminals_iff {B : Nat} (H : LabeledCore B) (U : Fin B → Bool) (w : Wire) :
    H.incidentTerminals U w = true ↔
      ∃ h : Fin (3 * B), U (vOf h) = true ∧ w ∈ H.edgeMarks h := by
  unfold incidentTerminals cutTerminals
  rw [List.any_eq_true]
  constructor
  · rintro ⟨h, _, hh⟩
    have htk : (H.edgeMarks h).take (H.core.marks h) = H.edgeMarks h := by
      rw [← H.edgeMarks_len h, List.take_length]
    rw [htk] at hh
    unfold isInternalHalf isBoundaryHalf at hh
    cases h1 : U (vOf h) <;> cases h2 : U (H.core.oppV h) <;> simp [h1, h2] at hh
    · exact ⟨h, h1, hh⟩
    · exact ⟨h, h1, hh⟩
  · rintro ⟨h, hU, hw⟩
    refine ⟨h, List.mem_finRange h, ?_⟩
    have htk : (H.edgeMarks h).take (H.core.marks h) = H.edgeMarks h := by
      rw [← H.edgeMarks_len h, List.take_length]
    rw [htk]
    unfold isInternalHalf isBoundaryHalf
    cases U (H.core.oppV h) <;> simp [hU, hw]

/-- Reusable finite-set characteristic function `memBool xs`. -/
def memBool {B : Nat} (xs : List (Fin B)) : Fin B → Bool :=
  fun x => decide (x ∈ xs)

theorem filter_memBool_len {B : Nat} {xs : List (Fin B)} (hnd : xs.Nodup) :
    ((List.finRange B).filter (memBool xs)).length = xs.length := by
  have h1 : ∀ l : List (Fin B), l.Nodup → (∀ x ∈ xs, x ∈ l) → (l.filter (memBool xs)).length = xs.length := by
    intro l hl hsub
    have hnd_f : (l.filter (memBool xs)).Nodup := hl.filter _
    have hle1 : (l.filter (memBool xs)).length ≤ xs.length :=
      nodup_subset_len_le hnd_f (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    have hle2 : xs.length ≤ (l.filter (memBool xs)).length :=
      nodup_subset_len_le hnd (fun x hx => List.mem_filter.mpr ⟨hsub x hx, decide_eq_true hx⟩)
    omega
  exact h1 (List.finRange B) (List.nodup_finRange B) (fun x _ => List.mem_finRange x)

theorem filter_memBool_sum {B : Nat} {xs : List (Fin B)} (hnd : xs.Nodup) (f : Fin B → Nat) :
    (((List.finRange B).filter (memBool xs)).map f).sum = (xs.map f).sum := by
  have hperm : ∀ (A C : List (Fin B)), A.Nodup → C.Nodup → (∀ x, x ∈ A ↔ x ∈ C) →
      (A.map f).sum = (C.map f).sum := by
    intro A C hA hC hiff
    induction A generalizing C with
    | nil =>
      cases C with
      | nil => rfl
      | cons c _ => exact False.elim (List.not_mem_nil ((hiff c).mpr (by simp)))
    | cons a as ih =>
      obtain ⟨ha, has⟩ := List.nodup_cons.mp hA
      have haC : a ∈ C := (hiff a).mp (by simp)
      have hCer : ((C.erase a).map f).sum + f a = (C.map f).sum := by
        clear ih has hiff
        induction C with
        | nil => cases haC
        | cons x xs ihl =>
          by_cases hxa : x = a
          · subst hxa; simp [List.erase_cons_head, Nat.add_comm]
          · have hxmem : a ∈ xs := by
              rcases List.mem_cons.mp haC with h | h
              · exact False.elim (hxa h.symm)
              · exact h
            have hbeq : (x == a) = false := beq_false_of_ne hxa
            rw [List.erase_cons, hbeq]
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
            have := ihl (List.nodup_cons.mp hC).2 hxmem
            omega
      have hrec := ih (C.erase a) has (hC.erase a) (fun y => by
        constructor
        · intro hy
          have hya : y ≠ a := fun e => ha (e ▸ hy)
          exact (List.mem_erase_of_ne hya).mpr ((hiff y).mp (by simp [hy]))
        · intro hy
          have hya : y ≠ a := fun e => not_mem_erase_self_of_nodup hC (e ▸ hy)
          rcases List.mem_cons.mp ((hiff y).mpr (List.mem_of_mem_erase hy)) with rfl | hyas
          · exact False.elim (hya rfl)
          · exact hyas)
      simp only [List.map_cons, List.sum_cons]
      omega
  apply hperm _ _ ((List.nodup_finRange B).filter _) hnd
  intro x
  rw [List.mem_filter]
  exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨List.mem_finRange x, decide_eq_true h⟩⟩

private theorem list_count_eq_one_of_nodup {α : Type} [DecidableEq α] {x : α} {L : List α}
    (hnd : L.Nodup) : L.count x = if x ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
    rw [List.count_cons, ih htl]
    by_cases hxa : x = a
    · subst hxa
      have hna : x ∉ tl := ha
      simp [hna]
    · have hbeq : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
      simp [hbeq, hxa]

private theorem sum_count_wires (L : List Wire) :
    (wires.map (fun w => L.count w)).sum = L.length := by
  induction L with
  | nil =>
    have aux : ∀ l : List Wire, (l.map (fun _ => (0 : Nat))).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    exact aux wires
  | cons a tl ih =>
    have hstep : ∀ l : List Wire, l.Nodup → a ∈ l →
        (l.map (fun w => (a :: tl).count w)).sum = (l.map (fun w => tl.count w)).sum + 1 := by
      intro l hl hmem
      induction l with
      | nil => cases hmem
      | cons x xs ihx =>
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
        simp only [List.map_cons, List.sum_cons, List.count_cons]
        by_cases hxa : a = x
        · subst hxa
          have hrest : xs.map (fun w => tl.count w + (if (a == w) = true then 1 else 0)) =
              xs.map (fun w => tl.count w) := by
            apply List.map_congr_left
            intro y hy
            have hne : a ≠ y := fun e => hx (e ▸ hy)
            have hb : (a == y) = false := beq_false_of_ne hne
            simp [hb]
          simp only [beq_self_eq_true, ↓reduceIte, hrest]
          omega
        · have hb : (a == x) = false := beq_false_of_ne hxa
          have hmem' : a ∈ xs := by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact False.elim (hxa rfl)
            · exact h
          have hrec := ihx hxs hmem'
          simp only [List.count_cons] at hrec
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega
    rw [hstep wires (List.nodup_finRange 23) (List.mem_finRange a), ih, List.length_cons]

private theorem count_flatMap {α β : Type} [DecidableEq β] (L : List α) (f : α → List β) (x : β) :
    (L.flatMap f).count x = (L.map (fun a => (f a).count x)).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]

private theorem length_flatMap {α β : Type} (L : List α) (f : α → List β) :
    (L.flatMap f).length = (L.map (fun a => (f a).length)).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

/-- Exact double-counting identity (preserving loops and parallel edges):
    `2 * L(U) + twiceInternalMarks U = 2 * sumLoadU U`. -/
theorem incidentTerminals_card {B : Nat} (H : LabeledCore B) (U : Fin B → Bool) :
    2 * subsetCard (H.incidentTerminals U) + H.core.twiceInternalMarks U = 2 * H.core.sumLoadU U := by
  let f : Fin (3 * B) → List Wire := fun h =>
    if H.core.isInternalHalf U h then H.edgeMarks h
    else if H.core.isBoundaryHalf U h then H.edgeMarks h ++ H.edgeMarks h
    else []
  let pool := (List.finRange (3 * B)).flatMap f
  have hcount_w : ∀ w : Wire, pool.count w = if H.incidentTerminals U w then 2 else 0 := by
    intro w
    rw [count_flatMap]
    by_cases hw : H.incidentTerminals U w = true
    · simp only [hw, ↓reduceIte]
      obtain ⟨h0, hU0, hmem0⟩ := (H.mem_incidentTerminals_iff U w).mp hw
      have hmem_m0 : w ∈ H.edgeMarks (H.core.mate h0) := by
        rw [H.edgeMarks_rev h0, List.mem_reverse]; exact hmem0
      have hne_he : h0 ≠ H.core.mate h0 := (H.core.mate_ne h0).symm
      have hfc : ∀ h : Fin (3 * B), (f h).count w =
          if h = h0 then (if H.core.isInternalHalf U h0 then 1 else 2)
          else if h = H.core.mate h0 then (if H.core.isInternalHalf U h0 then 1 else 0)
          else 0 := by
        intro h
        by_cases hh0 : h = h0
        · subst hh0
          simp only [↓reduceIte, f]
          by_cases hint : H.core.isInternalHalf U h = true
          · simp only [hint, ↓reduceIte, list_count_eq_one_of_nodup (H.edgeMarks_nodup h), hmem0]
          · have hbd : H.core.isBoundaryHalf U h = true := by
              unfold isInternalHalf isBoundaryHalf at *
              cases h2 : U (H.core.oppV h) <;> simp_all
            simp only [hint, Bool.false_eq_true, ↓reduceIte, hbd, List.count_append,
              list_count_eq_one_of_nodup (H.edgeMarks_nodup h), hmem0]
        · by_cases hhm : h = H.core.mate h0
          · subst hhm
            simp only [hh0, ↓reduceIte, f]
            by_cases hint : H.core.isInternalHalf U h0 = true
            · have hintm : H.core.isInternalHalf U (H.core.mate h0) = true := by
                unfold isInternalHalf oppV at *
                rw [H.core.mate_inv h0]
                simp only [Bool.and_eq_true] at hint ⊢
                exact ⟨hint.2, hint.1⟩
              simp only [hint, hintm, ↓reduceIte, list_count_eq_one_of_nodup (H.edgeMarks_nodup _), hmem_m0]
            · have hUopp : U (H.core.oppV h0) = false := by
                unfold isInternalHalf at hint
                cases h2 : U (H.core.oppV h0) <;> simp_all
              have hni : H.core.isInternalHalf U (H.core.mate h0) = false := by
                unfold isInternalHalf; change (U (H.core.oppV h0) && _) = false; simp [hUopp]
              have hnb : H.core.isBoundaryHalf U (H.core.mate h0) = false := by
                unfold isBoundaryHalf; change (U (H.core.oppV h0) && _) = false; simp [hUopp]
              simp [hint, hni, hnb]
          · simp only [hh0, hhm, ↓reduceIte, f]
            have hnm : w ∉ H.edgeMarks h := fun hm => by
              rcases H.edgeMarks_disjoint h h0 w hm hmem0 with e | e
              · exact hh0 e
              · exact hhm e
            have hc0 : (H.edgeMarks h).count w = 0 := by
              rw [list_count_eq_one_of_nodup (H.edgeMarks_nodup h)]; simp [hnm]
            split
            · exact hc0
            · split
              · rw [List.count_append, hc0]
              · rfl
      have hsum_pair : ∀ (a b : Fin (3 * B)) (va vb : Nat), a ≠ b →
          ((List.finRange (3 * B)).map (fun h => if h = a then va else if h = b then vb else 0)).sum = va + vb := by
        intro a b va vb hab
        have h1 : ∀ (l : List (Fin (3 * B))) (x : Fin (3 * B)) (v : Nat), l.Nodup → x ∈ l →
            (l.map (fun h => if h = x then v else 0)).sum = v := by
          intro l x v hl hx
          induction l with
          | nil => cases hx
          | cons y ys ihy =>
            obtain ⟨hy, hys⟩ := List.nodup_cons.mp hl
            simp only [List.map_cons, List.sum_cons]
            by_cases hyx : y = x
            · subst hyx
              have hz : (ys.map (fun h => if h = y then v else 0)).sum = 0 := by
                have auxz : ∀ m : List (Fin (3 * B)), (∀ z ∈ m, z ≠ y) →
                    (m.map (fun h => if h = y then v else 0)).sum = 0 := by
                  intro m hm; induction m with
                  | nil => rfl
                  | cons u us ihu =>
                    simp only [List.map_cons, List.sum_cons, hm u (by simp), ↓reduceIte, Nat.zero_add]
                    exact ihu (fun z hz => hm z (by simp [hz]))
                exact auxz ys (fun z hz e => hy (e ▸ hz))
              simp [hz]
            · have hx' : x ∈ ys := by
                rcases List.mem_cons.mp hx with h | h
                · exact False.elim (hyx h.symm)
                · exact h
              simp [hyx, ihy hys hx']
        have hsplit : ∀ l : List (Fin (3 * B)),
            (l.map (fun h => if h = a then va else if h = b then vb else 0)).sum =
            (l.map (fun h => if h = a then va else 0)).sum +
            (l.map (fun h => if h = b then vb else 0)).sum := by
          intro l; induction l with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons]
            by_cases hya : y = a
            · subst hya; simp [hab, ihy]; omega
            · by_cases hyb : y = b
              · subst hyb; simp [Ne.symm hab, ihy]; omega
              · simp [hya, hyb, ihy]
        rw [hsplit, h1 _ a va (List.nodup_finRange _) (List.mem_finRange a),
            h1 _ b vb (List.nodup_finRange _) (List.mem_finRange b)]
      have hmap_eq : (List.finRange (3 * B)).map (fun h => (f h).count w) =
          (List.finRange (3 * B)).map (fun h =>
            if h = h0 then (if H.core.isInternalHalf U h0 then 1 else 2)
            else if h = H.core.mate h0 then (if H.core.isInternalHalf U h0 then 1 else 0)
            else 0) := List.map_congr_left (fun h _ => hfc h)
      rw [hmap_eq, hsum_pair _ _ _ _ hne_he]
      cases H.core.isInternalHalf U h0 <;> rfl
    · have hwf : H.incidentTerminals U w = false := by cases h : H.incidentTerminals U w <;> simp_all
      simp only [hwf, Bool.false_eq_true, ↓reduceIte]
      have hall0 : ∀ h ∈ List.finRange (3 * B), (f h).count w = 0 := by
        intro h _
        by_cases hU : U (vOf h) = true
        · have hnm : w ∉ H.edgeMarks h := fun hm =>
            hw ((H.mem_incidentTerminals_iff U w).mpr ⟨h, hU, hm⟩)
          have hc0 : (H.edgeMarks h).count w = 0 := by
            rw [list_count_eq_one_of_nodup (H.edgeMarks_nodup h)]; simp [hnm]
          dsimp only [f]
          split
          · exact hc0
          · split
            · rw [List.count_append, hc0]
            · rfl
        · have hUf : U (vOf h) = false := by cases hb : U (vOf h) <;> simp_all
          have hni : H.core.isInternalHalf U h = false := by unfold isInternalHalf; simp [hUf]
          have hnb : H.core.isBoundaryHalf U h = false := by unfold isBoundaryHalf; simp [hUf]
          simp [f, hni, hnb]
      have aux0 : ∀ l : List (Fin (3 * B)), (∀ h ∈ l, (f h).count w = 0) →
          (l.map (fun h => (f h).count w)).sum = 0 := by
        intro l hl; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, hl x (by simp), Nat.zero_add]
          exact ih (fun z hz => hl z (by simp [hz]))
      exact aux0 _ hall0
  have hL : (wires.map (fun w => pool.count w)).sum = 2 * subsetCard (H.incidentTerminals U) := by
    have hmap : wires.map (fun w => pool.count w) =
        wires.map (fun w => if H.incidentTerminals U w then 2 else 0) :=
      List.map_congr_left (fun w _ => hcount_w w)
    rw [hmap]
    unfold subsetCard
    have aux2 : ∀ l : List Wire,
        (l.map (fun w => if H.incidentTerminals U w then 2 else 0)).sum =
        2 * (l.filter (H.incidentTerminals U)).length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons]
        cases H.incidentTerminals U x <;> simp [ih] <;> omega
    exact aux2 wires
  have hR : pool.length = H.core.twiceInternalMarks U + 2 * H.core.boundaryMarks U := by
    unfold pool
    rw [length_flatMap]
    unfold twiceInternalMarks boundaryMarks
    have auxl : ∀ l : List (Fin (3 * B)),
        (l.map (fun h => (f h).length)).sum =
        ((l.filter (H.core.isInternalHalf U)).map H.core.marks).sum +
        2 * ((l.filter (H.core.isBoundaryHalf U)).map H.core.marks).sum := by
      intro l; induction l with
      | nil => simp
      | cons h tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, f]
        by_cases h1 : H.core.isInternalHalf U h = true
        · have h2 : H.core.isBoundaryHalf U h = false := by
            unfold isInternalHalf isBoundaryHalf at *
            simp only [Bool.and_eq_true] at h1; simp [h1.1, h1.2]
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons, H.edgeMarks_len h]
          dsimp only [f] at ih
          omega
        · by_cases h2 : H.core.isBoundaryHalf U h = true
          · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.length_append, H.edgeMarks_len h,
              List.map_cons, List.sum_cons]
            dsimp only [f] at ih
            omega
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_add]
            exact ih
    exact auxl (List.finRange (3 * B))
  have hsum_cnt := sum_count_wires pool
  have htw := H.core.twice_load_eq_internal_plus_boundary U
  omega

/-- Every `LabeledCore B` satisfies `TerminalCore.SatisfiesSmallClusterCuts` (yielding `load ≤ 3`,
    `edge_load_bound`, `walk2_load_bound`, and `23 ≤ B`). -/
theorem small_cluster_cuts {B : Nat} (H : LabeledCore B) : H.core.SatisfiesSmallClusterCuts := by
  intro U sz hsz1 hsz3 h2 h3
  have hcap := H.core.three_sz_eq_internal_plus_boundary U
  have hcard := H.incidentTerminals_card U
  have hfl := H.ordered_prefix_floor U H.core.marks (fun _ => Nat.le_refl _)
  change exactSizeFloor (subsetCard (H.incidentTerminals U)) ≤ H.core.boundaryCap U at hfl
  have hLle : subsetCard (H.incidentTerminals U) ≤ 14 := by
    have htm := H.core.twiceInternalMarks_le_twice_edges U
    have hbm : H.core.boundaryMarks U ≤ 2 * H.core.boundaryCap U := by
      unfold boundaryMarks boundaryCap
      have aux : ∀ l : List (Fin (3 * B)), (l.map H.core.marks).sum ≤ 2 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons h tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := H.core.marks_le_two h; omega
      exact aux _
    have htw := H.core.twice_load_eq_internal_plus_boundary U
    have hb5' : H.core.boundaryCap U ≤ 5 := by
      have hcases : sz = 1 ∨ sz = 2 ∨ sz = 3 := by omega
      rcases hcases with h1 | h2e | h3e
      · omega
      · have := h2 h2e; omega
      · have := h3 h3e; omega
    omega
  have hb5 : H.core.boundaryCap U ≤ 5 := by
    have hcases : ((List.finRange B).filter U).length = 1 ∨
                  ((List.finRange B).filter U).length = 2 ∨
                  ((List.finRange B).filter U).length = 3 := by omega
    rcases hcases with h1 | h2e | h3e
    · omega
    · have := h2 h2e; omega
    · have := h3 h3e; omega
  have hL_le_b : subsetCard (H.incidentTerminals U) ≤ H.core.boundaryCap U := by
    have he := entropyFloor_le_exactSizeFloor (subsetCard (H.incidentTerminals U))
    unfold entropyFloor at he
    omega
  omega

theorem core_ge_23 {B : Nat} (H : LabeledCore B) : 23 ≤ B :=
  H.core.core_vertices_ge_23 H.small_cluster_cuts

/-- Dropping the last terminal mark from a boundary half-edge `hb` (`marks hb ≥ 1`) strictly
    decrements the cut terminal count by `1` while keeping the same cut capacity `b(U)`. -/
theorem drop_one_boundary_mark {B : Nat} (H : LabeledCore B) (U : Fin B → Bool)
    (hb : Fin (3 * B)) (hbd : H.core.isBoundaryHalf U hb = true) (hpos : 1 ≤ H.core.marks hb) :
    let k : Fin (3 * B) → Nat := fun h => if h = hb then H.core.marks hb - 1 else H.core.marks h
    (∀ h, k h ≤ H.core.marks h) ∧
    subsetCard (H.cutTerminals U k) + 1 = subsetCard (H.incidentTerminals U) ∧
    BitsInside (H.incidentTerminals U) (H.cutTerminals U k) := by
  intro k
  have hk_le : ∀ h, k h ≤ H.core.marks h := fun h => by
    dsimp only [k]; by_cases hhb : h = hb
    · subst hhb; simp
    · simp [hhb]
  have hlen_hb : 1 ≤ (H.edgeMarks hb).length := by rw [H.edgeMarks_len hb]; exact hpos
  have hne_nil : H.edgeMarks hb ≠ [] := fun h => by rw [h] at hlen_hb; simp at hlen_hb
  -- Extract the exact dropped last element `wLast` of `H.edgeMarks hb`
  let l := H.edgeMarks hb
  have hl_eq : l = l.take (H.core.marks hb - 1) ++ [l.getLast hne_nil] := by
    have hlen : l.length = H.core.marks hb := H.edgeMarks_len hb
    have htake : ∀ (xs : List Wire) (hne : xs ≠ []), xs.take (xs.length - 1) ++ [xs.getLast hne] = xs := by
      intro xs; induction xs with
      | nil => intro hne; exact False.elim (hne rfl)
      | cons a tl ih =>
        intro hne
        cases tl with
        | nil => simp
        | cons b rest =>
          have hne' : (b :: rest) ≠ [] := by simp
          have hrec := ih hne'
          simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons, List.cons_append,
            List.getLast_cons hne'] at hrec ⊢
          rw [hrec]
    rw [← hlen]; exact (htake l hne_nil).symm
  let wLast := l.getLast hne_nil
  have hwLast_mem : wLast ∈ H.edgeMarks hb := by
    change wLast ∈ l; rw [hl_eq]; exact List.mem_append_right _ (by simp [wLast])
  have hwLast_not_take : wLast ∉ (H.edgeMarks hb).take (H.core.marks hb - 1) := by
    have hnd := H.edgeMarks_nodup hb
    change l.Nodup at hnd
    rw [hl_eq] at hnd
    have hdis := (List.nodup_append.mp hnd).2.2
    intro hmem
    exact hdis wLast hmem wLast (by simp [wLast]) rfl
  have hUhb : U (vOf hb) = true := (Bool.and_eq_true _ _).mp hbd |>.1
  have hUopp : U (H.core.oppV hb) = false := by
    have h := (Bool.and_eq_true _ _).mp hbd |>.2
    cases hx : U (H.core.oppV hb) <;> simp_all
  have hwLast_in_inc : H.incidentTerminals U wLast = true :=
    (H.mem_incidentTerminals_iff U wLast).mpr ⟨hb, hUhb, hwLast_mem⟩
  have hcut_eq : ∀ w : Wire, H.cutTerminals U k w = (if w = wLast then false else H.incidentTerminals U w) := by
    intro w
    by_cases hww : w = wLast
    · subst hww
      simp only [↓reduceIte]
      unfold cutTerminals
      cases hval : (List.finRange (3 * B)).any (fun h =>
          if H.core.isInternalHalf U h then decide (wLast ∈ H.edgeMarks h)
          else if H.core.isBoundaryHalf U h then decide (wLast ∈ (H.edgeMarks h).take (k h))
          else false)
      · rfl
      · exfalso
        rw [List.any_eq_true] at hval
        obtain ⟨h, _, hh⟩ := hval
        by_cases hhb : h = hb
        · subst hhb
          have hni : H.core.isInternalHalf U h = false := by unfold isInternalHalf; simp [hUopp]
          simp only [hni, Bool.false_eq_true, ↓reduceIte, hbd, k, decide_eq_true_eq] at hh
          exact hwLast_not_take hh
        · have hU_h : U (vOf h) = true ∧ wLast ∈ H.edgeMarks h := by
            unfold isInternalHalf isBoundaryHalf at hh
            cases h1 : U (vOf h) <;> cases h2 : U (H.core.oppV h) <;> simp [h1, h2] at hh
            · exact ⟨rfl, List.mem_of_mem_take hh⟩
            · exact ⟨rfl, hh⟩
          rcases H.edgeMarks_disjoint h hb wLast hU_h.2 hwLast_mem with heq | hm
          · exact hhb heq
          · rw [hm] at hU_h
            have : vOf (H.core.mate hb) = H.core.oppV hb := rfl
            rw [this, hUopp] at hU_h
            cases hU_h.1
    · simp only [hww, ↓reduceIte]
      have hiff : H.cutTerminals U k w = true ↔ H.incidentTerminals U w = true := by
        unfold incidentTerminals cutTerminals
        rw [List.any_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨h, hm, hh⟩
          refine ⟨h, hm, ?_⟩
          have htk : (H.edgeMarks h).take (H.core.marks h) = H.edgeMarks h := by
            rw [← H.edgeMarks_len h, List.take_length]
          rw [htk]
          split at hh
          · rename_i hi; simp [hi] at hh ⊢; exact hh
          · rename_i hi; split at hh
            · rename_i hbdh; simp [hi, hbdh] at hh ⊢; exact List.mem_of_mem_take hh
            · cases hh
        · rintro ⟨h, hm, hh⟩
          refine ⟨h, hm, ?_⟩
          have htk : (H.edgeMarks h).take (H.core.marks h) = H.edgeMarks h := by
            rw [← H.edgeMarks_len h, List.take_length]
          rw [htk] at hh
          by_cases hhb : h = hb
          · subst hhb
            have hni : H.core.isInternalHalf U h = false := by unfold isInternalHalf; simp [hUopp]
            simp only [hni, Bool.false_eq_true, ↓reduceIte, hbd, decide_eq_true_eq] at hh ⊢
            have hmem_t : w ∈ l.take (H.core.marks h - 1) := by
              change w ∈ l at hh; rw [hl_eq, List.mem_append] at hh
              rcases hh with h1 | h2
              · exact h1
              · simp at h2; exact False.elim (hww h2)
            simpa [k] using hmem_t
          · have hk_eq : k h = H.core.marks h := by simp [k, hhb]
            rw [hk_eq, htk]; exact hh
      cases hc : H.cutTerminals U k w <;> cases hi : H.incidentTerminals U w
      · rfl
      · exact False.elim (Bool.false_ne_true (hc ▸ (hiff.mpr hi)))
      · exact False.elim (Bool.false_ne_true (hi ▸ (hiff.mp hc)))
      · rfl
  refine ⟨hk_le, ?_, ?_⟩
  · unfold subsetCard
    have aux : ∀ xs : List Wire, xs.Nodup → wLast ∈ xs →
        (xs.filter (H.cutTerminals U k)).length + 1 = (xs.filter (H.incidentTerminals U)).length := by
      intro xs hxs hmem
      induction xs with
      | nil => cases hmem
      | cons a tl ih =>
        obtain ⟨ha, htl⟩ := List.nodup_cons.mp hxs
        rw [List.filter_cons, List.filter_cons, hcut_eq a]
        by_cases haw : a = wLast
        · subst haw
          have hrest : tl.filter (H.cutTerminals U k) = tl.filter (H.incidentTerminals U) := by
            apply List.filter_congr
            intro y hy
            have hyw : y ≠ wLast := fun e => ha (e ▸ hy)
            rw [hcut_eq y]; simp [hyw]
          simp [hwLast_in_inc, hrest]
        · have hmem' : wLast ∈ tl := by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact False.elim (haw rfl)
            · exact h
          have hrec := ih htl hmem'
          simp only [haw, ↓reduceIte]
          cases H.incidentTerminals U a <;> simp <;> omega
    exact aux wires (List.nodup_finRange 23) (List.mem_finRange wLast)
  · intro w hfalse
    rw [hcut_eq w]
    split <;> simp [hfalse]

/-- For ANY 4-vertex induced tree (`|U| = 4`, `twiceInternalEdges U = 6`, `b(U) = 6`),
    the octad case `L(U) = 8` is excluded via ordered boundary-prefix cutting + `heptad_not_subset_octad`,
    forcing `L(U) ≤ 7`, and `L(U) = 7` forces `Orth (incidentTerminals U)` (a Golay heptad!). -/
theorem four_induced_tree_heptad {B : Nat} (H : LabeledCore B) (U : Fin B → Bool)
    (hsz : ((List.finRange B).filter U).length = 4)
    (hint : H.core.twiceInternalEdges U = 6) :
    subsetCard (H.incidentTerminals U) ≤ 7 ∧
    (subsetCard (H.incidentTerminals U) = 7 → Orth (H.incidentTerminals U)) := by
  have h3 := H.core.three_sz_eq_internal_plus_boundary U
  rw [hsz, hint] at h3
  have hb6 : H.core.boundaryCap U = 6 := by omega
  have hcard := H.incidentTerminals_card U
  have hload_le : H.core.sumLoadU U ≤ 12 := by
    unfold sumLoadU
    have aux : ∀ l : List (Fin B), (l.map H.core.load).sum ≤ 3 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons v tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := H.core.load_le_three H.small_cluster_cuts v; omega
    have h := aux ((List.finRange B).filter U)
    rw [hsz] at h; exact h
  have hLle12 : subsetCard (H.incidentTerminals U) ≤ 12 := by omega
  have hfl := H.ordered_prefix_floor U H.core.marks (fun _ => Nat.le_refl _)
  change exactSizeFloor (subsetCard (H.incidentTerminals U)) ≤ H.core.boundaryCap U at hfl
  rw [hb6] at hfl
  have hLle8 : subsetCard (H.incidentTerminals U) ≤ 8 := by
    unfold exactSizeFloor at hfl
    dsimp only at hfl
    by_cases h6 : min (subsetCard (H.incidentTerminals U)) (23 - subsetCard (H.incidentTerminals U)) ≤ 6
    · omega
    · by_cases h8 : min (subsetCard (H.incidentTerminals U)) (23 - subsetCard (H.incidentTerminals U)) ≤ 8
      · omega
      · by_cases h9 : min (subsetCard (H.incidentTerminals U)) (23 - subsetCard (H.incidentTerminals U)) = 9
        · simp [h9] at hfl
        · simp [h6, h8, h9] at hfl
  have hnot8 : subsetCard (H.incidentTerminals U) ≠ 8 := by
    intro h8
    have hoct : dual (H.incidentTerminals U) :=
      H.ordered_prefix_card8 U H.core.marks (fun _ => Nat.le_refl _) h8 (by omega)
    have htm := H.core.twiceInternalMarks_le_twice_edges U
    have htw := H.core.twice_load_eq_internal_plus_boundary U
    have hbm_pos : 1 ≤ H.core.boundaryMarks U := by omega
    -- Find a boundary half-edge with `marks hb ≥ 1`
    have hex_hb : ∃ hb : Fin (3 * B), H.core.isBoundaryHalf U hb = true ∧ 1 ≤ H.core.marks hb := by
      unfold boundaryMarks at hbm_pos
      have aux : ∀ l : List (Fin (3 * B)), 1 ≤ (l.map H.core.marks).sum → ∃ hb ∈ l, 1 ≤ H.core.marks hb := by
        intro l hl; induction l with
        | nil => simp at hl
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons] at hl
          by_cases hx : 1 ≤ H.core.marks x
          · exact ⟨x, by simp, hx⟩
          · obtain ⟨y, hy, hmy⟩ := ih (by omega)
            exact ⟨y, by simp [hy], hmy⟩
      obtain ⟨hb, hbm, hpos⟩ := aux _ hbm_pos
      exact ⟨hb, (List.mem_filter.mp hbm).2, hpos⟩
    obtain ⟨hb, hbd, hpos⟩ := hex_hb
    obtain ⟨hk_le, hc_drop, hsub_drop⟩ := H.drop_one_boundary_mark U hb hbd hpos
    let k : Fin (3 * B) → Nat := fun h => if h = hb then H.core.marks hb - 1 else H.core.marks h
    have hc7 : subsetCard (H.cutTerminals U k) = 7 := by
      have hc_drop' : subsetCard (H.cutTerminals U k) + 1 = subsetCard (H.incidentTerminals U) := hc_drop
      omega
    have hhep : Orth (H.cutTerminals U k) := H.ordered_prefix_card7 U k hk_le hc7 (by omega)
    exact heptad_not_subset_octad hhep hc7 hoct h8 hsub_drop
  refine ⟨by omega, fun h7 => H.ordered_prefix_card7 U H.core.marks (fun _ => Nat.le_refl _) h7 (by omega)⟩

/-! ## Section 3: Locally Injective 4-Vertex Tree Bound & Heptad Uniqueness Lemmas (1.2, 1.3, 1.4) -/

theorem sum_marks_sub_list_le {B : Nat} (H : TerminalCore B)
    {S L : List (Fin (3 * B))} (hSnd : S.Nodup) (hLnd : L.Nodup) (hsub : ∀ x ∈ S, x ∈ L) :
    (L.map H.marks).sum + 2 * S.length ≤ (S.map H.marks).sum + 2 * L.length := by
  induction S generalizing L with
  | nil =>
    simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    have aux : ∀ M : List (Fin (3 * B)), (M.map H.marks).sum ≤ 2 * M.length := by
      intro M; induction M with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := H.marks_le_two x; omega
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

/-- Any vertex incident to a self-loop has `load v ≤ 2` and loop mark `≤ 1` (and external mark + loop mark `≤ 1`). -/
theorem loop_load_le_two {B : Nat} (H : LabeledCore B) {h : Fin (3 * B)} (hloop : H.core.oppV h = vOf h) :
    H.core.load (vOf h) ≤ 2 ∧ H.core.marks h ≤ 1 := by
  have he := H.core.edge_load_bound H.small_cluster_cuts h
  rw [hloop] at he
  -- The two half-edges `h` and `mate h` are distinct half-edges at `vOf h`, so `2 * marks h ≤ load (vOf h)`!
  have h2m : 2 * H.core.marks h ≤ H.core.load (vOf h) := by
    let v := vOf h
    have hne : h ≠ H.core.mate h := (H.core.mate_ne h).symm
    have hv1 : h.val / 3 = v.val := rfl
    have hv2 : (H.core.mate h).val / 3 = v.val := congrArg Fin.val hloop
    have hm_eq : H.core.marks (H.core.mate h) = H.core.marks h := H.core.marks_symm h
    unfold load
    have hslot : ∀ x : Fin (3 * B), x.val / 3 = v.val →
        x = heOf v ⟨0, by decide⟩ ∨ x = heOf v ⟨1, by decide⟩ ∨ x = heOf v ⟨2, by decide⟩ := by
      intro x hx
      have hmod : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exact Or.inl (Fin.ext (by change x.val = 3 * v.val + 0; omega))
      · exact Or.inr (Or.inl (Fin.ext (by change x.val = 3 * v.val + 1; omega)))
      · exact Or.inr (Or.inr (Fin.ext (by change x.val = 3 * v.val + 2; omega)))
    rcases hslot h hv1 with hh | hh | hh <;> rcases hslot (H.core.mate h) hv2 with hm | hm | hm
    · exact False.elim (hne (hh.trans hm.symm))
    · rw [hm, hh] at hm_eq; rw [hh]; simp only [vOf_heOf]; omega
    · rw [hm, hh] at hm_eq; rw [hh]; simp only [vOf_heOf]; omega
    · rw [hm, hh] at hm_eq; rw [hh]; simp only [vOf_heOf]; omega
    · exact False.elim (hne (hh.trans hm.symm))
    · rw [hm, hh] at hm_eq; rw [hh]; simp only [vOf_heOf]; omega
    · rw [hm, hh] at hm_eq; rw [hh]; simp only [vOf_heOf]; omega
    · rw [hm, hh] at hm_eq; rw [hh]; simp only [vOf_heOf]; omega
    · exact False.elim (hne (hh.trans hm.symm))
  have hl3 := H.core.load_le_three H.small_cluster_cuts (vOf h)
  omega

/-- Unified helper for ANY 4-vertex locally injective tree (`4` vertices `v0, v1, v2, v3` and `3` traversed
    half-edges `e0, e1, e2` where every traversed edge has both endpoints in `{v0, v1, v2, v3}`, AND
    whenever `dedupList [v0, v1, v2, v3]` has size `≥ 3` all `6` half-edges `e0, mate e0, e1, mate e1, e2, mate e2`
    are pairwise distinct, AND at least two distinct half-edges `e0 ≠ e1` share the same start vertex in `{v0,v1,v2,v3}`). -/
private theorem four_tree_unified {B : Nat} (H : LabeledCore B)
    (v0 v1 v2 v3 : Fin B) (e0 e1 e2 : Fin (3 * B))
    (hvs_cov : ∀ x ∈ ([v0, v1, v2, v3] : List (Fin B)),
      x = vOf e0 ∨ x = H.core.oppV e0 ∨ x = vOf e1 ∨ x = H.core.oppV e1 ∨ x = vOf e2 ∨ x = H.core.oppV e2)
    (he0_in : vOf e0 ∈ ([v0, v1, v2, v3] : List (Fin B)) ∧ H.core.oppV e0 ∈ ([v0, v1, v2, v3] : List (Fin B)))
    (he1_in : vOf e1 ∈ ([v0, v1, v2, v3] : List (Fin B)) ∧ H.core.oppV e1 ∈ ([v0, v1, v2, v3] : List (Fin B)))
    (he2_in : vOf e2 ∈ ([v0, v1, v2, v3] : List (Fin B)) ∧ H.core.oppV e2 ∈ ([v0, v1, v2, v3] : List (Fin B)))
    (he01_same : vOf e0 = vOf e1) (he01_ne : e0 ≠ e1)
    (h6nd_of_ge3 : 3 ≤ (dedupList [v0, v1, v2, v3]).length →
      ([e0, H.core.mate e0, e1, H.core.mate e1, e2, H.core.mate e2] : List (Fin (3 * B))).Nodup) :
    H.core.load v0 + H.core.load v1 + H.core.load v2 + H.core.load v3 ≤
      H.core.marks e0 + H.core.marks e1 + H.core.marks e2 + 7 ∧
    (H.core.marks e0 + H.core.marks e1 + H.core.marks e2 + 7 ≤
        H.core.load v0 + H.core.load v1 + H.core.load v2 + H.core.load v3 →
      ([v0, v1, v2, v3] : List (Fin B)).Nodup ∧
      H.core.twiceInternalEdges (memBool [v0, v1, v2, v3]) = 6 ∧
      subsetCard (H.incidentTerminals (memBool [v0, v1, v2, v3])) = 7 ∧
      Orth (H.incidentTerminals (memBool [v0, v1, v2, v3]))) := by
  let vs : List (Fin B) := [v0, v1, v2, v3]
  let Ulist := dedupList vs
  let U := memBool Ulist
  have hUnd : Ulist.Nodup := nodup_dedupList vs
  have hUsz : ((List.finRange B).filter U).length = Ulist.length := filter_memBool_len hUnd
  have hUsum : H.core.sumLoadU U = (Ulist.map H.core.load).sum := filter_memBool_sum hUnd H.core.load
  have hUlen_le4 : Ulist.length ≤ 4 := by
    have := nodup_subset_len_le hUnd (fun x hx => (mem_dedupList x vs).mp hx)
    simpa [vs] using this
  have hUlen_pos : 1 ≤ Ulist.length := by
    have hv0 : v0 ∈ Ulist := (mem_dedupList v0 vs).mpr (by simp [vs])
    exact List.length_pos_of_mem hv0
  have hisInt : ∀ e ∈ ([e0, H.core.mate e0, e1, H.core.mate e1, e2, H.core.mate e2] : List (Fin (3 * B))),
      H.core.isInternalHalf U e = true := by
    intro e he
    have hm : ∀ x, x ∈ vs → U x = true := fun x hx => decide_eq_true ((mem_dedupList x vs).mpr hx)
    unfold isInternalHalf
    rcases List.mem_cons.mp he with rfl | he
    · simp [hm _ he0_in.1, hm _ he0_in.2]
    · rcases List.mem_cons.mp he with rfl | he
      · change (U (H.core.oppV e0) && U (vOf (H.core.mate (H.core.mate e0)))) = true
        rw [H.core.mate_inv]; simp [hm _ he0_in.1, hm _ he0_in.2]
      · rcases List.mem_cons.mp he with rfl | he
        · simp [hm _ he1_in.1, hm _ he1_in.2]
        · rcases List.mem_cons.mp he with rfl | he
          · change (U (H.core.oppV e1) && U (vOf (H.core.mate (H.core.mate e1)))) = true
            rw [H.core.mate_inv]; simp [hm _ he1_in.1, hm _ he1_in.2]
          · rcases List.mem_cons.mp he with rfl | he
            · simp [hm _ he2_in.1, hm _ he2_in.2]
            · rcases List.mem_cons.mp he with rfl | he
              · change (U (H.core.oppV e2) && U (vOf (H.core.mate (H.core.mate e2)))) = true
                rw [H.core.mate_inv]; simp [hm _ he2_in.1, hm _ he2_in.2]
              · cases he
  have hcases : Ulist.length = 4 ∨ Ulist.length = 3 ∨ Ulist.length = 2 ∨ Ulist.length = 1 := by omega
  rcases hcases with h4 | h3 | h2 | h1
  · -- Case 1: 4 distinct vertices (`vs.Nodup`)
    have hvs_nd : vs.Nodup := by
      have hlen_eq : Ulist.length = vs.length := by simpa [vs] using h4
      have aux_nd : ∀ l : List (Fin B), (dedupList l).length = l.length → l.Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a tl ih =>
          intro hl
          simp only [dedupList] at hl
          by_cases ha : a ∈ dedupList tl
          · simp only [ha, ↓reduceIte] at hl
            have hle := nodup_subset_len_le (nodup_dedupList tl) (fun x hx => (mem_dedupList x tl).mp hx)
            simp only [List.length_cons] at hl; omega
          · simp only [ha, ↓reduceIte, List.length_cons] at hl
            exact List.nodup_cons.mpr ⟨fun h => ha ((mem_dedupList a tl).mpr h), ih (by omega)⟩
      exact aux_nd vs hlen_eq
    have hUeq : U = memBool vs := by
      funext x; unfold U memBool; simp [Ulist, mem_dedupList]
    have h6nd := h6nd_of_ge3 (by change 3 ≤ Ulist.length; omega)
    have h6sub : ∀ x ∈ ([e0, H.core.mate e0, e1, H.core.mate e1, e2, H.core.mate e2] : List (Fin (3 * B))),
        x ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U) := fun x hx =>
      List.mem_filter.mpr ⟨List.mem_finRange x, hisInt x hx⟩
    have hge6 : 6 ≤ H.core.twiceInternalEdges U := by
      unfold twiceInternalEdges; simpa using nodup_subset_len_le h6nd h6sub
    have hbd := sum_marks_sub_list_le H.core h6nd ((List.nodup_finRange _).filter _) h6sub
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hbd
    change H.core.twiceInternalMarks U + 12 ≤
      (H.core.marks e0 + (H.core.marks (H.core.mate e0) + (H.core.marks e1 +
        (H.core.marks (H.core.mate e1) + (H.core.marks e2 + (H.core.marks (H.core.mate e2) + 0)))))) +
      2 * H.core.twiceInternalEdges U at hbd
    rw [H.core.marks_symm e0, H.core.marks_symm e1, H.core.marks_symm e2] at hbd
    have hsum4 : H.core.sumLoadU U = H.core.load v0 + H.core.load v1 + H.core.load v2 + H.core.load v3 := by
      rw [hUeq]; unfold sumLoadU; rw [filter_memBool_sum hvs_nd H.core.load]; simp [vs, Nat.add_assoc]
    have h3eq := H.core.three_sz_eq_internal_plus_boundary U
    rw [hUsz, h4] at h3eq
    have hcard := H.incidentTerminals_card U
    by_cases heq6 : H.core.twiceInternalEdges U = 6
    · have h4tree := H.four_induced_tree_heptad U (by rw [hUsz, h4]) heq6
      have htm_eq : H.core.twiceInternalMarks U = 2 * (H.core.marks e0 + H.core.marks e1 + H.core.marks e2) := by
        -- Since `6 = twiceInternalEdges U`, the 6 half-edges ARE ALL internal half-edges of `U`!
        have hlen_eq : ((List.finRange (3 * B)).filter (H.core.isInternalHalf U)).length = 6 := heq6
        have hsum_eq : ∀ (A C : List (Fin (3 * B))), A.Nodup → C.Nodup → (∀ x ∈ A, x ∈ C) →
            A.length = C.length → (A.map H.core.marks).sum = (C.map H.core.marks).sum := by
          intro A C hA hC hsub hle
          have hiff : ∀ x, x ∈ A ↔ x ∈ C := fun x => ⟨hsub x, fun hxC => by
            apply Classical.byContradiction
            intro hxA
            have hnd' : (x :: A).Nodup := List.nodup_cons.mpr ⟨hxA, hA⟩
            have hsub' : ∀ y ∈ x :: A, y ∈ C := by
              intro y hy; rcases List.mem_cons.mp hy with rfl | h'
              · exact hxC
              · exact hsub y h'
            have := nodup_subset_len_le hnd' hsub'
            simp at this; omega⟩
          clear hsub hle
          induction A generalizing C with
          | nil =>
            cases C with
            | nil => rfl
            | cons c _ => exact False.elim (List.not_mem_nil ((hiff c).mpr (by simp)))
          | cons a as ih =>
            obtain ⟨ha, has⟩ := List.nodup_cons.mp hA
            have haC : a ∈ C := (hiff a).mp (by simp)
            have hCer : ((C.erase a).map H.core.marks).sum + H.core.marks a = (C.map H.core.marks).sum := by
              clear ih has hiff
              induction C with
              | nil => cases haC
              | cons x xs ihl =>
                by_cases hxa : x = a
                · subst hxa; simp [List.erase_cons_head, Nat.add_comm]
                · have hxmem : a ∈ xs := by
                    rcases List.mem_cons.mp haC with h | h
                    · exact False.elim (hxa h.symm)
                    · exact h
                  have hbeq : (x == a) = false := beq_false_of_ne hxa
                  rw [List.erase_cons, hbeq]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
                  have := ihl (List.nodup_cons.mp hC).2 hxmem
                  omega
            have hrec := ih (C.erase a) has (hC.erase a) (fun y => by
              constructor
              · intro hy
                have hya : y ≠ a := fun e => by subst e; exact ha hy
                exact (List.mem_erase_of_ne hya).mpr ((hiff y).mp (by simp [hy]))
              · intro hy
                have hya : y ≠ a := fun e => by subst e; exact not_mem_erase_self_of_nodup hC hy
                rcases List.mem_cons.mp ((hiff y).mpr (List.mem_of_mem_erase hy)) with rfl | hyas
                · exact False.elim (hya rfl)
                · exact hyas)
            simp only [List.map_cons, List.sum_cons]; omega
        have heq_m := hsum_eq _ _ h6nd ((List.nodup_finRange _).filter _) h6sub (by simp [hlen_eq])
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at heq_m
        rw [H.core.marks_symm e0, H.core.marks_symm e1, H.core.marks_symm e2] at heq_m
        change _ = H.core.twiceInternalMarks U at heq_m
        omega
      refine ⟨by omega, fun hge7 => ?_⟩
      have hL7 : subsetCard (H.incidentTerminals U) = 7 := by omega
      rw [hUeq] at heq6 hL7 h4tree
      exact ⟨hvs_nd, heq6, hL7, h4tree.2 hL7⟩
    · -- Extra internal edge (`twiceInternalEdges U ≥ 7`, hence `b(U) ≤ 5` and since even, `≥ 8` / `b(U) ≤ 4`!)
      -- Even without parity: `twiceInternalEdges U ≥ 7` gives `b(U) ≤ 5` AND `L(U) ≤ b(U)`!
      have hge7 : 7 ≤ H.core.twiceInternalEdges U := by omega
      have hb5 : H.core.boundaryCap U ≤ 5 := by omega
      have hfl := H.ordered_prefix_floor U H.core.marks (fun _ => Nat.le_refl _)
      change exactSizeFloor (subsetCard (H.incidentTerminals U)) ≤ H.core.boundaryCap U at hfl
      have hload_le : H.core.sumLoadU U ≤ 12 := by
        have a := H.core.load_le_three H.small_cluster_cuts v0
        have b := H.core.load_le_three H.small_cluster_cuts v1
        have c := H.core.load_le_three H.small_cluster_cuts v2
        have d := H.core.load_le_three H.small_cluster_cuts v3
        omega
      have hLle_b : subsetCard (H.incidentTerminals U) ≤ H.core.boundaryCap U := by
        have he := entropyFloor_le_exactSizeFloor (subsetCard (H.incidentTerminals U))
        unfold entropyFloor at he; omega
      have hW6 : H.core.load v0 + H.core.load v1 + H.core.load v2 + H.core.load v3 ≤
          H.core.marks e0 + H.core.marks e1 + H.core.marks e2 + 6 := by omega
      exact ⟨by omega, fun h => by omega⟩
  · -- Case 2: 3 distinct vertices (`Ulist.length = 3`) -> `W ≤ 6`!
    have h6nd := h6nd_of_ge3 (by change 3 ≤ Ulist.length; omega)
    have h6sub : ∀ x ∈ ([e0, H.core.mate e0, e1, H.core.mate e1, e2, H.core.mate e2] : List (Fin (3 * B))),
        x ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U) := fun x hx =>
      List.mem_filter.mpr ⟨List.mem_finRange x, hisInt x hx⟩
    have hge6 : 6 ≤ H.core.twiceInternalEdges U := by
      unfold twiceInternalEdges; simpa using nodup_subset_len_le h6nd h6sub
    have hbd := sum_marks_sub_list_le H.core h6nd ((List.nodup_finRange _).filter _) h6sub
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hbd
    change H.core.twiceInternalMarks U + 12 ≤
      (H.core.marks e0 + (H.core.marks (H.core.mate e0) + (H.core.marks e1 +
        (H.core.marks (H.core.mate e1) + (H.core.marks e2 + (H.core.marks (H.core.mate e2) + 0)))))) +
      2 * H.core.twiceInternalEdges U at hbd
    rw [H.core.marks_symm e0, H.core.marks_symm e1, H.core.marks_symm e2] at hbd
    have hcut := H.small_cluster_cuts U (by omega) (by omega) (by omega) (fun _ => by omega)
    have h3eq := H.core.three_sz_eq_internal_plus_boundary U
    rw [hUsz, h3] at h3eq
    -- `sum_vs ≤ sumLoadU U + 3` because `vs` has 4 elements and `dedupList vs` has 3 elements (1 repeat ≤ 3)!
    have hrep3 : H.core.load v0 + H.core.load v1 + H.core.load v2 + H.core.load v3 ≤ H.core.sumLoadU U + 3 := by
      rw [hUsum]
      have hmax3 : ∀ x : Fin B, H.core.load x ≤ 3 := H.core.load_le_three H.small_cluster_cuts
      have aux : ∀ l : List (Fin B),
          (l.map H.core.load).sum ≤ ((dedupList l).map H.core.load).sum + 3 * (l.length - (dedupList l).length) := by
        intro l; induction l with
        | nil => simp [dedupList]
        | cons a tl ih =>
          simp only [dedupList, List.map_cons, List.sum_cons, List.length_cons]
          have hle := nodup_subset_len_le (nodup_dedupList tl) (fun x hx => (mem_dedupList x tl).mp hx)
          by_cases ha : a ∈ dedupList tl
          · simp only [ha, ↓reduceIte]
            have := hmax3 a; omega
          · simp only [ha, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons]
            omega
      have h4r := aux vs
      simp only [vs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at h4r
      change H.core.load v0 + (H.core.load v1 + (H.core.load v2 + (H.core.load v3 + 0))) ≤
        (Ulist.map H.core.load).sum + 3 * (4 - Ulist.length) at h4r
      omega
    have hW6 : H.core.load v0 + H.core.load v1 + H.core.load v2 + H.core.load v3 ≤
        H.core.marks e0 + H.core.marks e1 + H.core.marks e2 + 6 := by omega
    exact ⟨by omega, fun h => by omega⟩
  · -- Case 3: 2 distinct vertices (`Ulist.length = 2`) -> `W ≤ 6`!
    -- Since `e0 ≠ e1` have `vOf e0 = vOf e1 ∈ U` and both are internal to `U`, check `twiceInternalEdges U`:
    -- Also `B ≥ 23 > 2`, so `∃ z, U z = false`, hence `1 ≤ boundaryCap U` (`twiceInternalEdges U ≤ 5`)!
    have hex_out : ∃ z : Fin B, U z = false := by
      have hB23 := H.core_ge_23
      apply Classical.byContradiction
      intro hall
      have hallT : ∀ z : Fin B, U z = true := fun z => by
        cases hz : U z
        · exact False.elim (hall ⟨z, hz⟩)
        · rfl
      have hf : (List.finRange B).filter U = List.finRange B := List.filter_eq_self.mpr (fun z _ => hallT z)
      rw [hf, List.length_finRange] at hUsz
      omega
    have hex_in : ∃ u : Fin B, U u = true := ⟨v0, decide_eq_true ((mem_dedupList v0 vs).mpr (by simp [vs]))⟩
    have hb_pos : 1 ≤ H.core.boundaryCap U := H.connected U hex_in hex_out
    have h3eq := H.core.three_sz_eq_internal_plus_boundary U
    rw [hUsz, h2] at h3eq
    -- Every `z ∈ Ulist` has `load z ≤ 2` (if `z` has a loop, `loop_load_le_two`; else all 3 half-edges of `z`
    -- belong to distinct edges incident to `U`, wait: even simpler, if `4 ≤ twiceInternalEdges U` then `b(U) ≤ 2`!)
    -- Show `4 ≤ twiceInternalEdges U`? Wait: could `mate e0 = e1` (a single self-loop at `vOf e0`) AND
    -- `e2` is a link between `x` and `y`? Then `{e0, e1, e2, mate e2}` are STILL 4 distinct internal half-edges!
    have h4int : ∃ hA hB : Fin (3 * B),
        ([hA, H.core.mate hA, hB, H.core.mate hB] : List (Fin (3 * B))).Nodup ∧
        (∀ x ∈ ([hA, H.core.mate hA, hB, H.core.mate hB] : List (Fin (3 * B))), H.core.isInternalHalf U x = true) ∧
        H.core.marks hA + H.core.marks hB ≤ H.core.marks e0 + H.core.marks e1 + H.core.marks e2 := by
      by_cases h01m : H.core.mate e0 = e1
      · -- `e0, e1` is a self-loop at `vOf e0`! Then since `Ulist` has 2 vertices, `e2` must touch the other vertex
        -- OR `e2` is distinct from `e0, e1` (`{e0, e1, e2, mate e2}` has size 4 if `e2 ≠ e0 ∧ e2 ≠ e1`,
        -- wait: if `e2 ∈ {e0, e1}` then all 3 edges stay inside `{vOf e0}`, impossible since `e0, e1, e2` touch `2` vertices?
        -- WAIT: in `four_tree_unified` we only know `v0, v1, v2, v3` has 2 distinct vertices! If `e2 ∈ {e0, e1}`,
        -- then `vOf e2 = oppV e2 = vOf e0`, so the 4 vertices would only be `1` vertex unless one of `v0..v3` wasn't an endpoint —
        -- let's just check `e2 ≠ e0 ∧ e2 ≠ e1` OR directly handle `e2 = e0 ∨ e2 = e1`!)
        by_cases he2_in01 : e2 = e0 ∨ e2 = e1
        · exfalso
          have ho0 : H.core.oppV e0 = vOf e0 := by unfold oppV; rw [h01m, ← he01_same]
          have ho1 : H.core.oppV e1 = vOf e0 := by unfold oppV; rw [← h01m, H.core.mate_inv]
          have hall_eq : ∀ x ∈ Ulist, x ∈ ([vOf e0] : List (Fin B)) := by
            intro x hx
            have hxvs : x ∈ vs := (mem_dedupList x vs).mp hx
            have hcov := hvs_cov x hxvs
            rcases he2_in01 with rfl | rfl <;>
              rcases hcov with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [ho0, ho1, he01_same]
          have hle1 := nodup_subset_len_le hUnd hall_eq
          simp at hle1; omega
        · have he2_0 : e2 ≠ e0 := fun h => he2_in01 (Or.inl h)
          have he2_1 : e2 ≠ e1 := fun h => he2_in01 (Or.inr h)
          refine ⟨e0, e2, ?_, ?_, by omega⟩
          · have h1 : e0 ≠ H.core.mate e0 := (H.core.mate_ne e0).symm
            have h2 : H.core.mate e0 ≠ e2 := fun h => he2_1 (h.symm.trans h01m)
            have h3 : e0 ≠ H.core.mate e2 := fun h => he2_1 (by rw [← h01m, h, H.core.mate_inv])
            have h4 : H.core.mate e0 ≠ H.core.mate e2 := fun h => he2_0 (by rw [← H.core.mate_inv e0, h, H.core.mate_inv])
            have h5 : e2 ≠ H.core.mate e2 := (H.core.mate_ne e2).symm
            simp [h1, Ne.symm he2_0, h3, h2, h4, h5]
          · intro x hx
            rcases List.mem_cons.mp hx with h | hx
            · rw [h]; exact hisInt e0 (by simp)
            · rcases List.mem_cons.mp hx with h | hx
              · rw [h]; exact hisInt (H.core.mate e0) (by simp)
              · rcases List.mem_cons.mp hx with h | hx
                · rw [h]; exact hisInt e2 (by simp)
                · rcases List.mem_cons.mp hx with h | hx
                  · rw [h]; exact hisInt (H.core.mate e2) (by simp)
                  · cases hx
      · refine ⟨e0, e1, ?_, ?_, by omega⟩
        · have h1 : e0 ≠ H.core.mate e0 := (H.core.mate_ne e0).symm
          have h2 : e0 ≠ H.core.mate e1 := fun h => h01m (by rw [h, H.core.mate_inv])
          have h3 : H.core.mate e0 ≠ H.core.mate e1 := fun h => he01_ne (by rw [← H.core.mate_inv e0, h, H.core.mate_inv])
          have h4 : e1 ≠ H.core.mate e1 := (H.core.mate_ne e1).symm
          simp [h1, he01_ne, h2, h01m, h3, h4]
        · intro x hx
          rcases List.mem_cons.mp hx with h | hx
          · rw [h]; exact hisInt e0 (by simp)
          · rcases List.mem_cons.mp hx with h | hx
            · rw [h]; exact hisInt (H.core.mate e0) (by simp)
            · rcases List.mem_cons.mp hx with h | hx
              · rw [h]; exact hisInt e1 (by simp)
              · rcases List.mem_cons.mp hx with h | hx
                · rw [h]; exact hisInt (H.core.mate e1) (by simp)
                · cases hx
    obtain ⟨hA, hB, h4nd, h4in, h4m⟩ := h4int
    have h4sub : ∀ x ∈ ([hA, H.core.mate hA, hB, H.core.mate hB] : List (Fin (3 * B))),
        x ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U) := fun x hx =>
      List.mem_filter.mpr ⟨List.mem_finRange x, h4in x hx⟩
    have hge4 : 4 ≤ H.core.twiceInternalEdges U := by
      unfold twiceInternalEdges; simpa using nodup_subset_len_le h4nd h4sub
    have hbd := sum_marks_sub_list_le H.core h4nd ((List.nodup_finRange _).filter _) h4sub
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hbd
    change H.core.twiceInternalMarks U + 8 ≤
      (H.core.marks hA + (H.core.marks (H.core.mate hA) + (H.core.marks hB + (H.core.marks (H.core.mate hB) + 0)))) +
      2 * H.core.twiceInternalEdges U at hbd
    rw [H.core.marks_symm hA, H.core.marks_symm hB] at hbd
    have hcut := H.small_cluster_cuts U (by omega) (by omega) (fun _ => by omega) (by omega)
    have hL2 : subsetCard (H.incidentTerminals U) ≤ 2 := by
      have hcard := H.incidentTerminals_card U; omega
    -- Prove every `z ∈ Ulist` has `load z ≤ 2`!
    have hload2 : ∀ z ∈ Ulist, H.core.load z ≤ 2 := by
      intro z hz
      -- Either `z` has a self-loop (`loop_load_le_two`), OR all 3 half-edges of `z` are distinct edges incident to `U`,
      -- so `load z ≤ L(U) ≤ 2`!
      by_cases hlp : H.core.oppV (heOf z ⟨0, by decide⟩) = z ∨
                     H.core.oppV (heOf z ⟨1, by decide⟩) = z ∨
                     H.core.oppV (heOf z ⟨2, by decide⟩) = z
      · rcases hlp with h | h | h
        · have := H.loop_load_le_two (h := heOf z ⟨0, by decide⟩) (by rw [vOf_heOf]; exact h)
          rw [vOf_heOf] at this; exact this.1
        · have := H.loop_load_le_two (h := heOf z ⟨1, by decide⟩) (by rw [vOf_heOf]; exact h)
          rw [vOf_heOf] at this; exact this.1
        · have := H.loop_load_le_two (h := heOf z ⟨2, by decide⟩) (by rw [vOf_heOf]; exact h)
          rw [vOf_heOf] at this; exact this.1
      · -- No self-loop at `z` -> the 3 lists `edgeMarks (heOf z 0/1/2)` are pairwise disjoint subsets of `incidentTerminals U`!
        have hn0 : H.core.oppV (heOf z ⟨0, by decide⟩) ≠ z := fun h => hlp (Or.inl h)
        have hn1 : H.core.oppV (heOf z ⟨1, by decide⟩) ≠ z := fun h => hlp (Or.inr (Or.inl h))
        have hn2 : H.core.oppV (heOf z ⟨2, by decide⟩) ≠ z := fun h => hlp (Or.inr (Or.inr h))
        let m0 := H.edgeMarks (heOf z ⟨0, by decide⟩)
        let m1 := H.edgeMarks (heOf z ⟨1, by decide⟩)
        let m2 := H.edgeMarks (heOf z ⟨2, by decide⟩)
        let allz := m0 ++ m1 ++ m2
        have hnd_allz : allz.Nodup := by
          have hdisj : ∀ (i j : Fin 3), i ≠ j → H.core.oppV (heOf z i) ≠ z →
              ∀ w, w ∈ H.edgeMarks (heOf z i) → w ∉ H.edgeMarks (heOf z j) := by
            intro i j hij hni w hwi hwj
            rcases H.edgeMarks_disjoint _ _ w hwi hwj with e | e
            · have hv := congrArg Fin.val e; change 3 * z.val + i.val = 3 * z.val + j.val at hv
              exact hij (Fin.ext (by omega))
            · have : vOf (heOf z i) = vOf (H.core.mate (heOf z j)) := congrArg vOf e
              rw [vOf_heOf] at this
              have hrev : H.core.oppV (heOf z i) = z := by
                unfold oppV; rw [e, H.core.mate_inv, vOf_heOf]
              exact hni hrev
          have h01 : (m0 ++ m1).Nodup := List.nodup_append.mpr
            ⟨H.edgeMarks_nodup _, H.edgeMarks_nodup _, fun a ha b hb e => by
              subst e; exact hdisj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) hn0 a ha hb⟩
          exact List.nodup_append.mpr ⟨h01, H.edgeMarks_nodup _, fun a ha b hb e => by
            subst e
            rcases List.mem_append.mp ha with ha0 | ha1
            · exact hdisj ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) hn0 a ha0 hb
            · exact hdisj ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) hn1 a ha1 hb⟩
        have hUz : U z = true := decide_eq_true hz
        have hsub_w : ∀ w ∈ allz, w ∈ wires.filter (H.incidentTerminals U) := by
          intro w hw
          rw [List.mem_filter]; refine ⟨List.mem_finRange w, ?_⟩
          rw [H.mem_incidentTerminals_iff]
          rcases List.mem_append.mp hw with h01 | h2m
          · rcases List.mem_append.mp h01 with h0m | h1m
            · exact ⟨heOf z ⟨0, by decide⟩, by rw [vOf_heOf]; exact hUz, h0m⟩
            · exact ⟨heOf z ⟨1, by decide⟩, by rw [vOf_heOf]; exact hUz, h1m⟩
          · exact ⟨heOf z ⟨2, by decide⟩, by rw [vOf_heOf]; exact hUz, h2m⟩
        have hle_c := nodup_subset_len_le hnd_allz hsub_w
        have hall_len : allz.length = H.core.load z := by
          simp [allz, m0, m1, m2, List.length_append, H.edgeMarks_len, load, Nat.add_assoc]
        change allz.length ≤ subsetCard (H.incidentTerminals U) at hle_c
        omega
    -- Now `sum_vs ≤ sumLoadU U + 2 * 2 = sumLoadU U + 4`, and `sumLoadU U ≤ marks hA + marks hB + 2`!
    have hrep4 : H.core.load v0 + H.core.load v1 + H.core.load v2 + H.core.load v3 ≤ H.core.sumLoadU U + 4 := by
      rw [hUsum]
      have aux : ∀ l : List (Fin B), (∀ x ∈ l, x ∈ Ulist) →
          (l.map H.core.load).sum ≤ ((dedupList l).map H.core.load).sum + 2 * (l.length - (dedupList l).length) := by
        intro l hl; induction l with
        | nil => simp [dedupList]
        | cons a tl ih =>
          simp only [dedupList, List.map_cons, List.sum_cons, List.length_cons]
          have hle := nodup_subset_len_le (nodup_dedupList tl) (fun x hx => (mem_dedupList x tl).mp hx)
          have hrec := ih (fun x hx => hl x (by simp [hx]))
          by_cases ha : a ∈ dedupList tl
          · simp only [ha, ↓reduceIte]
            have := hload2 a (hl a (by simp)); omega
          · simp only [ha, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons]
            omega
      have h4r := aux vs (fun x hx => (mem_dedupList x vs).mpr hx)
      simp only [vs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at h4r
      change H.core.load v0 + (H.core.load v1 + (H.core.load v2 + (H.core.load v3 + 0))) ≤
        (Ulist.map H.core.load).sum + 2 * (4 - Ulist.length) at h4r
      omega
    have hW6 : H.core.load v0 + H.core.load v1 + H.core.load v2 + H.core.load v3 ≤
        H.core.marks e0 + H.core.marks e1 + H.core.marks e2 + 6 := by omega
    exact ⟨by omega, fun h => by omega⟩
  · -- Case 4: 1 distinct vertex (`v0 = v1 = v2 = v3`) -> `W ≤ 5`!
    have halleq : v1 = v0 ∧ v2 = v0 ∧ v3 = v0 := by
      have hm : ∀ x ∈ vs, x = v0 := fun x hx => by
        have hxU : x ∈ Ulist := (mem_dedupList x vs).mpr hx
        have hv0U : v0 ∈ Ulist := (mem_dedupList v0 vs).mpr (by simp [vs])
        cases hUl : Ulist with
        | nil => rw [hUl] at h1; simp at h1
        | cons a tl =>
          cases tl with
          | nil =>
            rw [hUl] at hxU hv0U; simp at hxU hv0U; exact hxU.trans hv0U.symm
          | cons _ _ => rw [hUl] at h1; simp at h1
      exact ⟨hm v1 (by simp [vs]), hm v2 (by simp [vs]), hm v3 (by simp [vs])⟩
    obtain ⟨hv1e, hv2e, hv3e⟩ := halleq
    have hve0 : vOf e0 = v0 := by have := he0_in.1; simp [hv1e, hv2e, hv3e] at this; exact this
    have hoe0 : H.core.oppV e0 = v0 := by have := he0_in.2; simp [hv1e, hv2e, hv3e] at this; exact this
    have hve1 : vOf e1 = v0 := by have := he1_in.1; simp [hv1e, hv2e, hv3e] at this; exact this
    have hoe1 : H.core.oppV e1 = v0 := by have := he1_in.2; simp [hv1e, hv2e, hv3e] at this; exact this
    have hve2 : vOf e2 = v0 := by have := he2_in.1; simp [hv1e, hv2e, hv3e] at this; exact this
    have hoe2 : H.core.oppV e2 = v0 := by have := he2_in.2; simp [hv1e, hv2e, hv3e] at this; exact this
    -- At vertex `v0`, there are only 3 half-edges, and `mate` is a fixed-point-free involution,
    -- so at most 1 pair `{h, mate h}` can be a self-loop at `v0`! Hence `e0, e1, e2` ALL belong to that loop!
    have hall_loop : H.core.marks e0 = H.core.marks e1 ∧ H.core.marks e1 = H.core.marks e2 := by
      have hslot : ∀ h : Fin (3 * B), vOf h = v0 →
          h = heOf v0 ⟨0, by decide⟩ ∨ h = heOf v0 ⟨1, by decide⟩ ∨ h = heOf v0 ⟨2, by decide⟩ := by
        intro h hv
        have hv' : h.val / 3 = v0.val := congrArg Fin.val hv
        have hmod : h.val % 3 = 0 ∨ h.val % 3 = 1 ∨ h.val % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · exact Or.inl (Fin.ext (by change h.val = 3 * v0.val + 0; omega))
        · exact Or.inr (Or.inl (Fin.ext (by change h.val = 3 * v0.val + 1; omega)))
        · exact Or.inr (Or.inr (Fin.ext (by change h.val = 3 * v0.val + 2; omega)))
      -- If `a, b` are BOTH self-loops at `v0`, then `b = a ∨ b = mate a` (otherwise `a, mate a, b, mate b` are 4 half-edges at `v0`!)
      have hsame_loop : ∀ a b : Fin (3 * B), vOf a = v0 → H.core.oppV a = v0 →
          vOf b = v0 → H.core.oppV b = v0 → H.core.marks a = H.core.marks b := by
        intro a b hva hoa hvb hob
        by_cases hab : b = a
        · rw [hab]
        · by_cases hbm : b = H.core.mate a
          · rw [hbm, H.core.marks_symm]
          · exfalso
            have h1 : a ≠ H.core.mate a := (H.core.mate_ne a).symm
            have h2 : b ≠ H.core.mate b := (H.core.mate_ne b).symm
            have h3 : H.core.mate b ≠ a := fun h => hbm (by rw [← H.core.mate_inv b, h])
            have h4 : H.core.mate b ≠ H.core.mate a := fun h => hab (by rw [← H.core.mate_inv b, h, H.core.mate_inv])
            have h4nd : ([a, H.core.mate a, b, H.core.mate b] : List (Fin (3 * B))).Nodup := by
              simp [h1, Ne.symm hab, Ne.symm h3, Ne.symm hbm, Ne.symm h4, h2]
            have hsub3 : ∀ x ∈ ([a, H.core.mate a, b, H.core.mate b] : List (Fin (3 * B))),
                x ∈ ([heOf v0 ⟨0, by decide⟩, heOf v0 ⟨1, by decide⟩, heOf v0 ⟨2, by decide⟩] : List (Fin (3 * B))) := by
              intro x hx
              have hvx : vOf x = v0 := by
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hva
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact hoa
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact hvb
                    · rcases List.mem_cons.mp hx with rfl | hx
                      · exact hob
                      · cases hx
              rcases hslot x hvx with rfl | rfl | rfl <;> simp
            have hle := nodup_subset_len_le h4nd hsub3
            simp at hle
      exact ⟨hsame_loop e0 e1 hve0 hoe0 hve1 hoe1, hsame_loop e1 e2 hve1 hoe1 hve2 hoe2⟩
    have hloop_b := H.loop_load_le_two (h := e0) (by rw [hve0, hoe0])
    rw [hve0] at hloop_b
    -- Also `2 * load v0 ≤ 2 + 2 * marks e0` from `U = {v0}` (`b(U) = 1`, `twiceInternalMarks U = 2 * marks e0`)!
    have hcut1 := H.small_cluster_cuts U (by omega) (by omega) (by omega) (by omega)
    have h3eq := H.core.three_sz_eq_internal_plus_boundary U
    rw [hUsz, h1] at h3eq
    have he0_inU : e0 ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U) :=
      List.mem_filter.mpr ⟨List.mem_finRange e0, hisInt e0 (by simp)⟩
    have hme0_inU : H.core.mate e0 ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, hisInt (H.core.mate e0) (by simp)⟩
    have h2nd : ([e0, H.core.mate e0] : List (Fin (3 * B))).Nodup := by simp [(H.core.mate_ne e0).symm]
    have h2sub : ∀ x ∈ ([e0, H.core.mate e0] : List (Fin (3 * B))),
        x ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U) := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact he0_inU
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hme0_inU
        · cases hx
    have hge2 : 2 ≤ H.core.twiceInternalEdges U := by
      unfold twiceInternalEdges; simpa using nodup_subset_len_le h2nd h2sub
    have hbd2 := sum_marks_sub_list_le H.core h2nd ((List.nodup_finRange _).filter _) h2sub
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hbd2
    change H.core.twiceInternalMarks U + 4 ≤ (H.core.marks e0 + (H.core.marks (H.core.mate e0) + 0)) +
      2 * H.core.twiceInternalEdges U at hbd2
    rw [H.core.marks_symm e0] at hbd2
    have hsum1 : H.core.sumLoadU U = H.core.load v0 := by
      have : Ulist = [v0] := by
        cases hUl : Ulist with
        | nil => rw [hUl] at h1; simp at h1
        | cons a tl =>
          cases tl with
          | nil =>
            have hv0U : v0 ∈ Ulist := (mem_dedupList v0 vs).mpr (by simp [vs])
            rw [hUl] at hv0U; simp at hv0U; rw [hv0U]
          | cons _ _ => rw [hUl] at h1; simp at h1
      rw [hUsum, this]; simp
    -- From `2 * load v0 ≤ 2 * (3 - twiceInternalEdges U) + twiceInternalMarks U` and `twiceInternalEdges U = 2` (since connected!):
    have hex_out : ∃ z : Fin B, U z = false := by
      have hB23 := H.core_ge_23
      apply Classical.byContradiction; intro hall
      have hallT : ∀ z : Fin B, U z = true := fun z => by
        cases hz : U z
        · exact False.elim (hall ⟨z, hz⟩)
        · rfl
      have hf : (List.finRange B).filter U = List.finRange B := List.filter_eq_self.mpr (fun z _ => hallT z)
      rw [hf, List.length_finRange] at hUsz; omega
    have hb_pos : 1 ≤ H.core.boundaryCap U := H.connected U ⟨v0, decide_eq_true ((mem_dedupList v0 vs).mpr (by simp [vs]))⟩ hex_out
    have hW5 : H.core.load v0 + H.core.load v1 + H.core.load v2 + H.core.load v3 ≤
        H.core.marks e0 + H.core.marks e1 + H.core.marks e2 + 5 := by
      rw [hv1e, hv2e, hv3e]; omega
    exact ⟨by omega, fun h => by omega⟩

/-- **Locally Injective 4-Vertex Path Bound (`EXP-071` §1.2)**:
    Every non-backtracking 3-edge path `(h1, h2, h3)` has unfolded load `W ≤ 7`, and `W = 7`
    forces an induced 4-vertex tree whose `7` incident marks form a Golay heptad (`Orth`). -/
theorem four_path_load_le_7 {B : Nat} (H : LabeledCore B)
    (h1 h2 h3 : Fin (3 * B))
    (hc12 : vOf h2 = H.core.oppV h1) (hnb12 : h2 ≠ H.core.mate h1)
    (hc23 : vOf h3 = H.core.oppV h2) (hnb23 : h3 ≠ H.core.mate h2) :
    H.core.load (vOf h1) + H.core.load (H.core.oppV h1) + H.core.load (H.core.oppV h2) + H.core.load (H.core.oppV h3) ≤
      H.core.marks h1 + H.core.marks h2 + H.core.marks h3 + 7 ∧
    (H.core.marks h1 + H.core.marks h2 + H.core.marks h3 + 7 ≤
        H.core.load (vOf h1) + H.core.load (H.core.oppV h1) + H.core.load (H.core.oppV h2) + H.core.load (H.core.oppV h3) →
      ([vOf h1, H.core.oppV h1, H.core.oppV h2, H.core.oppV h3] : List (Fin B)).Nodup ∧
      H.core.twiceInternalEdges (memBool [vOf h1, H.core.oppV h1, H.core.oppV h2, H.core.oppV h3]) = 6 ∧
      subsetCard (H.incidentTerminals (memBool [vOf h1, H.core.oppV h1, H.core.oppV h2, H.core.oppV h3])) = 7 ∧
      Orth (H.incidentTerminals (memBool [vOf h1, H.core.oppV h1, H.core.oppV h2, H.core.oppV h3]))) := by
  let v0 := vOf h1
  let v1 := H.core.oppV h1
  let v2 := H.core.oppV h2
  let v3 := H.core.oppV h3
  let e0 := H.core.mate h1
  have hve0 : vOf e0 = v1 := rfl
  have hoe0 : H.core.oppV e0 = v0 := by unfold oppV; simp [e0, v0, H.core.mate_inv]
  have hme0 : H.core.marks e0 = H.core.marks h1 := H.core.marks_symm h1
  have hres := H.four_tree_unified v0 v1 v2 v3 e0 h2 h3
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (Or.inl hoe0.symm)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl hve0.symm
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            · cases hx)
    ⟨by rw [hve0]; simp, by rw [hoe0]; simp⟩
    ⟨by rw [hc12]; simp [v1], by simp [v2]⟩
    ⟨by rw [hc23]; simp [v2], by simp [v3]⟩
    (by rw [hve0, hc12])
    (Ne.symm hnb12)
    (fun hge3 => by
      have hlen_le2 : ∀ (a b : Fin B), (∀ x ∈ ([v0, v1, v2, v3] : List (Fin B)), x ∈ ([a, b] : List (Fin B))) → False := by
        intro a b hsub
        have h1 := nodup_subset_len_le (nodup_dedupList [v0, v1, v2, v3])
          (fun x hx => hsub x ((mem_dedupList x _).mp hx))
        simp at h1; omega
      have hne_0m0 : e0 ≠ H.core.mate e0 := (H.core.mate_ne e0).symm
      have hne_1m1 : h2 ≠ H.core.mate h2 := (H.core.mate_ne h2).symm
      have hne_2m2 : h3 ≠ H.core.mate h3 := (H.core.mate_ne h3).symm
      have hne_01 : e0 ≠ h2 := Ne.symm hnb12
      have hne_0m1 : e0 ≠ H.core.mate h2 := fun h => by
        have h12 : h1 = h2 := by rw [← H.core.mate_inv h1]; exact congrArg H.core.mate h |>.trans (H.core.mate_inv h2)
        have hv01 : v0 = v1 := by change vOf h1 = v1; rw [h12, hc12]
        have hv12 : v1 = v2 := by change H.core.oppV h1 = H.core.oppV h2; rw [h12]
        exact hlen_le2 v0 v3 (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp [hv01]
            · rcases List.mem_cons.mp hx with rfl | hx
              · simp [hv01, hv12]
              · rcases List.mem_cons.mp hx with rfl | hx
                · simp
                · cases hx)
      have hne_02 : e0 ≠ h3 := fun h => by
        have hv12 : v1 = v2 := by rw [← hve0, h, hc23]
        have hv03 : v0 = v3 := by rw [← hoe0, h]
        exact hlen_le2 v0 v1 (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp
            · rcases List.mem_cons.mp hx with rfl | hx
              · simp [hv12]
              · rcases List.mem_cons.mp hx with rfl | hx
                · simp [hv03]
                · cases hx)
      have hne_0m2 : e0 ≠ H.core.mate h3 := fun h => by
        have h13 : h1 = h3 := by rw [← H.core.mate_inv h1]; exact congrArg H.core.mate h |>.trans (H.core.mate_inv h3)
        have hv02 : v0 = v2 := by change vOf h1 = v2; rw [h13, hc23]
        have hv13 : v1 = v3 := by change H.core.oppV h1 = H.core.oppV h3; rw [h13]
        exact hlen_le2 v0 v1 (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp
            · rcases List.mem_cons.mp hx with rfl | hx
              · simp [hv02]
              · rcases List.mem_cons.mp hx with rfl | hx
                · simp [hv13]
                · cases hx)
      have hne_m01 : H.core.mate e0 ≠ h2 := fun h => hne_0m1 (by rw [← H.core.mate_inv e0, h])
      have hne_m0m1 : H.core.mate e0 ≠ H.core.mate h2 := fun h => hne_01 (by rw [← H.core.mate_inv e0, h, H.core.mate_inv])
      have hne_m02 : H.core.mate e0 ≠ h3 := fun h => hne_0m2 (by rw [← H.core.mate_inv e0, h])
      have hne_m0m2 : H.core.mate e0 ≠ H.core.mate h3 := fun h => hne_02 (by rw [← H.core.mate_inv e0, h, H.core.mate_inv])
      have hne_12 : h2 ≠ h3 := fun h => by
        have hv12 : v1 = v2 := hc12.symm.trans ((congrArg vOf h).trans hc23)
        have hv23 : v2 = v3 := congrArg H.core.oppV h
        exact hlen_le2 v0 v1 (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp
            · rcases List.mem_cons.mp hx with rfl | hx
              · simp [hv12]
              · rcases List.mem_cons.mp hx with rfl | hx
                · simp [hv12, hv23]
                · cases hx)
      have hne_1m2 : h2 ≠ H.core.mate h3 := fun h => hnb23 (by rw [← H.core.mate_inv h3, ← h])
      have hne_m12 : H.core.mate h2 ≠ h3 := Ne.symm hnb23
      have hne_m1m2 : H.core.mate h2 ≠ H.core.mate h3 := fun h => hne_12 (by rw [← H.core.mate_inv h2, h, H.core.mate_inv])
      simp [hne_0m0, hne_01, hne_0m1, hne_02, hne_0m2, hne_m01, hne_m0m1, hne_m02, hne_m0m2,
        hne_1m1, hne_12, hne_1m2, hne_m12, hne_m1m2, hne_2m2])
  have hres1 := hres.1
  dsimp only [v0, v1, v2, v3, e0] at hres1 hres
  rw [H.core.marks_symm h1] at hres1
  refine ⟨by omega, fun hge => hres.2 (by rw [H.core.marks_symm h1]; omega)⟩

/-- **Locally Injective 4-Vertex Star Bound (`EXP-071` §1.2)**:
    For any vertex `v`, the 4-vertex star `{v, oppV(v,0), oppV(v,1), oppV(v,2)}` has unfolded load `W ≤ 7`,
    and `W = 7` forces an induced 4-vertex star on 4 distinct vertices forming a Golay heptad (`Orth`). -/
theorem four_star_load_le_7 {B : Nat} (H : LabeledCore B) (v : Fin B) :
    let e0 := heOf v ⟨0, by decide⟩
    let e1 := heOf v ⟨1, by decide⟩
    let e2 := heOf v ⟨2, by decide⟩
    H.core.load v + H.core.load (H.core.oppV e0) + H.core.load (H.core.oppV e1) + H.core.load (H.core.oppV e2) ≤
      H.core.marks e0 + H.core.marks e1 + H.core.marks e2 + 7 ∧
    (H.core.marks e0 + H.core.marks e1 + H.core.marks e2 + 7 ≤
        H.core.load v + H.core.load (H.core.oppV e0) + H.core.load (H.core.oppV e1) + H.core.load (H.core.oppV e2) →
      ([v, H.core.oppV e0, H.core.oppV e1, H.core.oppV e2] : List (Fin B)).Nodup ∧
      H.core.twiceInternalEdges (memBool [v, H.core.oppV e0, H.core.oppV e1, H.core.oppV e2]) = 6 ∧
      subsetCard (H.incidentTerminals (memBool [v, H.core.oppV e0, H.core.oppV e1, H.core.oppV e2])) = 7 ∧
      Orth (H.incidentTerminals (memBool [v, H.core.oppV e0, H.core.oppV e1, H.core.oppV e2]))) := by
  intro e0 e1 e2
  have hv0 : vOf e0 = v := vOf_heOf v ⟨0, by decide⟩
  have hv1 : vOf e1 = v := vOf_heOf v ⟨1, by decide⟩
  have hv2 : vOf e2 = v := vOf_heOf v ⟨2, by decide⟩
  have hne01 : e0 ≠ e1 := fun h => by have := congrArg Fin.val h; change 3 * v.val + 0 = 3 * v.val + 1 at this; omega
  have hne02 : e0 ≠ e2 := fun h => by have := congrArg Fin.val h; change 3 * v.val + 0 = 3 * v.val + 2 at this; omega
  have hne12 : e1 ≠ e2 := fun h => by have := congrArg Fin.val h; change 3 * v.val + 1 = 3 * v.val + 2 at this; omega
  exact H.four_tree_unified v (H.core.oppV e0) (H.core.oppV e1) (H.core.oppV e2) e0 e1 e2
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl hv0.symm
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inl rfl)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            · cases hx)
    ⟨by rw [hv0]; simp, by simp⟩
    ⟨by rw [hv1]; simp, by simp⟩
    ⟨by rw [hv2]; simp, by simp⟩
    (by rw [hv0, hv1])
    hne01
    (fun hge3 => by
      have hlen_le2 : ∀ (a b : Fin B),
          (∀ x ∈ ([v, H.core.oppV e0, H.core.oppV e1, H.core.oppV e2] : List (Fin B)), x ∈ ([a, b] : List (Fin B))) → False := by
        intro a b hsub
        have h1 := nodup_subset_len_le (nodup_dedupList [v, H.core.oppV e0, H.core.oppV e1, H.core.oppV e2])
          (fun x hx => hsub x ((mem_dedupList x _).mp hx))
        simp at h1; omega
      have hne_0m1 : e0 ≠ H.core.mate e1 := fun h => by
        have ho1 : H.core.oppV e1 = v := by unfold oppV; rw [← h, hv0]
        have ho0 : H.core.oppV e0 = v := by unfold oppV; rw [h, H.core.mate_inv, hv1]
        exact hlen_le2 v (H.core.oppV e2) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp [ho0]
            · rcases List.mem_cons.mp hx with rfl | hx
              · simp [ho1]
              · rcases List.mem_cons.mp hx with rfl | hx
                · simp
                · cases hx)
      have hne_0m2 : e0 ≠ H.core.mate e2 := fun h => by
        have ho2 : H.core.oppV e2 = v := by unfold oppV; rw [← h, hv0]
        have ho0 : H.core.oppV e0 = v := by unfold oppV; rw [h, H.core.mate_inv, hv2]
        exact hlen_le2 v (H.core.oppV e1) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp [ho0]
            · rcases List.mem_cons.mp hx with rfl | hx
              · simp
              · rcases List.mem_cons.mp hx with rfl | hx
                · simp [ho2]
                · cases hx)
      have hne_1m2 : e1 ≠ H.core.mate e2 := fun h => by
        have ho2 : H.core.oppV e2 = v := by unfold oppV; rw [← h, hv1]
        have ho1 : H.core.oppV e1 = v := by unfold oppV; rw [h, H.core.mate_inv, hv2]
        exact hlen_le2 v (H.core.oppV e0) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp
            · rcases List.mem_cons.mp hx with rfl | hx
              · simp [ho1]
              · rcases List.mem_cons.mp hx with rfl | hx
                · simp [ho2]
                · cases hx)
      have hne_0m0 : e0 ≠ H.core.mate e0 := (H.core.mate_ne e0).symm
      have hne_1m1 : e1 ≠ H.core.mate e1 := (H.core.mate_ne e1).symm
      have hne_2m2 : e2 ≠ H.core.mate e2 := (H.core.mate_ne e2).symm
      have hne_m01 : H.core.mate e0 ≠ e1 := fun h => hne_0m1 (by rw [← H.core.mate_inv e0, h])
      have hne_m0m1 : H.core.mate e0 ≠ H.core.mate e1 := fun h => hne01 (by rw [← H.core.mate_inv e0, h, H.core.mate_inv])
      have hne_m02 : H.core.mate e0 ≠ e2 := fun h => hne_0m2 (by rw [← H.core.mate_inv e0, h])
      have hne_m0m2 : H.core.mate e0 ≠ H.core.mate e2 := fun h => hne02 (by rw [← H.core.mate_inv e0, h, H.core.mate_inv])
      have hne_m12 : H.core.mate e1 ≠ e2 := fun h => hne_1m2 (by rw [← H.core.mate_inv e1, h])
      have hne_m1m2 : H.core.mate e1 ≠ H.core.mate e2 := fun h => hne12 (by rw [← H.core.mate_inv e1, h, H.core.mate_inv])
      simp [hne_0m0, hne01, hne_0m1, hne02, hne_0m2, hne_m01, hne_m0m1, hne_m02, hne_m0m2,
        hne_1m1, hne12, hne_1m2, hne_m12, hne_m1m2, hne_2m2])

/-! ### Helper Combinatorics on Half-Edge Ports, Residual Loads, and Heptad Overlap -/

/-- The two other half-edges incident to the same vertex `vOf h` as `h`. -/
def otherTwoHe {B : Nat} (h : Fin (3 * B)) : Fin (3 * B) × Fin (3 * B) :=
  let v := vOf h
  if h.val % 3 = 0 then (heOf v ⟨1, by decide⟩, heOf v ⟨2, by decide⟩)
  else if h.val % 3 = 1 then (heOf v ⟨0, by decide⟩, heOf v ⟨2, by decide⟩)
  else (heOf v ⟨0, by decide⟩, heOf v ⟨1, by decide⟩)

theorem otherTwoHe_props {B : Nat} (h : Fin (3 * B)) :
    let (a, b) := otherTwoHe h
    vOf a = vOf h ∧ vOf b = vOf h ∧ a ≠ h ∧ b ≠ h ∧ a ≠ b ∧
    (∀ x : Fin (3 * B), vOf x = vOf h → x = h ∨ x = a ∨ x = b) := by
  unfold otherTwoHe
  have hmod : h.val % 3 = 0 ∨ h.val % 3 = 1 ∨ h.val % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · simp only [hm, ↓reduceIte, vOf_heOf, true_and]
    refine ⟨fun e => by have := congrArg Fin.val e; change 3 * (h.val / 3) + 1 = h.val at this; omega,
            fun e => by have := congrArg Fin.val e; change 3 * (h.val / 3) + 2 = h.val at this; omega,
            fun e => by have := congrArg Fin.val e; change 3 * (h.val / 3) + 1 = 3 * (h.val / 3) + 2 at this; omega,
            fun x hx => by
              have hxv : x.val / 3 = h.val / 3 := congrArg Fin.val hx
              have xm : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
              rcases xm with m | m | m
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by change x.val = 3 * (h.val / 3) + 1; omega)))
              · exact Or.inr (Or.inr (Fin.ext (by change x.val = 3 * (h.val / 3) + 2; omega)))⟩
  · simp only [hm, (by decide : (1 : Nat) ≠ 0), ↓reduceIte, vOf_heOf, true_and]
    refine ⟨fun e => by have := congrArg Fin.val e; change 3 * (h.val / 3) + 0 = h.val at this; omega,
            fun e => by have := congrArg Fin.val e; change 3 * (h.val / 3) + 2 = h.val at this; omega,
            fun e => by have := congrArg Fin.val e; change 3 * (h.val / 3) + 0 = 3 * (h.val / 3) + 2 at this; omega,
            fun x hx => by
              have hxv : x.val / 3 = h.val / 3 := congrArg Fin.val hx
              have xm : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
              rcases xm with m | m | m
              · exact Or.inr (Or.inl (Fin.ext (by change x.val = 3 * (h.val / 3) + 0; omega)))
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inr (Fin.ext (by change x.val = 3 * (h.val / 3) + 2; omega)))⟩
  · simp only [hm, (by decide : (2 : Nat) ≠ 0), (by decide : (2 : Nat) ≠ 1), ↓reduceIte, vOf_heOf, true_and]
    refine ⟨fun e => by have := congrArg Fin.val e; change 3 * (h.val / 3) + 0 = h.val at this; omega,
            fun e => by have := congrArg Fin.val e; change 3 * (h.val / 3) + 1 = h.val at this; omega,
            fun e => by have := congrArg Fin.val e; change 3 * (h.val / 3) + 0 = 3 * (h.val / 3) + 1 at this; omega,
            fun x hx => by
              have hxv : x.val / 3 = h.val / 3 := congrArg Fin.val hx
              have xm : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
              rcases xm with m | m | m
              · exact Or.inr (Or.inl (Fin.ext (by change x.val = 3 * (h.val / 3) + 0; omega)))
              · exact Or.inr (Or.inr (Fin.ext (by change x.val = 3 * (h.val / 3) + 1; omega)))
              · exact Or.inl (Fin.ext (by omega))⟩

theorem load_eq_add_otherTwo {B : Nat} (H : LabeledCore B) (h : Fin (3 * B)) :
    H.core.load (vOf h) = H.core.marks h + H.core.marks (otherTwoHe h).1 + H.core.marks (otherTwoHe h).2 := by
  unfold otherTwoHe load
  have hmod : h.val % 3 = 0 ∨ h.val % 3 = 1 ∨ h.val % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · have hh : h = heOf (vOf h) ⟨0, by decide⟩ := Fin.ext (by change h.val = 3 * (h.val / 3) + 0; omega)
    simp only [hm, ↓reduceIte]; rw [← hh]
  · have hh : h = heOf (vOf h) ⟨1, by decide⟩ := Fin.ext (by change h.val = 3 * (h.val / 3) + 1; omega)
    simp only [hm, (by decide : (1 : Nat) ≠ 0), ↓reduceIte]; rw [← hh]; omega
  · have hh : h = heOf (vOf h) ⟨2, by decide⟩ := Fin.ext (by change h.val = 3 * (h.val / 3) + 2; omega)
    simp only [hm, (by decide : (2 : Nat) ≠ 0), (by decide : (2 : Nat) ≠ 1), ↓reduceIte]; rw [← hh]; omega

/-- Residual neighbor load `t - m` across half-edge `h`. -/
def res {B : Nat} (H : LabeledCore B) (h : Fin (3 * B)) : Nat :=
  H.core.load (H.core.oppV h) - H.core.marks h

private theorem two_heptads_eq_of_common_ge_4 {A1 A2 C : Bits}
    (h1 : Orth A1) (hc1 : subsetCard A1 = 7)
    (h2 : Orth A2) (hc2 : subsetCard A2 = 7)
    (hsub1 : BitsInside A1 C) (hsub2 : BitsInside A2 C)
    (hC4 : 4 ≤ subsetCard C) : A1 = A2 := by
  apply Classical.byContradiction
  intro hne
  have hi3 := distinct_heptads_inter_le_3 h1 hc1 h2 hc2 hne
  have hsubI : BitsInside (fun w => A1 w && A2 w) C := by
    intro w hw
    cases hA1 : A1 w <;> cases hA2 : A2 w
    · exact hsub1 w hA1
    · exact hsub1 w hA1
    · exact hsub2 w hA2
    · simp [hA1, hA2] at hw
  have hle : subsetCard C ≤ subsetCard (fun w => A1 w && A2 w) := by
    unfold subsetCard
    have aux : ∀ l : List Wire, (l.filter C).length ≤ (l.filter (fun w => A1 w && A2 w)).length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases hI : (A1 x && A2 x)
        · have hCx : C x = false := hsubI x hI
          simp [hCx]; exact ih
        · cases C x <;> simp <;> omega
    exact aux wires
  omega

private theorem incidentTerminals_mono {B : Nat} (H : LabeledCore B) {U1 U2 : Fin B → Bool}
    (hsub : ∀ v, U1 v = true → U2 v = true) :
    BitsInside (H.incidentTerminals U2) (H.incidentTerminals U1) := by
  intro w hw2
  cases hw1 : H.incidentTerminals U1 w
  · rfl
  · exfalso
    obtain ⟨h, hU1, hmem⟩ := (H.mem_incidentTerminals_iff U1 w).mp hw1
    have hw2T := (H.mem_incidentTerminals_iff U2 w).mpr ⟨h, hsub _ hU1, hmem⟩
    rw [hw2] at hw2T; cases hw2T

private theorem incidentTerminals_union_eq {B : Nat} (H : LabeledCore B) (U1 U2 : Fin B → Bool) (w : Wire) :
    H.incidentTerminals (fun v => U1 v || U2 v) w = (H.incidentTerminals U1 w || H.incidentTerminals U2 w) := by
  cases h : (H.incidentTerminals U1 w || H.incidentTerminals U2 w)
  · simp only [Bool.or_eq_false_iff] at h
    cases hu : H.incidentTerminals (fun v => U1 v || U2 v) w
    · rfl
    · exfalso
      obtain ⟨he, hU, hmem⟩ := (H.mem_incidentTerminals_iff _ w).mp hu
      rcases (Bool.or_eq_true _ _).mp hU with h1 | h2
      · have := (H.mem_incidentTerminals_iff U1 w).mpr ⟨he, h1, hmem⟩; rw [h.1] at this; cases this
      · have := (H.mem_incidentTerminals_iff U2 w).mpr ⟨he, h2, hmem⟩; rw [h.2] at this; cases this
  · apply (H.mem_incidentTerminals_iff _ w).mpr
    rcases (Bool.or_eq_true _ _).mp h with h1 | h2
    · obtain ⟨he, hU1, hmem⟩ := (H.mem_incidentTerminals_iff U1 w).mp h1
      exact ⟨he, by simp [hU1], hmem⟩
    · obtain ⟨he, hU2, hmem⟩ := (H.mem_incidentTerminals_iff U2 w).mp h2
      exact ⟨he, by simp [hU2], hmem⟩

private theorem incidentTerminals_eq_of_union_same {B : Nat} (H : LabeledCore B) (U1 U2 : Fin B → Bool)
    (heq : H.incidentTerminals U1 = H.incidentTerminals U2) :
    H.incidentTerminals (fun v => U1 v || U2 v) = H.incidentTerminals U1 := by
  funext w; rw [H.incidentTerminals_union_eq, heq, Bool.or_self]

private theorem subset_internal_half_of_induced_tree {B : Nat} (H : LabeledCore B)
    (U : Fin B → Bool) (es : List (Fin (3 * B)))
    (hnd : es.Nodup) (hsub : ∀ x ∈ es, H.core.isInternalHalf U x = true)
    (hlen : H.core.twiceInternalEdges U = es.length) :
    ∀ x : Fin (3 * B), H.core.isInternalHalf U x = true → x ∈ es := by
  intro x hx
  apply Classical.byContradiction
  intro hnot
  have hnd' : (x :: es).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hsub' : ∀ y ∈ x :: es, y ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U) := by
    intro y hy
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange y, ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact hsub y hy'
  have hle := nodup_subset_len_le hnd' hsub'
  change es.length + 1 ≤ H.core.twiceInternalEdges U at hle
  omega

private theorem map_sum_eq_of_perm_nodup {α : Type} [DecidableEq α] (f : α → Nat)
    {A C : List α} (hA : A.Nodup) (hC : C.Nodup) (hiff : ∀ x, x ∈ A ↔ x ∈ C) :
    (A.map f).sum = (C.map f).sum := by
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => rfl
    | cons c cs => exfalso; have := (hiff c).mpr (by simp); simp at this
  | cons a sa ih =>
    obtain ⟨ha, hsa⟩ := List.nodup_cons.mp hA
    have haC : a ∈ C := (hiff a).mp (by simp)
    have hCer : ((C.erase a).map f).sum + f a = (C.map f).sum := by
      clear ih hsa hiff
      induction C with
      | nil => cases haC
      | cons x xs ihl =>
        by_cases hxa : x = a
        · subst hxa; simp [List.erase_cons_head, Nat.add_comm]
        · have hxmem : a ∈ xs := by
            rcases List.mem_cons.mp haC with h | h
            · exact False.elim (hxa h.symm)
            · exact h
          have hbeq : (x == a) = false := beq_false_of_ne hxa
          rw [List.erase_cons, hbeq]
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have := ihl (List.nodup_cons.mp hC).2 hxmem
          omega
    have hrec := ih hsa (hC.erase a) (fun y => by
      constructor
      · intro hy
        have hya : y ≠ a := fun e => ha (e ▸ hy)
        exact (List.mem_erase_of_ne hya).mpr ((hiff y).mp (by simp [hy]))
      · intro hy
        have hya : y ≠ a := fun e => by subst e; exact not_mem_erase_self_of_nodup hC hy
        have hyC : y ∈ C := List.mem_of_mem_erase hy
        rcases List.mem_cons.mp ((hiff y).mpr hyC) with rfl | h
        · exact False.elim (hya rfl)
        · exact h)
    simp only [List.map_cons, List.sum_cons]; omega

/-- Core pairwise contradiction for §1.3: if a 3-vertex tree `(p0, p1)` centered at `v`
    (`vOf p0 = v`, `vOf p1 = v`, `p0 ≠ p1`) has TWO distinct exiting half-edges `g1 ≠ g2`
    (each starting in `{v, oppV p0, oppV p1}` and avoiding `{p0, mate p0, p1, mate p1}`)
    whose 4-vertex extensions BOTH achieve unfolded load `≥ 7`, derive `False`. -/
private theorem walk2_two_high_exts_false {B : Nat} (H : LabeledCore B)
    (v : Fin B) (p0 p1 g1 g2 : Fin (3 * B))
    (hvp0 : vOf p0 = v) (hvp1 : vOf p1 = v) (hp01 : p0 ≠ p1)
    (hg12 : g1 ≠ g2)
    (hg1_in : vOf g1 ∈ ([v, H.core.oppV p0, H.core.oppV p1] : List (Fin B)))
    (hg1_out : g1 ∉ ([p0, H.core.mate p0, p1, H.core.mate p1] : List (Fin (3 * B))))
    (hg2_in : vOf g2 ∈ ([v, H.core.oppV p0, H.core.oppV p1] : List (Fin B)))
    (hg2_out : g2 ∉ ([p0, H.core.mate p0, p1, H.core.mate p1] : List (Fin (3 * B))))
    (hU1_nd : ([v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g1] : List (Fin B)).Nodup)
    (hU1_int : H.core.twiceInternalEdges (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g1]) = 6)
    (hU1_c7 : subsetCard (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g1])) = 7)
    (hU1_orth : Orth (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g1])))
    (hU2_nd : ([v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g2] : List (Fin B)).Nodup)
    (hU2_int : H.core.twiceInternalEdges (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g2]) = 6)
    (hU2_c7 : subsetCard (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g2])) = 7)
    (hU2_orth : Orth (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g2])))
    (hW1 : H.core.marks p0 + H.core.marks p1 + H.core.marks g1 + 7 ≤
      H.core.load v + H.core.load (H.core.oppV p0) + H.core.load (H.core.oppV p1) + H.core.load (H.core.oppV g1))
    (hW2 : H.core.marks p0 + H.core.marks p1 + H.core.marks g2 + 7 ≤
      H.core.load v + H.core.load (H.core.oppV p0) + H.core.load (H.core.oppV p1) + H.core.load (H.core.oppV g2)) :
    False := by
  let u0 := H.core.oppV p0
  let u1 := H.core.oppV p1
  let w1 := H.core.oppV g1
  let w2 := H.core.oppV g2
  let U1 := memBool [v, u0, u1, w1]
  let U2 := memBool [v, u0, u1, w2]
  let T3 := memBool [v, u0, u1]
  -- Extract pairwise distinctness of `v, u0, u1, w1` and `v, u0, u1, w2`
  have hnd3 : ([v, u0, u1] : List (Fin B)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hU1_nd ⊢
    exact ⟨⟨hU1_nd.1.1, hU1_nd.1.2.1⟩, hU1_nd.2.1.1, by simp⟩
  have hw1_not3 : w1 ∉ ([v, u0, u1] : List (Fin B)) := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hU1_nd ⊢
    exact ⟨Ne.symm hU1_nd.1.2.2, Ne.symm hU1_nd.2.1.2, Ne.symm hU1_nd.2.2.1⟩
  have hw2_not3 : w2 ∉ ([v, u0, u1] : List (Fin B)) := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hU2_nd ⊢
    exact ⟨Ne.symm hU2_nd.1.2.2, Ne.symm hU2_nd.2.1.2, Ne.symm hU2_nd.2.2.1⟩
  -- Helper: `p0, mate p0, p1, mate p1, g1, mate g1` are 6 distinct internal half-edges of `U1`
  have h6_U1 : ([p0, H.core.mate p0, p1, H.core.mate p1, g1, H.core.mate g1] : List (Fin (3 * B))).Nodup ∧
      ∀ x ∈ ([p0, H.core.mate p0, p1, H.core.mate p1, g1, H.core.mate g1] : List (Fin (3 * B))), H.core.isInternalHalf U1 x = true := by
    have hv_ne_u0 : v ≠ u0 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd3; exact hnd3.1.1
    have hv_ne_u1 : v ≠ u1 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd3; exact hnd3.1.2
    have hu0_ne_u1 : u0 ≠ u1 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd3; exact hnd3.2.1
    have h0m0 : p0 ≠ H.core.mate p0 := (H.core.mate_ne p0).symm
    have h1m1 : p1 ≠ H.core.mate p1 := (H.core.mate_ne p1).symm
    have hgm : g1 ≠ H.core.mate g1 := (H.core.mate_ne g1).symm
    have h0m1 : p0 ≠ H.core.mate p1 := fun h => hv_ne_u1 (by rw [← hvp0, h]; rfl)
    have hm01 : H.core.mate p0 ≠ p1 := fun h => hv_ne_u0 (by rw [← hvp1, ← h]; rfl)
    have hm0m1 : H.core.mate p0 ≠ H.core.mate p1 := fun h => hp01 (by rw [← H.core.mate_inv p0, h, H.core.mate_inv])
    have hg_ne_0 : g1 ≠ p0 := fun h => hg1_out (by simp [h])
    have hg_ne_m0 : g1 ≠ H.core.mate p0 := fun h => hg1_out (by simp [h])
    have hg_ne_1 : g1 ≠ p1 := fun h => hg1_out (by simp [h])
    have hg_ne_m1 : g1 ≠ H.core.mate p1 := fun h => hg1_out (by simp [h])
    have hmg_not3 : vOf (H.core.mate g1) ∉ ([v, u0, u1] : List (Fin B)) := hw1_not3
    have hmg_ne_0 : H.core.mate g1 ≠ p0 := fun h => hmg_not3 (by rw [h, hvp0]; simp)
    have hmg_ne_m0 : H.core.mate g1 ≠ H.core.mate p0 := fun h => hmg_not3 (by rw [h]; simp [u0, oppV])
    have hmg_ne_1 : H.core.mate g1 ≠ p1 := fun h => hmg_not3 (by rw [h, hvp1]; simp)
    have hmg_ne_m1 : H.core.mate g1 ≠ H.core.mate p1 := fun h => hmg_not3 (by rw [h]; simp [u1, oppV])
    refine ⟨by simp [h0m0, hp01, h0m1, Ne.symm hg_ne_0, Ne.symm hmg_ne_0, hm01, hm0m1,
      Ne.symm hg_ne_m0, Ne.symm hmg_ne_m0, h1m1, Ne.symm hg_ne_1, Ne.symm hmg_ne_1,
      Ne.symm hg_ne_m1, Ne.symm hmg_ne_m1, hgm], ?_⟩
    intro x hx
    unfold isInternalHalf U1 memBool
    have hg1_U1 : vOf g1 ∈ ([v, u0, u1, w1] : List (Fin B)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1_in ⊢
      grind
    have ho_p0 : H.core.oppV (H.core.mate p0) = v := by unfold oppV; rw [H.core.mate_inv, hvp0]
    have ho_p1 : H.core.oppV (H.core.mate p1) = v := by unfold oppV; rw [H.core.mate_inv, hvp1]
    have ho_g1 : H.core.oppV (H.core.mate g1) = vOf g1 := by unfold oppV; rw [H.core.mate_inv]
    have hv_mp0 : vOf (H.core.mate p0) = u0 := rfl
    have hv_mp1 : vOf (H.core.mate p1) = u1 := rfl
    have hv_mg1 : vOf (H.core.mate g1) = w1 := rfl
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hvp0, u0]
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp [hv_mp0, ho_p0]
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp [hvp1, u1]
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp [hv_mp1, ho_p1]
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp [hg1_U1, w1]
            · rcases List.mem_cons.mp hx with rfl | hx
              · simp [hv_mg1, ho_g1, hg1_U1]
              · cases hx
  -- Step 1: `w1 ≠ w2` (else `g2` would be a 4th internal edge of `U1`, contradicting `twiceInternalEdges U1 = 6`)
  have hw12 : w1 ≠ w2 := by
    intro hw_eq
    have hg2_int_U1 : H.core.isInternalHalf U1 g2 = true := by
      unfold isInternalHalf U1 memBool
      have h1 : vOf g2 ∈ ([v, u0, u1, w1] : List (Fin B)) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg2_in ⊢; grind
      have h2 : H.core.oppV g2 = w1 := hw_eq.symm
      simp [h1, h2]
    have hmem := H.subset_internal_half_of_induced_tree U1 _ h6_U1.1 h6_U1.2 (by simpa using hU1_int) g2 hg2_int_U1
    rcases List.mem_cons.mp hmem with h | h
    · exact hg2_out (by simp [h])
    · rcases List.mem_cons.mp h with h | h
      · exact hg2_out (by simp [h])
      · rcases List.mem_cons.mp h with h | h
        · exact hg2_out (by simp [h])
        · rcases List.mem_cons.mp h with h | h
          · exact hg2_out (by simp [h])
          · rcases List.mem_cons.mp h with h | h
            · exact hg12 h.symm
            · rcases List.mem_cons.mp h with h | h
              · have : vOf g2 = w1 := by rw [h]; rfl
                exact hw1_not3 (this ▸ hg2_in)
              · cases h
  -- Step 2: `L(T3)` has cardinality `load v + load u0 + load u1 - marks p0 - marks p1 ≥ 4`, hence `L(U1) = L(U2)`!
  have hT3_int_iff : ∀ x : Fin (3 * B),
      x ∈ ([p0, H.core.mate p0, p1, H.core.mate p1] : List (Fin (3 * B))) ↔
      x ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf T3) := by
    intro x
    constructor
    · intro hx
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange x, ?_⟩
      unfold isInternalHalf T3 memBool
      have ho_p0 : H.core.oppV (H.core.mate p0) = v := by unfold oppV; rw [H.core.mate_inv, hvp0]
      have ho_p1 : H.core.oppV (H.core.mate p1) = v := by unfold oppV; rw [H.core.mate_inv, hvp1]
      have hv_mp0 : vOf (H.core.mate p0) = u0 := rfl
      have hv_mp1 : vOf (H.core.mate p1) = u1 := rfl
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [hvp0, u0]
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp [hv_mp0, ho_p0]
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp [hvp1, u1]
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp [hv_mp1, ho_p1]
            · cases hx
    · intro hx
      have hxT := (List.mem_filter.mp hx).2
      have hxU1 : H.core.isInternalHalf U1 x = true := by
        unfold isInternalHalf T3 memBool at hxT
        unfold isInternalHalf U1 memBool
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hxT ⊢
        exact ⟨by grind, by grind⟩
      have hmem := H.subset_internal_half_of_induced_tree U1 _ h6_U1.1 h6_U1.2 (by simpa using hU1_int) x hxU1
      rcases List.mem_cons.mp hmem with rfl | hmem
      · simp
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · simp
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · simp
          · rcases List.mem_cons.mp hmem with rfl | hmem
            · simp
            · rcases List.mem_cons.mp hmem with rfl | hmem
              · exfalso
                unfold isInternalHalf T3 memBool at hxT
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hxT
                exact hw1_not3 hxT.2
              · rcases List.mem_cons.mp hmem with rfl | hmem
                · exfalso
                  unfold isInternalHalf T3 memBool at hxT
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hxT
                  exact hw1_not3 hxT.1
                · cases hmem
  have h4nd : ([p0, H.core.mate p0, p1, H.core.mate p1] : List (Fin (3 * B))).Nodup := by
    have h6 := h6_U1.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h6 ⊢
    exact ⟨⟨h6.1.1, h6.1.2.1, h6.1.2.2.1⟩, ⟨h6.2.1.1, h6.2.1.2.1⟩, h6.2.2.1.1, (by simp)⟩
  have hT3_tm : H.core.twiceInternalMarks T3 = 2 * (H.core.marks p0 + H.core.marks p1) := by
    unfold twiceInternalMarks
    rw [← map_sum_eq_of_perm_nodup H.core.marks h4nd ((List.nodup_finRange _).filter _) hT3_int_iff]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, H.core.marks_symm]
    omega
  have hT3_sum : H.core.sumLoadU T3 = H.core.load v + H.core.load u0 + H.core.load u1 := by
    unfold sumLoadU; rw [filter_memBool_sum hnd3 H.core.load]; simp; omega
  have hT3_card : subsetCard (H.incidentTerminals T3) = H.core.load v + H.core.load u0 + H.core.load u1 - H.core.marks p0 - H.core.marks p1 := by
    have hc := H.incidentTerminals_card T3
    rw [hT3_sum, hT3_tm] at hc
    omega
  have hw1_load3 := H.core.load_le_three H.small_cluster_cuts w1
  have hT3_ge4 : 4 ≤ subsetCard (H.incidentTerminals T3) := by
    change H.core.marks p0 + H.core.marks p1 + H.core.marks g1 + 7 ≤
      H.core.load v + H.core.load u0 + H.core.load u1 + H.core.load w1 at hW1
    omega
  have hsub1 : BitsInside (H.incidentTerminals U1) (H.incidentTerminals T3) :=
    H.incidentTerminals_mono (fun x hx => by unfold T3 memBool at hx; unfold U1 memBool; simp at hx ⊢; grind)
  have hsub2 : BitsInside (H.incidentTerminals U2) (H.incidentTerminals T3) :=
    H.incidentTerminals_mono (fun x hx => by unfold T3 memBool at hx; unfold U2 memBool; simp at hx ⊢; grind)
  have hA_eq : H.incidentTerminals U1 = H.incidentTerminals U2 :=
    two_heptads_eq_of_common_ge_4 hU1_orth hU1_c7 hU2_orth hU2_c7 hsub1 hsub2 hT3_ge4
  -- Step 3: `w2` has a mark on some half-edge `f ≠ mate g2` at `w2` (since `load w2 - marks g2 ≥ 2`),
  -- and because `L(U2) = L(U1)`, `f` must land inside `U1`, creating a 5th internal edge of `U5 = {v, u0, u1, w1, w2}`!
  have hwalk2_le5 : H.core.load v + H.core.load u0 + H.core.load u1 ≤ H.core.marks p0 + H.core.marks p1 + 5 := by
    have h0 := H.core.walk2_load_bound H.small_cluster_cuts v (i := ⟨p0.val % 3, by omega⟩) (j := ⟨p1.val % 3, by omega⟩)
      (fun heq => by
        have hval : p0.val % 3 = p1.val % 3 := congrArg Fin.val heq
        have hp0v : p0.val / 3 = v.val := congrArg Fin.val hvp0
        have hp1v : p1.val / 3 = v.val := congrArg Fin.val hvp1
        exact hp01 (Fin.ext (by omega)))
    have he0 : heOf v ⟨p0.val % 3, by omega⟩ = p0 := Fin.ext (by
      have hp0v : p0.val / 3 = v.val := congrArg Fin.val hvp0
      change 3 * v.val + p0.val % 3 = p0.val; omega)
    have he1 : heOf v ⟨p1.val % 3, by omega⟩ = p1 := Fin.ext (by
      have hp1v : p1.val / 3 = v.val := congrArg Fin.val hvp1
      change 3 * v.val + p1.val % 3 = p1.val; omega)
    rw [he0, he1] at h0
    exact h0
  have hw2_rem : 1 ≤ H.core.marks (otherTwoHe (H.core.mate g2)).1 + H.core.marks (otherTwoHe (H.core.mate g2)).2 := by
    have hl := H.load_eq_add_otherTwo (H.core.mate g2)
    have hv_mg2 : vOf (H.core.mate g2) = w2 := rfl
    rw [hv_mg2, H.core.marks_symm g2] at hl
    change H.core.marks p0 + H.core.marks p1 + H.core.marks g2 + 7 ≤
      H.core.load v + H.core.load u0 + H.core.load u1 + H.core.load w2 at hW2
    omega
  obtain ⟨f, hvf, hfnm, hfpos⟩ : ∃ f : Fin (3 * B), vOf f = w2 ∧ f ≠ H.core.mate g2 ∧ 1 ≤ H.core.marks f := by
    have hp := otherTwoHe_props (H.core.mate g2)
    dsimp only at hp
    by_cases h1 : 1 ≤ H.core.marks (otherTwoHe (H.core.mate g2)).1
    · exact ⟨(otherTwoHe (H.core.mate g2)).1, hp.1, hp.2.2.1, h1⟩
    · exact ⟨(otherTwoHe (H.core.mate g2)).2, hp.2.1, hp.2.2.2.1, by omega⟩
  have hf_ne_nil : H.edgeMarks f ≠ [] := fun h => by
    have := H.edgeMarks_len f; rw [h] at this; simp at this; omega
  let wt := (H.edgeMarks f).head hf_ne_nil
  have hwt_f : wt ∈ H.edgeMarks f := List.head_mem hf_ne_nil
  have hwt_U2 : H.incidentTerminals U2 wt = true :=
    (H.mem_incidentTerminals_iff U2 wt).mpr ⟨f, by unfold U2 memBool; simp [hvf], hwt_f⟩
  rw [← hA_eq] at hwt_U2
  obtain ⟨h', hU1_h', hwt_h'⟩ := (H.mem_incidentTerminals_iff U1 wt).mp hwt_U2
  have hw2_not_U1 : w2 ∉ ([v, u0, u1, w1] : List (Fin B)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2_not3 ⊢; grind
  have hf_ne_h' : f ≠ h' := fun heq => by
    subst heq; unfold U1 memBool at hU1_h'; simp only [decide_eq_true_eq] at hU1_h'
    exact hw2_not_U1 (hvf ▸ hU1_h')
  have h'_eq_mf : h' = H.core.mate f := by
    rcases H.edgeMarks_disjoint f h' wt hwt_f hwt_h' with e | e
    · exact False.elim (hf_ne_h' e)
    · rw [e, H.core.mate_inv]
  have hopp_f_U1 : H.core.oppV f ∈ ([v, u0, u1, w1] : List (Fin B)) := by
    unfold U1 memBool at hU1_h'; simp only [decide_eq_true_eq] at hU1_h'
    change vOf (H.core.mate f) ∈ _; rw [← h'_eq_mf]; exact hU1_h'
  -- Step 4: Form `U5 = {v, u0, u1, w1, w2}` (`|U5| = 5`), with `10` distinct internal half-edges -> `b(U5) ≤ 5`!
  let U5 := memBool [v, u0, u1, w1, w2]
  have hU5_nd : ([v, u0, u1, w1, w2] : List (Fin B)).Nodup := by
    have h4 := hU1_nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4 hw2_not_U1 ⊢
    exact ⟨⟨h4.1.1, h4.1.2.1, h4.1.2.2, Ne.symm hw2_not_U1.1⟩,
           ⟨h4.2.1.1, h4.2.1.2, Ne.symm hw2_not_U1.2.1⟩,
           ⟨h4.2.2.1, Ne.symm hw2_not_U1.2.2.1⟩,
           Ne.symm hw2_not_U1.2.2.2, (by simp)⟩
  have hU5_eq : U5 = (fun x => U1 x || U2 x) := by
    funext x; unfold U5 U1 U2 memBool
    by_cases h1 : x ∈ ([v, u0, u1, w1] : List (Fin B))
    · have hx5 : x ∈ ([v, u0, u1, w1, w2] : List (Fin B)) := by simp at h1 ⊢; grind
      simp [h1, hx5]
    · by_cases h2 : x ∈ ([v, u0, u1, w2] : List (Fin B))
      · have hx5 : x ∈ ([v, u0, u1, w1, w2] : List (Fin B)) := by simp at h2 ⊢; grind
        simp [h1, h2, hx5]
      · have hx5 : x ∉ ([v, u0, u1, w1, w2] : List (Fin B)) := by simp at h1 h2 ⊢; grind
        simp [h1, h2, hx5]
  have hU5_card : subsetCard (H.incidentTerminals U5) = 7 := by
    rw [hU5_eq, H.incidentTerminals_eq_of_union_same U1 U2 hA_eq]; exact hU1_c7
  -- Show `{p0, mate p0, p1, mate p1, g1, mate g1, g2, mate g2, f, mate f}` are 10 pairwise distinct internal half-edges of `U5`!
  have hg2_not6 : g2 ∉ ([p0, H.core.mate p0, p1, H.core.mate p1, g1, H.core.mate g1] : List (Fin (3 * B))) := by
    intro hm
    rcases List.mem_cons.mp hm with h | hm
    · exact hg2_out (by simp [h])
    · rcases List.mem_cons.mp hm with h | hm
      · exact hg2_out (by simp [h])
      · rcases List.mem_cons.mp hm with h | hm
        · exact hg2_out (by simp [h])
        · rcases List.mem_cons.mp hm with h | hm
          · exact hg2_out (by simp [h])
          · rcases List.mem_cons.mp hm with h | hm
            · exact hg12 h.symm
            · rcases List.mem_cons.mp hm with h | hm
              · have : vOf g2 = w1 := by rw [h]; rfl
                exact hw1_not3 (this ▸ hg2_in)
              · cases hm
  have hmg2_not6 : H.core.mate g2 ∉ ([p0, H.core.mate p0, p1, H.core.mate p1, g1, H.core.mate g1] : List (Fin (3 * B))) := by
    intro hm
    have hv_in_U1 : vOf (H.core.mate g2) ∈ ([v, u0, u1, w1] : List (Fin B)) := by
      have hi := h6_U1.2 _ hm
      unfold isInternalHalf U1 memBool at hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hi.1
    exact hw2_not_U1 hv_in_U1
  have hf_not6 : f ∉ ([p0, H.core.mate p0, p1, H.core.mate p1, g1, H.core.mate g1] : List (Fin (3 * B))) := by
    intro hm
    have hi := h6_U1.2 _ hm
    unfold isInternalHalf U1 memBool at hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hw2_not_U1 (hvf ▸ hi.1)
  have hmf_not6 : H.core.mate f ∉ ([p0, H.core.mate p0, p1, H.core.mate p1, g1, H.core.mate g1] : List (Fin (3 * B))) := by
    intro hm
    have hi := h6_U1.2 _ hm
    unfold isInternalHalf U1 memBool at hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    have : H.core.oppV (H.core.mate f) = w2 := by unfold oppV; rw [H.core.mate_inv, hvf]
    exact hw2_not_U1 (this ▸ hi.2)
  have hf_ne_g2 : f ≠ g2 := fun h => hw2_not3 (by rw [← hvf, h]; exact hg2_in)
  have hmf_ne_g2 : H.core.mate f ≠ g2 := fun h => hfnm (by rw [← H.core.mate_inv f, h])
  have hmf_ne_mg2 : H.core.mate f ≠ H.core.mate g2 := fun h => hf_ne_g2 (by rw [← H.core.mate_inv f, h, H.core.mate_inv])
  let ten : List (Fin (3 * B)) := [g2, H.core.mate g2, f, H.core.mate f, p0, H.core.mate p0, p1, H.core.mate p1, g1, H.core.mate g1]
  have h10nd : ten.Nodup := by
    apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
    · simp [(H.core.mate_ne g2).symm, Ne.symm hf_ne_g2, Ne.symm hmf_ne_g2, hg2_not6]
    · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
      · simp [Ne.symm hfnm, Ne.symm hmf_ne_mg2, hmg2_not6]
      · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
        · simp [(H.core.mate_ne f).symm, hf_not6]
        · apply List.nodup_cons.mpr; refine ⟨hmf_not6, h6_U1.1⟩
  have h10sub : ∀ x ∈ ten, x ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U5) := by
    intro x hx
    apply List.mem_filter.mpr; refine ⟨List.mem_finRange x, ?_⟩
    have hU1_in_U5 : ∀ y, y ∈ ([v, u0, u1, w1] : List (Fin B)) → U5 y = true := fun y hy => by
      rw [hU5_eq]; unfold U1 memBool; simp [hy]
    have hU2_in_U5 : ∀ y, y ∈ ([v, u0, u1, w2] : List (Fin B)) → U5 y = true := fun y hy => by
      rw [hU5_eq]; unfold U2 memBool; simp [hy]
    have h_of_U1 : ∀ z, H.core.isInternalHalf U1 z = true → H.core.isInternalHalf U5 z = true := fun z hz => by
      unfold isInternalHalf U1 memBool at hz
      unfold isInternalHalf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      simp [hU1_in_U5 _ hz.1, hU1_in_U5 _ hz.2]
    have hg2_in_U2 : vOf g2 ∈ ([v, u0, u1, w2] : List (Fin B)) := by simp at hg2_in ⊢; grind
    rcases List.mem_cons.mp hx with hx0 | hx
    · rw [hx0]; unfold isInternalHalf; simp [hU2_in_U5 _ hg2_in_U2, hU2_in_U5 w2 (by simp), w2]
    · rcases List.mem_cons.mp hx with hx0 | hx
      · rw [hx0]; unfold isInternalHalf
        have ho_g2 : H.core.oppV (H.core.mate g2) = vOf g2 := by unfold oppV; rw [H.core.mate_inv]
        have hv_mg2 : vOf (H.core.mate g2) = w2 := rfl
        simp [hv_mg2, ho_g2, hU2_in_U5 w2 (by simp), hU2_in_U5 _ hg2_in_U2]
      · rcases List.mem_cons.mp hx with hx0 | hx
        · rw [hx0]; unfold isInternalHalf; simp [hvf, hU2_in_U5 w2 (by simp), hU1_in_U5 _ hopp_f_U1]
        · rcases List.mem_cons.mp hx with hx0 | hx
          · rw [hx0]; unfold isInternalHalf
            have ho_f : H.core.oppV (H.core.mate f) = w2 := by unfold oppV; rw [H.core.mate_inv, hvf]
            have hv_mf : vOf (H.core.mate f) = H.core.oppV f := rfl
            simp [hv_mf, ho_f, hU1_in_U5 _ hopp_f_U1, hU2_in_U5 w2 (by simp)]
          · exact h_of_U1 x (h6_U1.2 x hx)
  have hge10 : 10 ≤ H.core.twiceInternalEdges U5 := by
    unfold twiceInternalEdges; simpa [ten] using nodup_subset_len_le h10nd h10sub
  have h3eq := H.core.three_sz_eq_internal_plus_boundary U5
  rw [filter_memBool_len hU5_nd] at h3eq
  simp only [List.length_cons, List.length_nil] at h3eq
  have hfl := H.ordered_prefix_floor U5 H.core.marks (fun _ => Nat.le_refl _)
  change exactSizeFloor (subsetCard (H.incidentTerminals U5)) ≤ H.core.boundaryCap U5 at hfl
  rw [hU5_card] at hfl
  have h6 : exactSizeFloor 7 = 6 := by decide
  rw [h6] at hfl
  omega

/-- **Unique Heptad Extension of a Three-Vertex Path (`EXP-071` §1.3)**:
    For any vertex `v` and any two distinct incident half-edges `p0 ≠ p1` at `v` (with third port `p2`),
    at most ONE of the `5` four-vertex tree extensions (`e0A, e0B` at `oppV p0`; `e1A, e1B` at `oppV p1`;
    or the star extension `p2` at `v`) has unfolded load `≥ 7`. -/
theorem unique_high_ext_of_walk2 {B : Nat} (H : LabeledCore B) (v : Fin B)
    (p0 p1 p2 : Fin (3 * B))
    (hv0 : vOf p0 = v) (hv1 : vOf p1 = v) (hv2 : vOf p2 = v)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    countGe7 (H.core.load v + H.res p0 + H.res p1)
      (H.res (otherTwoHe (H.core.mate p0)).1) (H.res (otherTwoHe (H.core.mate p0)).2)
      (H.res (otherTwoHe (H.core.mate p1)).1) (H.res (otherTwoHe (H.core.mate p1)).2)
      (H.res p2) ≤ 1 := by
  let e0A := (otherTwoHe (H.core.mate p0)).1
  let e0B := (otherTwoHe (H.core.mate p0)).2
  let e1A := (otherTwoHe (H.core.mate p1)).1
  let e1B := (otherTwoHe (H.core.mate p1)).2
  -- Establish all 5 candidate exiting half-edges and their distinctness
  have hp0 := otherTwoHe_props (H.core.mate p0)
  have hp1 := otherTwoHe_props (H.core.mate p1)
  dsimp only at hp0 hp1
  have hmo0 : H.core.marks p0 ≤ H.core.load (H.core.oppV p0) := H.core.marks_le_opp_load p0
  have hmo1 : H.core.marks p1 ≤ H.core.load (H.core.oppV p1) := H.core.marks_le_opp_load p1
  have hmo2 : H.core.marks p2 ≤ H.core.load (H.core.oppV p2) := H.core.marks_le_opp_load p2
  have hmo0A : H.core.marks e0A ≤ H.core.load (H.core.oppV e0A) := H.core.marks_le_opp_load e0A
  have hmo0B : H.core.marks e0B ≤ H.core.load (H.core.oppV e0B) := H.core.marks_le_opp_load e0B
  have hmo1A : H.core.marks e1A ≤ H.core.load (H.core.oppV e1A) := H.core.marks_le_opp_load e1A
  have hmo1B : H.core.marks e1B ≤ H.core.load (H.core.oppV e1B) := H.core.marks_le_opp_load e1B
  -- Helper: any of the 5 extensions having `base + res g ≥ 7` gives the full induced-4-tree certificate!
  have hcert_path0 : ∀ g : Fin (3 * B), vOf g = H.core.oppV p0 → g ≠ H.core.mate p0 →
      H.core.load v + H.res p0 + H.res p1 + H.res g ≥ 7 →
      ([v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g] : List (Fin B)).Nodup ∧
      H.core.twiceInternalEdges (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g]) = 6 ∧
      subsetCard (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g])) = 7 ∧
      Orth (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g])) ∧
      H.core.marks p0 + H.core.marks p1 + H.core.marks g + 7 ≤
        H.core.load v + H.core.load (H.core.oppV p0) + H.core.load (H.core.oppV p1) + H.core.load (H.core.oppV g) := by
    intro g hvg hng hge
    have hm_g : H.core.marks g ≤ H.core.load (H.core.oppV g) := H.core.marks_le_opp_load g
    have hsum7 : H.core.marks (H.core.mate p1) + H.core.marks p0 + H.core.marks g + 7 ≤
        H.core.load (vOf (H.core.mate p1)) + H.core.load (H.core.oppV (H.core.mate p1)) +
        H.core.load (H.core.oppV p0) + H.core.load (H.core.oppV g) := by
      have ho : H.core.oppV (H.core.mate p1) = v := by unfold oppV; rw [H.core.mate_inv, hv1]
      have hv : vOf (H.core.mate p1) = H.core.oppV p1 := rfl
      rw [hv, ho, H.core.marks_symm p1]
      unfold res at hge; omega
    have hp := (H.four_path_load_le_7 (H.core.mate p1) p0 g
      (by unfold oppV; rw [H.core.mate_inv, hv1, hv0])
      (by rw [H.core.mate_inv]; exact h01) hvg hng).2 hsum7
    have ho : H.core.oppV (H.core.mate p1) = v := by unfold oppV; rw [H.core.mate_inv, hv1]
    rw [ho] at hp
    have hperm : memBool [vOf (H.core.mate p1), v, H.core.oppV p0, H.core.oppV g] =
        memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g] := by
      funext x; unfold memBool; change decide (x ∈ [H.core.oppV p1, v, H.core.oppV p0, H.core.oppV g]) = _
      by_cases a1 : x = v <;> by_cases a2 : x = H.core.oppV p0 <;> by_cases a3 : x = H.core.oppV p1 <;>
        by_cases a4 : x = H.core.oppV g <;> simp [a1, a2, a3, a4]
    rw [hperm] at hp
    have hnd' : ([v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g] : List (Fin B)).Nodup := by
      have h1 := hp.1
      change ([H.core.oppV p1, v, H.core.oppV p0, H.core.oppV g] : List (Fin B)).Nodup at h1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 ⊢
      exact ⟨⟨h1.2.1.1, Ne.symm h1.1.1, h1.2.1.2⟩, ⟨Ne.symm h1.1.2.1, h1.2.2.1⟩, h1.1.2.2, (by simp)⟩
    exact ⟨hnd', hp.2.1, hp.2.2.1, hp.2.2.2, by unfold res at hge; omega⟩
  have hcert_path1 : ∀ g : Fin (3 * B), vOf g = H.core.oppV p1 → g ≠ H.core.mate p1 →
      H.core.load v + H.res p0 + H.res p1 + H.res g ≥ 7 →
      ([v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g] : List (Fin B)).Nodup ∧
      H.core.twiceInternalEdges (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g]) = 6 ∧
      subsetCard (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g])) = 7 ∧
      Orth (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g])) ∧
      H.core.marks p0 + H.core.marks p1 + H.core.marks g + 7 ≤
        H.core.load v + H.core.load (H.core.oppV p0) + H.core.load (H.core.oppV p1) + H.core.load (H.core.oppV g) := by
    intro g hvg hng hge
    have hm_g : H.core.marks g ≤ H.core.load (H.core.oppV g) := H.core.marks_le_opp_load g
    have hsum7 : H.core.marks (H.core.mate p0) + H.core.marks p1 + H.core.marks g + 7 ≤
        H.core.load (vOf (H.core.mate p0)) + H.core.load (H.core.oppV (H.core.mate p0)) +
        H.core.load (H.core.oppV p1) + H.core.load (H.core.oppV g) := by
      have ho : H.core.oppV (H.core.mate p0) = v := by unfold oppV; rw [H.core.mate_inv, hv0]
      have hv : vOf (H.core.mate p0) = H.core.oppV p0 := rfl
      rw [hv, ho, H.core.marks_symm p0]
      unfold res at hge; omega
    have hp := (H.four_path_load_le_7 (H.core.mate p0) p1 g
      (by unfold oppV; rw [H.core.mate_inv, hv0, hv1])
      (by rw [H.core.mate_inv]; exact Ne.symm h01) hvg hng).2 hsum7
    have ho : H.core.oppV (H.core.mate p0) = v := by unfold oppV; rw [H.core.mate_inv, hv0]
    rw [ho] at hp
    have hperm : memBool [vOf (H.core.mate p0), v, H.core.oppV p1, H.core.oppV g] =
        memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g] := by
      funext x; unfold memBool; change decide (x ∈ [H.core.oppV p0, v, H.core.oppV p1, H.core.oppV g]) = _
      by_cases a1 : x = v <;> by_cases a2 : x = H.core.oppV p0 <;> by_cases a3 : x = H.core.oppV p1 <;>
        by_cases a4 : x = H.core.oppV g <;> simp [a1, a2, a3, a4]
    rw [hperm] at hp
    have hnd' : ([v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g] : List (Fin B)).Nodup := by
      have h1 := hp.1
      change ([H.core.oppV p0, v, H.core.oppV p1, H.core.oppV g] : List (Fin B)).Nodup at h1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 ⊢
      exact ⟨⟨Ne.symm h1.1.1, h1.2.1.1, h1.2.1.2⟩, ⟨h1.1.2.1, h1.1.2.2⟩, h1.2.2.1, (by simp)⟩
    exact ⟨hnd', hp.2.1, hp.2.2.1, hp.2.2.2, by unfold res at hge; omega⟩
  have hcert_star : H.core.load v + H.res p0 + H.res p1 + H.res p2 ≥ 7 →
      ([v, H.core.oppV p0, H.core.oppV p1, H.core.oppV p2] : List (Fin B)).Nodup ∧
      H.core.twiceInternalEdges (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV p2]) = 6 ∧
      subsetCard (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV p2])) = 7 ∧
      Orth (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV p2])) ∧
      H.core.marks p0 + H.core.marks p1 + H.core.marks p2 + 7 ≤
        H.core.load v + H.core.load (H.core.oppV p0) + H.core.load (H.core.oppV p1) + H.core.load (H.core.oppV p2) := by
    intro hge
    -- `{p0, p1, p2}` is a permutation of `{heOf v 0, heOf v 1, heOf v 2}`!
    have hperm_he : ∀ f : Fin (3 * B) → Nat,
        f p0 + f p1 + f p2 = f (heOf v ⟨0, by decide⟩) + f (heOf v ⟨1, by decide⟩) + f (heOf v ⟨2, by decide⟩) := by
      intro f
      have hslot : ∀ h : Fin (3 * B), vOf h = v →
          h = heOf v ⟨0, by decide⟩ ∨ h = heOf v ⟨1, by decide⟩ ∨ h = heOf v ⟨2, by decide⟩ := fun h hv => by
        have hv' : h.val / 3 = v.val := congrArg Fin.val hv
        have hm : h.val % 3 = 0 ∨ h.val % 3 = 1 ∨ h.val % 3 = 2 := by omega
        rcases hm with m | m | m
        · exact Or.inl (Fin.ext (by change h.val = 3 * v.val + 0; omega))
        · exact Or.inr (Or.inl (Fin.ext (by change h.val = 3 * v.val + 1; omega)))
        · exact Or.inr (Or.inr (Fin.ext (by change h.val = 3 * v.val + 2; omega)))
      rcases hslot p0 hv0 with rfl | rfl | rfl <;>
        rcases hslot p1 hv1 with rfl | rfl | rfl <;>
        rcases hslot p2 hv2 with rfl | rfl | rfl <;>
        first | exact False.elim (h01 rfl) | exact False.elim (h02 rfl) | exact False.elim (h12 rfl) | omega
    have hsum7_p : H.core.marks p0 + H.core.marks p1 + H.core.marks p2 + 7 ≤
        H.core.load v + H.core.load (H.core.oppV p0) + H.core.load (H.core.oppV p1) + H.core.load (H.core.oppV p2) := by
      unfold res at hge; omega
    have hsum7_s : H.core.marks (heOf v ⟨0, by decide⟩) + H.core.marks (heOf v ⟨1, by decide⟩) + H.core.marks (heOf v ⟨2, by decide⟩) + 7 ≤
        H.core.load v + H.core.load (H.core.oppV (heOf v ⟨0, by decide⟩)) +
        H.core.load (H.core.oppV (heOf v ⟨1, by decide⟩)) + H.core.load (H.core.oppV (heOf v ⟨2, by decide⟩)) := by
      have hm := hperm_he H.core.marks
      have hl := hperm_he (fun h => H.core.load (H.core.oppV h))
      omega
    have hs := (H.four_star_load_le_7 v).2 hsum7_s
    have hslot : ∀ h : Fin (3 * B), vOf h = v →
        h = heOf v ⟨0, by decide⟩ ∨ h = heOf v ⟨1, by decide⟩ ∨ h = heOf v ⟨2, by decide⟩ := fun h hv => by
      have hv' : h.val / 3 = v.val := congrArg Fin.val hv
      have hm : h.val % 3 = 0 ∨ h.val % 3 = 1 ∨ h.val % 3 = 2 := by omega
      rcases hm with m | m | m
      · exact Or.inl (Fin.ext (by change h.val = 3 * v.val + 0; omega))
      · exact Or.inr (Or.inl (Fin.ext (by change h.val = 3 * v.val + 1; omega)))
      · exact Or.inr (Or.inr (Fin.ext (by change h.val = 3 * v.val + 2; omega)))
    have hUeq : memBool [v, H.core.oppV (heOf v ⟨0, by decide⟩), H.core.oppV (heOf v ⟨1, by decide⟩), H.core.oppV (heOf v ⟨2, by decide⟩)] =
        memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV p2] := by
      have hperm4 : ∀ (a b c d a' b' c' d' : Fin B),
          (∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) ↔ (x = a' ∨ x = b' ∨ x = c' ∨ x = d')) →
          memBool [a, b, c, d] = memBool [a', b', c', d'] := by
        intro a b c d a' b' c' d' hiff
        funext x; unfold memBool
        have h1 : (x ∈ ([a, b, c, d] : List (Fin B))) ↔ (x ∈ ([a', b', c', d'] : List (Fin B))) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hiff x
        by_cases hm : x ∈ ([a, b, c, d] : List (Fin B))
        · simp [hm, h1.mp hm]
        · have hm' : x ∉ ([a', b', c', d'] : List (Fin B)) := fun h => hm (h1.mpr h)
          simp [hm, hm']
      rcases hslot p0 hv0 with rfl | rfl | rfl <;>
        rcases hslot p1 hv1 with rfl | rfl | rfl <;>
        rcases hslot p2 hv2 with rfl | rfl | rfl <;>
        first | exact False.elim (h01 rfl) | exact False.elim (h02 rfl) | exact False.elim (h12 rfl) | rfl |
          (apply hperm4; intro x; grind)
    have hnd_p : ([v, H.core.oppV p0, H.core.oppV p1, H.core.oppV p2] : List (Fin B)).Nodup := by
      have h1 := hs.1
      rcases hslot p0 hv0 with rfl | rfl | rfl <;>
        rcases hslot p1 hv1 with rfl | rfl | rfl <;>
        rcases hslot p2 hv2 with rfl | rfl | rfl <;>
        first | exact False.elim (h01 rfl) | exact False.elim (h02 rfl) | exact False.elim (h12 rfl) |
          (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 ⊢;
           refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, (by simp)⟩ <;>
           first | exact h1.1.1 | exact h1.1.2.1 | exact h1.1.2.2 | exact h1.2.1.1 | exact h1.2.1.2 | exact h1.2.2.1
                 | exact Ne.symm h1.1.1 | exact Ne.symm h1.1.2.1 | exact Ne.symm h1.1.2.2
                 | exact Ne.symm h1.2.1.1 | exact Ne.symm h1.2.1.2 | exact Ne.symm h1.2.2.1)
    rw [hUeq] at hs
    exact ⟨hnd_p, hs.2.1, hs.2.2.1, hs.2.2.2, hsum7_p⟩
  -- Helper to call `walk2_two_high_exts_false` cleanly for any pair among `(e0A, e0B, e1A, e1B, p2)`
  have hpair_contra : ∀ (g1 g2 : Fin (3 * B)),
      (vOf g1 = H.core.oppV p0 ∧ g1 ≠ H.core.mate p0 ∨ vOf g1 = H.core.oppV p1 ∧ g1 ≠ H.core.mate p1 ∨ g1 = p2) →
      (vOf g2 = H.core.oppV p0 ∧ g2 ≠ H.core.mate p0 ∨ vOf g2 = H.core.oppV p1 ∧ g2 ≠ H.core.mate p1 ∨ g2 = p2) →
      (g1 = e0A ∧ g2 = e0B ∨ g1 = e1A ∧ g2 = e1B ∨ vOf g1 ≠ vOf g2 ∨
       (vOf g1 = H.core.oppV p0 ∧ vOf g2 = H.core.oppV p1) ∨
       (vOf g1 = H.core.oppV p0 ∧ g2 = p2) ∨ (vOf g1 = H.core.oppV p1 ∧ g2 = p2)) →
      H.core.load v + H.res p0 + H.res p1 + H.res g1 ≥ 7 →
      H.core.load v + H.res p0 + H.res p1 + H.res g2 ≥ 7 → False := by
    intro g1 g2 hk1 hk2 hsep hge1 hge2
    have hc1 : ([v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g1] : List (Fin B)).Nodup ∧
        H.core.twiceInternalEdges (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g1]) = 6 ∧
        subsetCard (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g1])) = 7 ∧
        Orth (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g1])) ∧
        H.core.marks p0 + H.core.marks p1 + H.core.marks g1 + 7 ≤
          H.core.load v + H.core.load (H.core.oppV p0) + H.core.load (H.core.oppV p1) + H.core.load (H.core.oppV g1) := by
      rcases hk1 with ⟨hv, hn⟩ | ⟨hv, hn⟩ | rfl
      · exact hcert_path0 g1 hv hn hge1
      · exact hcert_path1 g1 hv hn hge1
      · exact hcert_star hge1
    have hc2 : ([v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g2] : List (Fin B)).Nodup ∧
        H.core.twiceInternalEdges (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g2]) = 6 ∧
        subsetCard (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g2])) = 7 ∧
        Orth (H.incidentTerminals (memBool [v, H.core.oppV p0, H.core.oppV p1, H.core.oppV g2])) ∧
        H.core.marks p0 + H.core.marks p1 + H.core.marks g2 + 7 ≤
          H.core.load v + H.core.load (H.core.oppV p0) + H.core.load (H.core.oppV p1) + H.core.load (H.core.oppV g2) := by
      rcases hk2 with ⟨hv, hn⟩ | ⟨hv, hn⟩ | rfl
      · exact hcert_path0 g2 hv hn hge2
      · exact hcert_path1 g2 hv hn hge2
      · exact hcert_star hge2
    have hnd3 : v ≠ H.core.oppV p0 ∧ v ≠ H.core.oppV p1 ∧ H.core.oppV p0 ≠ H.core.oppV p1 := by
      have h1 := hc1.1
      simp only [List.nodup_cons, List.mem_cons, not_or] at h1
      exact ⟨h1.1.1, h1.1.2.1, h1.2.1.1⟩
    have hne12 : g1 ≠ g2 := by
      rcases hsep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | ⟨h1, h2⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact hp0.2.2.2.2.1
      · exact hp1.2.2.2.2.1
      · exact fun e => h (congrArg vOf e)
      · exact fun e => hnd3.2.2 (by rw [← h1, e, h2])
      · exact fun e => hnd3.1 (by rw [← hv2, ← e, h1])
      · exact fun e => hnd3.2.1 (by rw [← hv2, ← e, h1])
    have hout : ∀ g, (vOf g = H.core.oppV p0 ∧ g ≠ H.core.mate p0 ∨
                      vOf g = H.core.oppV p1 ∧ g ≠ H.core.mate p1 ∨ g = p2) →
        vOf g ∈ ([v, H.core.oppV p0, H.core.oppV p1] : List (Fin B)) ∧
        g ∉ ([p0, H.core.mate p0, p1, H.core.mate p1] : List (Fin (3 * B))) := by
      intro g hk
      rcases hk with ⟨hv, hn⟩ | ⟨hv, hn⟩ | rfl
      · refine ⟨by simp [hv], ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hnd3.1 (hv0.symm.trans ((congrArg vOf e).symm.trans hv)), hn,
               fun e => hnd3.1 (hv1.symm.trans ((congrArg vOf e).symm.trans hv)),
               fun e => hnd3.2.2 (hv.symm.trans (congrArg vOf e))⟩
      · refine ⟨by simp [hv], ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hnd3.2.1 (hv0.symm.trans ((congrArg vOf e).symm.trans hv)),
               fun e => hnd3.2.2 ((hv.symm.trans (congrArg vOf e)).symm),
               fun e => hnd3.2.1 (hv1.symm.trans ((congrArg vOf e).symm.trans hv)), hn⟩
      · refine ⟨by simp [hv2], ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨Ne.symm h02, fun e => hnd3.1 (by rw [← hv2, e]; rfl),
               Ne.symm h12, fun e => hnd3.2.1 (by rw [← hv2, e]; rfl)⟩
    have ho1 := hout g1 hk1
    have ho2 := hout g2 hk2
    exact H.walk2_two_high_exts_false v p0 p1 g1 g2 hv0 hv1 h01 hne12
      ho1.1 ho1.2 ho2.1 ho2.2
      hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2.1
      hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2.1
      hc1.2.2.2.2 hc2.2.2.2.2
  -- Prove `countGe7 ≤ 1` directly from the 10 pairwise contradictions (zero combinatorial blowup!)
  have h5_le1 : ∀ (x1 x2 x3 x4 x5 : Nat),
      ¬(x1 ≥ 7 ∧ x2 ≥ 7) → ¬(x1 ≥ 7 ∧ x3 ≥ 7) → ¬(x1 ≥ 7 ∧ x4 ≥ 7) → ¬(x1 ≥ 7 ∧ x5 ≥ 7) →
      ¬(x2 ≥ 7 ∧ x3 ≥ 7) → ¬(x2 ≥ 7 ∧ x4 ≥ 7) → ¬(x2 ≥ 7 ∧ x5 ≥ 7) →
      ¬(x3 ≥ 7 ∧ x4 ≥ 7) → ¬(x3 ≥ 7 ∧ x5 ≥ 7) → ¬(x4 ≥ 7 ∧ x5 ≥ 7) →
      (if x1 ≥ 7 then 1 else 0) + (if x2 ≥ 7 then 1 else 0) + (if x3 ≥ 7 then 1 else 0) +
      (if x4 ≥ 7 then 1 else 0) + (if x5 ≥ 7 then 1 else 0) ≤ 1 := by
    intro x1 x2 x3 x4 x5 c12 c13 c14 c15 c23 c24 c25 c34 c35 c45
    split <;> split <;> split <;> split <;> split <;> omega
  unfold countGe7
  exact h5_le1 _ _ _ _ _
    (fun ⟨a, b⟩ => hpair_contra e0A e0B (Or.inl ⟨hp0.1, hp0.2.2.1⟩) (Or.inl ⟨hp0.2.1, hp0.2.2.2.1⟩) (Or.inl ⟨rfl, rfl⟩) a b)
    (fun ⟨a, b⟩ => hpair_contra e0A e1A (Or.inl ⟨hp0.1, hp0.2.2.1⟩) (Or.inr (Or.inl ⟨hp1.1, hp1.2.2.1⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp0.1, hp1.1⟩)))) a b)
    (fun ⟨a, b⟩ => hpair_contra e0A e1B (Or.inl ⟨hp0.1, hp0.2.2.1⟩) (Or.inr (Or.inl ⟨hp1.2.1, hp1.2.2.2.1⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp0.1, hp1.2.1⟩)))) a b)
    (fun ⟨a, b⟩ => hpair_contra e0A p2  (Or.inl ⟨hp0.1, hp0.2.2.1⟩) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp0.1, rfl⟩))))) a b)
    (fun ⟨a, b⟩ => hpair_contra e0B e1A (Or.inl ⟨hp0.2.1, hp0.2.2.2.1⟩) (Or.inr (Or.inl ⟨hp1.1, hp1.2.2.1⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp0.2.1, hp1.1⟩)))) a b)
    (fun ⟨a, b⟩ => hpair_contra e0B e1B (Or.inl ⟨hp0.2.1, hp0.2.2.2.1⟩) (Or.inr (Or.inl ⟨hp1.2.1, hp1.2.2.2.1⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp0.2.1, hp1.2.1⟩)))) a b)
    (fun ⟨a, b⟩ => hpair_contra e0B p2  (Or.inl ⟨hp0.2.1, hp0.2.2.2.1⟩) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp0.2.1, rfl⟩))))) a b)
    (fun ⟨a, b⟩ => hpair_contra e1A e1B (Or.inr (Or.inl ⟨hp1.1, hp1.2.2.1⟩)) (Or.inr (Or.inl ⟨hp1.2.1, hp1.2.2.2.1⟩)) (Or.inr (Or.inl ⟨rfl, rfl⟩)) a b)
    (fun ⟨a, b⟩ => hpair_contra e1A p2  (Or.inr (Or.inl ⟨hp1.1, hp1.2.2.1⟩)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp1.1, rfl⟩))))) a b)
    (fun ⟨a, b⟩ => hpair_contra e1B p2  (Or.inr (Or.inl ⟨hp1.2.1, hp1.2.2.2.1⟩)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp1.2.1, rfl⟩))))) a b)

/-- Whether half-edge `h` is saturated (`s_u + s_v = m_e + 4`). -/
def isSat {B : Nat} (H : LabeledCore B) (h : Fin (3 * B)) : Bool :=
  decide (H.core.load (vOf h) + H.core.load (H.core.oppV h) = H.core.marks h + 4)

theorem isSat_mate {B : Nat} (H : LabeledCore B) (h : Fin (3 * B)) :
    H.isSat (H.core.mate h) = H.isSat h := by
  unfold isSat oppV
  rw [H.core.mate_inv, H.core.marks_symm]
  simp [Nat.add_comm]

/-- Number `H(v, h)` of high (`W ≥ 7`) two-step path extensions starting on the `vOf h` side of `h`. -/
def highExtCount {B : Nat} (H : LabeledCore B) (h : Fin (3 * B)) : Nat :=
  if H.isSat h then
    let p1 := (otherTwoHe h).1
    let p2 := (otherTwoHe h).2
    let e1A := (otherTwoHe (H.core.mate p1)).1
    let e1B := (otherTwoHe (H.core.mate p1)).2
    let e2A := (otherTwoHe (H.core.mate p2)).1
    let e2B := (otherTwoHe (H.core.mate p2)).2
    countGe7Four (4 + H.res p1 + H.res e1A) (4 + H.res p1 + H.res e1B)
                 (4 + H.res p2 + H.res e2A) (4 + H.res p2 + H.res e2B)
  else 0

/-- Core pairwise contradiction for §1.4: for any saturated edge `e = {h, mate h}`,
    two distinct high two-step path extensions `(eA, p1, q1)` and `(eB, p2, q2)` starting from `e`
    (on the same side or opposite sides) yield `False`. -/
private theorem sat_two_high_exts_false {B : Nat} (H : LabeledCore B)
    (h eA p1 q1 eB p2 q2 : Fin (3 * B))
    (hsat : H.core.load (vOf h) + H.core.load (H.core.oppV h) = H.core.marks h + 4)
    (heA : eA = h ∨ eA = H.core.mate h) (heB : eB = h ∨ eB = H.core.mate h)
    (hc1 : vOf p1 = H.core.oppV eA) (hnb1 : p1 ≠ H.core.mate eA)
    (hc2 : vOf q1 = H.core.oppV p1) (hnb2 : q1 ≠ H.core.mate p1)
    (hc3 : vOf p2 = H.core.oppV eB) (hnb3 : p2 ≠ H.core.mate eB)
    (hc4 : vOf q2 = H.core.oppV p2) (hnb4 : q2 ≠ H.core.mate p2)
    (hdiff : eA ≠ eB ∨ p1 ≠ p2 ∨ q1 ≠ q2)
    (hW1 : H.core.marks eA + H.core.marks p1 + H.core.marks q1 + 7 ≤
      H.core.load (vOf eA) + H.core.load (H.core.oppV eA) + H.core.load (H.core.oppV p1) + H.core.load (H.core.oppV q1))
    (hW2 : H.core.marks eB + H.core.marks p2 + H.core.marks q2 + 7 ≤
      H.core.load (vOf eB) + H.core.load (H.core.oppV eB) + H.core.load (H.core.oppV p2) + H.core.load (H.core.oppV q2)) :
    False := by
  have ht1 := (H.four_path_load_le_7 eA p1 q1 hc1 hnb1 hc2 hnb2).2 hW1
  have ht2 := (H.four_path_load_le_7 eB p2 q2 hc3 hnb3 hc4 hnb4).2 hW2
  let a1 := vOf eA; let b1 := H.core.oppV eA; let x1 := H.core.oppV p1; let y1 := H.core.oppV q1
  let a2 := vOf eB; let b2 := H.core.oppV eB; let x2 := H.core.oppV p2; let y2 := H.core.oppV q2
  let U1 := memBool [a1, b1, x1, y1]
  let U2 := memBool [a2, b2, x2, y2]
  let E0 := memBool [vOf h, H.core.oppV h]
  have hab1 : ∀ z, z ∈ ([a1, b1] : List (Fin B)) ↔ z ∈ ([vOf h, H.core.oppV h] : List (Fin B)) := by
    intro z; rcases heA with rfl | rfl
    · rfl
    · have ho : H.core.oppV (H.core.mate h) = vOf h := by unfold oppV; rw [H.core.mate_inv]
      simp [a1, b1, ho, oppV, or_comm]
  have hab2 : ∀ z, z ∈ ([a2, b2] : List (Fin B)) ↔ z ∈ ([vOf h, H.core.oppV h] : List (Fin B)) := by
    intro z; rcases heB with rfl | rfl
    · rfl
    · have ho : H.core.oppV (H.core.mate h) = vOf h := by unfold oppV; rw [H.core.mate_inv]
      simp [a2, b2, ho, oppV, or_comm]
  have hnd1 := ht1.1
  have hnd2 := ht2.1
  -- Extract pairwise distinctness inside `U1` and `U2`
  have hnd1' : a1 ≠ b1 ∧ a1 ≠ x1 ∧ a1 ≠ y1 ∧ b1 ≠ x1 ∧ b1 ≠ y1 ∧ x1 ≠ y1 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd1
    exact ⟨hnd1.1.1, hnd1.1.2.1, hnd1.1.2.2, hnd1.2.1.1, hnd1.2.1.2, hnd1.2.2.1⟩
  have hnd2' : a2 ≠ b2 ∧ a2 ≠ x2 ∧ a2 ≠ y2 ∧ b2 ≠ x2 ∧ b2 ≠ y2 ∧ x2 ≠ y2 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd2
    exact ⟨hnd2.1.1, hnd2.1.2.1, hnd2.1.2.2, hnd2.2.1.1, hnd2.2.1.2, hnd2.2.2.1⟩
  have hv_ne_u : vOf h ≠ H.core.oppV h := by
    rcases heA with rfl | rfl
    · exact hnd1'.1
    · have ho : H.core.oppV (H.core.mate h) = vOf h := by unfold oppV; rw [H.core.mate_inv]
      exact fun e => hnd1'.1 (by change vOf (H.core.mate h) = H.core.oppV (H.core.mate h); rw [ho]; exact e.symm)
  -- The 6 half-edges of `T1` are ALL internal half-edges of `U1`
  have h6_1 : ([eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1] : List (Fin (3 * B))).Nodup ∧
      ∀ z ∈ ([eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1] : List (Fin (3 * B))), H.core.isInternalHalf U1 z = true := by
    have h0m0 : eA ≠ H.core.mate eA := (H.core.mate_ne eA).symm
    have h1m1 : p1 ≠ H.core.mate p1 := (H.core.mate_ne p1).symm
    have h2m2 : q1 ≠ H.core.mate q1 := (H.core.mate_ne q1).symm
    have h01 : eA ≠ p1 := fun e => hnd1'.1 ((congrArg vOf e).trans hc1)
    have h0m1 : eA ≠ H.core.mate p1 := fun e => hnd1'.2.1 (by change vOf eA = H.core.oppV p1; rw [e]; rfl)
    have h02 : eA ≠ q1 := fun e => hnd1'.2.1 (by change vOf eA = H.core.oppV p1; rw [e, hc2])
    have h0m2 : eA ≠ H.core.mate q1 := fun e => hnd1'.2.2.1 (by change vOf eA = H.core.oppV q1; rw [e]; rfl)
    have hm01 : H.core.mate eA ≠ p1 := Ne.symm hnb1
    have hm0m1 : H.core.mate eA ≠ H.core.mate p1 := fun e => h01 (by rw [← H.core.mate_inv eA, e, H.core.mate_inv])
    have hm02 : H.core.mate eA ≠ q1 := fun e => hnd1'.2.2.2.1 (by change H.core.oppV eA = H.core.oppV p1; rw [← hc2, ← e]; rfl)
    have hm0m2 : H.core.mate eA ≠ H.core.mate q1 := fun e => hnd1'.2.2.2.2.1 (by change H.core.oppV eA = H.core.oppV q1; exact congrArg vOf e)
    have h12 : p1 ≠ q1 := fun e => hnd1'.2.2.2.1 (hc1.symm.trans ((congrArg vOf e).trans hc2))
    have h1m2 : p1 ≠ H.core.mate q1 := fun e => hnd1'.2.2.2.2.1 (hc1.symm.trans (congrArg vOf e))
    have hm12 : H.core.mate p1 ≠ q1 := Ne.symm hnb2
    have hm1m2 : H.core.mate p1 ≠ H.core.mate q1 := fun e => h12 (by rw [← H.core.mate_inv p1, e, H.core.mate_inv])
    refine ⟨by simp [h0m0, h01, h0m1, h02, h0m2, hm01, hm0m1, hm02, hm0m2, h1m1, h12, h1m2, hm12, hm1m2, h2m2], ?_⟩
    intro z hz; unfold isInternalHalf U1 memBool
    have hv_eA : vOf eA = a1 := rfl
    have ho_eA' : H.core.oppV eA = b1 := rfl
    have ho_p1' : H.core.oppV p1 = x1 := rfl
    have ho_q1' : H.core.oppV q1 = y1 := rfl
    have hv_p1 : vOf p1 = b1 := hc1
    have hv_q1 : vOf q1 = x1 := hc2
    have ho_eA : H.core.oppV (H.core.mate eA) = a1 := by unfold oppV; rw [H.core.mate_inv]
    have ho_p1 : H.core.oppV (H.core.mate p1) = b1 := by unfold oppV; rw [H.core.mate_inv, hc1]
    have ho_q1 : H.core.oppV (H.core.mate q1) = x1 := by unfold oppV; rw [H.core.mate_inv, hc2]
    have hv_meA : vOf (H.core.mate eA) = b1 := rfl
    have hv_mp1 : vOf (H.core.mate p1) = x1 := rfl
    have hv_mq1 : vOf (H.core.mate q1) = y1 := rfl
    rcases List.mem_cons.mp hz with rfl | hz
    · simp [hv_eA, ho_eA']
    · rcases List.mem_cons.mp hz with rfl | hz
      · simp [hv_meA, ho_eA]
      · rcases List.mem_cons.mp hz with rfl | hz
        · simp [hv_p1, ho_p1']
        · rcases List.mem_cons.mp hz with rfl | hz
          · simp [hv_mp1, ho_p1]
          · rcases List.mem_cons.mp hz with rfl | hz
            · simp [hv_q1, ho_q1']
            · rcases List.mem_cons.mp hz with rfl | hz
              · simp [hv_mq1, ho_q1]
              · cases hz
  -- Symmetrically for `T2` inside `U2`
  have h6_2 : ([eB, H.core.mate eB, p2, H.core.mate p2, q2, H.core.mate q2] : List (Fin (3 * B))).Nodup ∧
      ∀ z ∈ ([eB, H.core.mate eB, p2, H.core.mate p2, q2, H.core.mate q2] : List (Fin (3 * B))), H.core.isInternalHalf U2 z = true := by
    have h0m0 : eB ≠ H.core.mate eB := (H.core.mate_ne eB).symm
    have h1m1 : p2 ≠ H.core.mate p2 := (H.core.mate_ne p2).symm
    have h2m2 : q2 ≠ H.core.mate q2 := (H.core.mate_ne q2).symm
    have h01 : eB ≠ p2 := fun e => hnd2'.1 ((congrArg vOf e).trans hc3)
    have h0m1 : eB ≠ H.core.mate p2 := fun e => hnd2'.2.1 (by change vOf eB = H.core.oppV p2; rw [e]; rfl)
    have h02 : eB ≠ q2 := fun e => hnd2'.2.1 (by change vOf eB = H.core.oppV p2; rw [e, hc4])
    have h0m2 : eB ≠ H.core.mate q2 := fun e => hnd2'.2.2.1 (by change vOf eB = H.core.oppV q2; rw [e]; rfl)
    have hm01 : H.core.mate eB ≠ p2 := Ne.symm hnb3
    have hm0m1 : H.core.mate eB ≠ H.core.mate p2 := fun e => h01 (by rw [← H.core.mate_inv eB, e, H.core.mate_inv])
    have hm02 : H.core.mate eB ≠ q2 := fun e => hnd2'.2.2.2.1 (by change H.core.oppV eB = H.core.oppV p2; rw [← hc4, ← e]; rfl)
    have hm0m2 : H.core.mate eB ≠ H.core.mate q2 := fun e => hnd2'.2.2.2.2.1 (by change H.core.oppV eB = H.core.oppV q2; exact congrArg vOf e)
    have h12 : p2 ≠ q2 := fun e => hnd2'.2.2.2.1 (hc3.symm.trans ((congrArg vOf e).trans hc4))
    have h1m2 : p2 ≠ H.core.mate q2 := fun e => hnd2'.2.2.2.2.1 (hc3.symm.trans (congrArg vOf e))
    have hm12 : H.core.mate p2 ≠ q2 := Ne.symm hnb4
    have hm1m2 : H.core.mate p2 ≠ H.core.mate q2 := fun e => h12 (by rw [← H.core.mate_inv p2, e, H.core.mate_inv])
    refine ⟨by simp [h0m0, h01, h0m1, h02, h0m2, hm01, hm0m1, hm02, hm0m2, h1m1, h12, h1m2, hm12, hm1m2, h2m2], ?_⟩
    intro z hz; unfold isInternalHalf U2 memBool
    have hv_eB : vOf eB = a2 := rfl
    have ho_eB' : H.core.oppV eB = b2 := rfl
    have ho_p2' : H.core.oppV p2 = x2 := rfl
    have ho_q2' : H.core.oppV q2 = y2 := rfl
    have hv_p2 : vOf p2 = b2 := hc3
    have hv_q2 : vOf q2 = x2 := hc4
    have ho_eB : H.core.oppV (H.core.mate eB) = a2 := by unfold oppV; rw [H.core.mate_inv]
    have ho_p2 : H.core.oppV (H.core.mate p2) = b2 := by unfold oppV; rw [H.core.mate_inv, hc3]
    have ho_q2 : H.core.oppV (H.core.mate q2) = x2 := by unfold oppV; rw [H.core.mate_inv, hc4]
    have hv_meB : vOf (H.core.mate eB) = b2 := rfl
    have hv_mp2 : vOf (H.core.mate p2) = x2 := rfl
    have hv_mq2 : vOf (H.core.mate q2) = y2 := rfl
    rcases List.mem_cons.mp hz with rfl | hz
    · simp [hv_eB, ho_eB']
    · rcases List.mem_cons.mp hz with rfl | hz
      · simp [hv_meB, ho_eB]
      · rcases List.mem_cons.mp hz with rfl | hz
        · simp [hv_p2, ho_p2']
        · rcases List.mem_cons.mp hz with rfl | hz
          · simp [hv_mp2, ho_p2]
          · rcases List.mem_cons.mp hz with rfl | hz
            · simp [hv_q2, ho_q2']
            · rcases List.mem_cons.mp hz with rfl | hz
              · simp [hv_mq2, ho_q2]
              · cases hz
  -- Step 1: `L(E0)` has cardinality `4`, so `L(U1) = L(U2)`!
  have hE0_int : ∀ z : Fin (3 * B), z ∈ ([h, H.core.mate h] : List (Fin (3 * B))) ↔
      z ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf E0) := by
    intro z; constructor
    · intro hz
      apply List.mem_filter.mpr; refine ⟨List.mem_finRange z, ?_⟩
      unfold isInternalHalf E0 memBool
      have ho_h : H.core.oppV (H.core.mate h) = vOf h := by unfold oppV; rw [H.core.mate_inv]
      have hv_mh : vOf (H.core.mate h) = H.core.oppV h := rfl
      rcases List.mem_cons.mp hz with rfl | hz
      · simp
      · rcases List.mem_cons.mp hz with rfl | hz
        · simp [hv_mh, ho_h]
        · cases hz
    · intro hz
      have hzE := (List.mem_filter.mp hz).2
      have hzU1 : H.core.isInternalHalf U1 z = true := by
        unfold isInternalHalf E0 memBool at hzE
        unfold isInternalHalf U1 memBool
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hzE ⊢
        have h1 := (hab1 (vOf z)).mpr hzE.1
        have h2 := (hab1 (H.core.oppV z)).mpr hzE.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 ⊢
        exact ⟨by grind, by grind⟩
      have hm := H.subset_internal_half_of_induced_tree U1 _ h6_1.1 h6_1.2 (by simpa using ht1.2.1) z hzU1
      unfold isInternalHalf E0 memBool at hzE
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hzE
      have hx1_notE : x1 ∉ ([vOf h, H.core.oppV h] : List (Fin B)) := fun hm' => by
        have := (hab1 x1).mpr hm'; simp at this; grind
      have hy1_notE : y1 ∉ ([vOf h, H.core.oppV h] : List (Fin B)) := fun hm' => by
        have := (hab1 y1).mpr hm'; simp at this; grind
      rcases List.mem_cons.mp hm with rfl | hm
      · rcases heA with rfl | rfl <;> simp
      · rcases List.mem_cons.mp hm with rfl | hm
        · rcases heA with rfl | rfl <;> simp [H.core.mate_inv]
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact False.elim (hx1_notE hzE.2)
          · rcases List.mem_cons.mp hm with rfl | hm
            · exact False.elim (hx1_notE hzE.1)
            · rcases List.mem_cons.mp hm with rfl | hm
              · exact False.elim (hy1_notE hzE.2)
              · rcases List.mem_cons.mp hm with rfl | hm
                · exact False.elim (hy1_notE hzE.1)
                · cases hm
  have hE0_tm : H.core.twiceInternalMarks E0 = 2 * H.core.marks h := by
    unfold twiceInternalMarks
    rw [← map_sum_eq_of_perm_nodup H.core.marks (by simp [(H.core.mate_ne h).symm]) ((List.nodup_finRange _).filter _) hE0_int]
    simp [H.core.marks_symm]; omega
  have hE0_sum : H.core.sumLoadU E0 = H.core.load (vOf h) + H.core.load (H.core.oppV h) := by
    unfold sumLoadU; rw [filter_memBool_sum (by simp [hv_ne_u]) H.core.load]; simp
  have hE0_c4 : subsetCard (H.incidentTerminals E0) = 4 := by
    have hc := H.incidentTerminals_card E0; rw [hE0_sum, hE0_tm] at hc; omega
  have hsubE1 : BitsInside (H.incidentTerminals U1) (H.incidentTerminals E0) :=
    H.incidentTerminals_mono (fun z hz => by
      unfold E0 memBool at hz; unfold U1 memBool; simp only [decide_eq_true_eq] at hz ⊢
      have := (hab1 z).mpr hz; simp at this ⊢; grind)
  have hsubE2 : BitsInside (H.incidentTerminals U2) (H.incidentTerminals E0) :=
    H.incidentTerminals_mono (fun z hz => by
      unfold E0 memBool at hz; unfold U2 memBool; simp only [decide_eq_true_eq] at hz ⊢
      have := (hab2 z).mpr hz; simp at this ⊢; grind)
  have hA_eq : H.incidentTerminals U1 = H.incidentTerminals U2 :=
    two_heptads_eq_of_common_ge_4 ht1.2.2.2 ht1.2.2.1 ht2.2.2.2 ht2.2.2.1 hsubE1 hsubE2 (by omega)
  -- Helper: `x2, y2 ∉ {vOf h, oppV h}` and `x1, y1 ∉ {vOf h, oppV h}`
  have hx1_notE : x1 ∉ ([vOf h, H.core.oppV h] : List (Fin B)) := fun hm' => by
    have := (hab1 x1).mpr hm'; simp at this; grind
  have hy1_notE : y1 ∉ ([vOf h, H.core.oppV h] : List (Fin B)) := fun hm' => by
    have := (hab1 y1).mpr hm'; simp at this; grind
  have hx2_notE : x2 ∉ ([vOf h, H.core.oppV h] : List (Fin B)) := fun hm' => by
    have := (hab2 x2).mpr hm'; simp at this; grind
  have hy2_notE : y2 ∉ ([vOf h, H.core.oppV h] : List (Fin B)) := fun hm' => by
    have := (hab2 y2).mpr hm'; simp at this; grind
  -- Case split on how `{x2, y2}` intersects `{x1, y1}`:
  -- (A) Both `x2, y2 ∈ {x1, y1}` (`U1 = U2`): forces `eA = eB ∧ p1 = p2 ∧ q1 = q2`, contradicting `hdiff`!
  -- (B) Exactly one of `x2, y2` lies in `{x1, y1}` (`|U1 ∪ U2| = 5`): gives `≥ 5` internal edges (`b ≤ 5`, `|L| = 7`, contradiction)!
  -- (C) Neither `x2` nor `y2` lies in `{x1, y1}` (`|U1 ∪ U2| = 6`): the `3` marks in `A \ L(E0)` require `≥ 2` cross-edges (`≥ 7` internal edges, `b ≤ 4`, contradiction)!
  have hU_union_c7 : subsetCard (H.incidentTerminals (fun z => U1 z || U2 z)) = 7 := by
    rw [H.incidentTerminals_eq_of_union_same U1 U2 hA_eq]; exact ht1.2.2.1
  by_cases hx2_in1 : x2 ∈ ([x1, y1] : List (Fin B))
  · by_cases hy2_in1 : y2 ∈ ([x1, y1] : List (Fin B))
    · -- Case (A): `x2, y2 ∈ {x1, y1}`, so `p2, q2` are BOTH internal half-edges of `U1`!
      have hp2_U1 : H.core.isInternalHalf U1 p2 = true := by
        unfold isInternalHalf U1 memBool
        have hb2_in : b2 ∈ ([a1, b1] : List (Fin B)) := (hab1 b2).mpr ((hab2 b2).mp (by simp))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb2_in hx2_in1
        simp only [Bool.and_eq_true, decide_eq_true_eq, hc3]
        exact ⟨by simp; grind, by simp [x2] at hx2_in1 ⊢; grind⟩
      have hq2_U1 : H.core.isInternalHalf U1 q2 = true := by
        unfold isInternalHalf U1 memBool
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2_in1 hy2_in1
        simp only [Bool.and_eq_true, decide_eq_true_eq, hc4]
        exact ⟨by simp [x2] at hx2_in1 ⊢; grind, by simp [y2] at hy2_in1 ⊢; grind⟩
      have hp2_mem := H.subset_internal_half_of_induced_tree U1 _ h6_1.1 h6_1.2 (by simpa using ht1.2.1) p2 hp2_U1
      have hq2_mem := H.subset_internal_half_of_induced_tree U1 _ h6_1.1 h6_1.2 (by simpa using ht1.2.1) q2 hq2_U1
      -- `p2` goes from `b2 ∈ {a1, b1}` to `x2 ∈ {x1, y1}`: the ONLY such half-edge among the 6 is `p1`!
      have hp2_eq : p2 = p1 := by
        rcases List.mem_cons.mp hp2_mem with h' | hp2_mem
        · exfalso; have : x2 = b1 := by change H.core.oppV p2 = _; rw [h']
          exact hx2_notE ((hab1 x2).mp (by simp [this]))
        · rcases List.mem_cons.mp hp2_mem with h' | hp2_mem
          · exfalso; have : x2 = a1 := by change H.core.oppV p2 = _; rw [h']; unfold oppV; rw [H.core.mate_inv]
            exact hx2_notE ((hab1 x2).mp (by simp [this]))
          · rcases List.mem_cons.mp hp2_mem with h' | hp2_mem
            · exact h'
            · rcases List.mem_cons.mp hp2_mem with h' | hp2_mem
              · exfalso; have : b2 = x1 := by change H.core.oppV eB = x1; rw [← hc3, h']; rfl
                exact hx1_notE ((hab2 b2).mp (by simp) |> fun hm => by rwa [← this])
              · rcases List.mem_cons.mp hp2_mem with h' | hp2_mem
                · exfalso; have : b2 = x1 := by change H.core.oppV eB = x1; rw [← hc3, h', hc2]
                  exact hx1_notE ((hab2 b2).mp (by simp) |> fun hm => by rwa [← this])
                · rcases List.mem_cons.mp hp2_mem with h' | hp2_mem
                  · exfalso; have : b2 = y1 := by change H.core.oppV eB = y1; rw [← hc3, h']; rfl
                    exact hy1_notE ((hab2 b2).mp (by simp) |> fun hm => by rwa [← this])
                  · cases hp2_mem
      have hb2_eq : b2 = b1 := by change H.core.oppV eB = H.core.oppV eA; rw [← hc3, hp2_eq, hc1]
      have heB_eq : eB = eA := by
        rcases heA with heA1 | heA1 <;> rcases heB with heB1 | heB1
        · exact heB1.trans heA1.symm
        · exfalso; have ho : H.core.oppV (H.core.mate h) = vOf h := by unfold oppV; rw [H.core.mate_inv]
          change H.core.oppV eB = H.core.oppV eA at hb2_eq; rw [heA1, heB1, ho] at hb2_eq; exact hv_ne_u hb2_eq
        · exfalso; have ho : H.core.oppV (H.core.mate h) = vOf h := by unfold oppV; rw [H.core.mate_inv]
          change H.core.oppV eB = H.core.oppV eA at hb2_eq; rw [heA1, heB1, ho] at hb2_eq; exact hv_ne_u hb2_eq.symm
        · exact heB1.trans heA1.symm
      have hq2_eq : q2 = q1 := by
        rcases List.mem_cons.mp hq2_mem with h' | hq2_mem
        · exfalso; have : y2 = b1 := by change H.core.oppV q2 = _; rw [h']
          exact hy2_notE ((hab1 y2).mp (by simp [this]))
        · rcases List.mem_cons.mp hq2_mem with h' | hq2_mem
          · exfalso; have : y2 = a1 := by change H.core.oppV q2 = _; rw [h']; unfold oppV; rw [H.core.mate_inv]
            exact hy2_notE ((hab1 y2).mp (by simp [this]))
          · rcases List.mem_cons.mp hq2_mem with h' | hq2_mem
            · exfalso; have : x2 = b1 := by change H.core.oppV p2 = H.core.oppV eA; rw [← hc4, h', hc1]
              exact hx2_notE ((hab1 x2).mp (by simp [this]))
            · rcases List.mem_cons.mp hq2_mem with h' | hq2_mem
              · exact False.elim (hnb4 (by rw [hp2_eq]; exact h'))
              · rcases List.mem_cons.mp hq2_mem with h' | hq2_mem
                · exact h'
                · rcases List.mem_cons.mp hq2_mem with h' | hq2_mem
                  · exfalso; have : x2 = y1 := by change H.core.oppV p2 = y1; rw [← hc4, h']; rfl
                    have hx21 : x2 = x1 := by change H.core.oppV p2 = H.core.oppV p1; rw [hp2_eq]
                    exact hnd1'.2.2.2.2.2 (hx21.symm.trans this)
                  · cases hq2_mem
      rcases hdiff with h' | h' | h'
      · exact h' heB_eq.symm
      · exact h' hp2_eq.symm
      · exact h' hq2_eq.symm
    · -- Case (B1): `x2 ∈ {x1, y1}` and `y2 ∉ {x1, y1}` -> `U5 = {a1, b1, x1, y1, y2}` (`|U5| = 5`)!
      let U5 := memBool [a1, b1, x1, y1, y2]
      have hy2_not1 : y2 ∉ ([a1, b1, x1, y1] : List (Fin B)) := by
        intro hm; rcases List.mem_cons.mp hm with h' | hm
        · exact hy2_notE ((hab1 y2).mp (by simp [h']))
        · rcases List.mem_cons.mp hm with h' | hm
          · exact hy2_notE ((hab1 y2).mp (by simp [h']))
          · exact hy2_in1 hm
      have hU5_nd : ([a1, b1, x1, y1, y2] : List (Fin B)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd1 hy2_not1 ⊢
        exact ⟨⟨hnd1.1.1, hnd1.1.2.1, hnd1.1.2.2, Ne.symm hy2_not1.1⟩,
               ⟨hnd1.2.1.1, hnd1.2.1.2, Ne.symm hy2_not1.2.1⟩,
               ⟨hnd1.2.2.1, Ne.symm hy2_not1.2.2.1⟩,
               Ne.symm hy2_not1.2.2.2, (by simp)⟩
      have hU5_eq : U5 = (fun z => U1 z || U2 z) := by
        funext z; unfold U5 U1 U2 memBool
        have ha2_1 : a2 ∈ ([a1, b1] : List (Fin B)) := (hab1 a2).mpr ((hab2 a2).mp (by simp))
        have hb2_1 : b2 ∈ ([a1, b1] : List (Fin B)) := (hab1 b2).mpr ((hab2 b2).mp (by simp))
        have ha1_2 : a1 ∈ ([a2, b2] : List (Fin B)) := (hab2 a1).mpr ((hab1 a1).mp (by simp))
        have hb1_2 : b1 ∈ ([a2, b2] : List (Fin B)) := (hab2 b1).mpr ((hab1 b1).mp (by simp))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2_1 hb2_1 ha1_2 hb1_2 hx2_in1
        by_cases h1 : z ∈ ([a1, b1, x1, y1] : List (Fin B))
        · have hz5 : z ∈ ([a1, b1, x1, y1, y2] : List (Fin B)) := by simp at h1 ⊢; grind
          simp [h1, hz5]
        · by_cases h2 : z ∈ ([a2, b2, x2, y2] : List (Fin B))
          · have hz5 : z ∈ ([a1, b1, x1, y1, y2] : List (Fin B)) := by simp at h2 ⊢; grind
            simp [h1, h2, hz5]
          · have hz5 : z ∉ ([a1, b1, x1, y1, y2] : List (Fin B)) := by simp at h1 h2 ⊢; grind
            simp [h1, h2, hz5]
      have hU5_c7 : subsetCard (H.incidentTerminals U5) = 7 := by
        rw [hU5_eq]; exact hU_union_c7
      by_cases hp2_in6 : p2 ∈ ([eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1] : List (Fin (3 * B)))
      · have hp2_eq : p2 = p1 := by
          rcases List.mem_cons.mp hp2_in6 with h' | hp2_in6
          · exfalso; exact hx2_notE ((hab1 x2).mp (by simp [show x2 = b1 by change H.core.oppV p2 = _; rw [h']]))
          · rcases List.mem_cons.mp hp2_in6 with h' | hp2_in6
            · exfalso; exact hx2_notE ((hab1 x2).mp (by simp [show x2 = a1 by change H.core.oppV p2 = _; rw [h']; unfold oppV; rw [H.core.mate_inv]]))
            · rcases List.mem_cons.mp hp2_in6 with h' | hp2_in6
              · exact h'
              · rcases List.mem_cons.mp hp2_in6 with h' | hp2_in6
                · exfalso; exact hx1_notE ((hab2 b2).mp (by simp) |> fun hm => by rwa [← (show b2 = x1 by change H.core.oppV eB = x1; rw [← hc3, h']; rfl)])
                · rcases List.mem_cons.mp hp2_in6 with h' | hp2_in6
                  · exfalso; exact hx1_notE ((hab2 b2).mp (by simp) |> fun hm => by rwa [← (show b2 = x1 by change H.core.oppV eB = x1; rw [← hc3, h', hc2])])
                  · rcases List.mem_cons.mp hp2_in6 with h' | hp2_in6
                    · exfalso; exact hy1_notE ((hab2 b2).mp (by simp) |> fun hm => by rwa [← (show b2 = y1 by change H.core.oppV eB = y1; rw [← hc3, h']; rfl)])
                    · cases hp2_in6
        have hwalk2 : H.core.load a2 + H.core.load b2 + H.core.load x2 ≤ H.core.marks eB + H.core.marks p2 + 5 := by
          have hmB : vOf (H.core.mate eB) = b2 := rfl
          have h0 := H.core.walk2_load_bound H.small_cluster_cuts b2
            (i := ⟨(H.core.mate eB).val % 3, by omega⟩) (j := ⟨p2.val % 3, by omega⟩)
            (fun heq => by
              have hval : (H.core.mate eB).val % 3 = p2.val % 3 := congrArg Fin.val heq
              have hv1 : (H.core.mate eB).val / 3 = b2.val := congrArg Fin.val hmB
              have hv2 : p2.val / 3 = b2.val := congrArg Fin.val hc3
              exact hnb3 (Fin.ext (by omega)))
          have he1 : heOf b2 ⟨(H.core.mate eB).val % 3, by omega⟩ = H.core.mate eB := Fin.ext (by
            have hv1 : (H.core.mate eB).val / 3 = b2.val := congrArg Fin.val hmB
            change 3 * b2.val + (H.core.mate eB).val % 3 = (H.core.mate eB).val; omega)
          have he2 : heOf b2 ⟨p2.val % 3, by omega⟩ = p2 := Fin.ext (by
            have hv2 : p2.val / 3 = b2.val := congrArg Fin.val hc3
            change 3 * b2.val + p2.val % 3 = p2.val; omega)
          rw [he1, he2, H.core.marks_symm eB] at h0
          have ho : H.core.oppV (H.core.mate eB) = a2 := by unfold oppV; rw [H.core.mate_inv]
          rw [ho] at h0; change H.core.load b2 + H.core.load a2 + H.core.load x2 ≤ _ at h0; omega
        have hy2_rem : 1 ≤ H.core.marks (otherTwoHe (H.core.mate q2)).1 + H.core.marks (otherTwoHe (H.core.mate q2)).2 := by
          have hl := H.load_eq_add_otherTwo (H.core.mate q2)
          have hv : vOf (H.core.mate q2) = y2 := rfl
          rw [hv, H.core.marks_symm q2] at hl
          change H.core.marks eB + H.core.marks p2 + H.core.marks q2 + 7 ≤
            H.core.load a2 + H.core.load b2 + H.core.load x2 + H.core.load y2 at hW2
          omega
        obtain ⟨f, hvf, hfnm, hfpos⟩ : ∃ f : Fin (3 * B), vOf f = y2 ∧ f ≠ H.core.mate q2 ∧ 1 ≤ H.core.marks f := by
          have hp := otherTwoHe_props (H.core.mate q2); dsimp only at hp
          by_cases h1 : 1 ≤ H.core.marks (otherTwoHe (H.core.mate q2)).1
          · exact ⟨(otherTwoHe (H.core.mate q2)).1, hp.1, hp.2.2.1, h1⟩
          · exact ⟨(otherTwoHe (H.core.mate q2)).2, hp.2.1, hp.2.2.2.1, by omega⟩
        have hf_ne_nil : H.edgeMarks f ≠ [] := fun hn => by have := H.edgeMarks_len f; rw [hn] at this; simp at this; omega
        let wt := (H.edgeMarks f).head hf_ne_nil
        have hwt_f : wt ∈ H.edgeMarks f := List.head_mem hf_ne_nil
        have hwt_U2 : H.incidentTerminals U2 wt = true :=
          (H.mem_incidentTerminals_iff U2 wt).mpr ⟨f, by unfold U2 memBool; simp [hvf], hwt_f⟩
        rw [← hA_eq] at hwt_U2
        obtain ⟨h', hU1_h', hwt_h'⟩ := (H.mem_incidentTerminals_iff U1 wt).mp hwt_U2
        have hf_ne_h' : f ≠ h' := fun e => by subst e; unfold U1 memBool at hU1_h'; simp only [decide_eq_true_eq] at hU1_h'; exact hy2_not1 (hvf ▸ hU1_h')
        have h'_eq_mf : h' = H.core.mate f := by
          rcases H.edgeMarks_disjoint f h' wt hwt_f hwt_h' with e | e
          · exact False.elim (hf_ne_h' e)
          · rw [e, H.core.mate_inv]
        have hopp_f_U1 : H.core.oppV f ∈ ([a1, b1, x1, y1] : List (Fin B)) := by
          unfold U1 memBool at hU1_h'; simp only [decide_eq_true_eq] at hU1_h'
          change vOf (H.core.mate f) ∈ _; rw [← h'_eq_mf]; exact hU1_h'
        -- `{q2, mate q2, f, mate f}` are 4 new internal half-edges disjoint from `U1`'s 6!
        have hnot6_of_y2 : ∀ z : Fin (3 * B), (vOf z = y2 ∨ H.core.oppV z = y2) →
            z ∉ ([eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1] : List (Fin (3 * B))) := fun z hz hm => by
          have hi := h6_1.2 z hm; unfold isInternalHalf U1 memBool at hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
          rcases hz with h' | h'
          · exact hy2_not1 (h' ▸ hi.1)
          · exact hy2_not1 (h' ▸ hi.2)
        have hf_ne_q2 : f ≠ q2 := fun e => hnd2'.2.2.2.2.2 (by change H.core.oppV p2 = y2; rw [← hc4, ← e, hvf])
        have hmf_ne_q2 : H.core.mate f ≠ q2 := fun e => hfnm (by rw [← H.core.mate_inv f, e])
        have hmf_ne_mq2 : H.core.mate f ≠ H.core.mate q2 := fun e => hf_ne_q2 (by rw [← H.core.mate_inv f, e, H.core.mate_inv])
        let ten := [q2, H.core.mate q2, f, H.core.mate f, eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1]
        have h10nd : ten.Nodup := by
          apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
          · simp [(H.core.mate_ne q2).symm, Ne.symm hf_ne_q2, Ne.symm hmf_ne_q2, hnot6_of_y2 q2 (Or.inr rfl)]
          · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
            · simp [Ne.symm hfnm, Ne.symm hmf_ne_mq2, hnot6_of_y2 (H.core.mate q2) (Or.inl rfl)]
            · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
              · simp [(H.core.mate_ne f).symm, hnot6_of_y2 f (Or.inl hvf)]
              · apply List.nodup_cons.mpr; refine ⟨hnot6_of_y2 (H.core.mate f) (Or.inr (by unfold oppV; rw [H.core.mate_inv, hvf])), h6_1.1⟩
        have h10sub : ∀ z ∈ ten, z ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U5) := by
          intro z hz; apply List.mem_filter.mpr; refine ⟨List.mem_finRange z, ?_⟩
          have hU1_5 : ∀ w, w ∈ ([a1, b1, x1, y1] : List (Fin B)) → U5 w = true := fun w hw => by rw [hU5_eq]; unfold U1 memBool; simp [hw]
          have hU2_5 : ∀ w, w ∈ ([a2, b2, x2, y2] : List (Fin B)) → U5 w = true := fun w hw => by rw [hU5_eq]; unfold U2 memBool; simp [hw]
          rcases List.mem_cons.mp hz with hz0 | hz
          · rw [hz0]; unfold isInternalHalf; simp [hc4, hU2_5 x2 (by simp), hU2_5 y2 (by simp), x2, y2]
          · rcases List.mem_cons.mp hz with hz0 | hz
            · rw [hz0]; unfold isInternalHalf
              have ho : H.core.oppV (H.core.mate q2) = x2 := by unfold oppV; rw [H.core.mate_inv, hc4]
              have hv : vOf (H.core.mate q2) = y2 := rfl
              simp [hv, ho, hU2_5 y2 (by simp), hU2_5 x2 (by simp)]
            · rcases List.mem_cons.mp hz with hz0 | hz
              · rw [hz0]; unfold isInternalHalf; simp [hvf, hU2_5 y2 (by simp), hU1_5 _ hopp_f_U1]
              · rcases List.mem_cons.mp hz with hz0 | hz
                · rw [hz0]; unfold isInternalHalf
                  have ho : H.core.oppV (H.core.mate f) = y2 := by unfold oppV; rw [H.core.mate_inv, hvf]
                  have hv : vOf (H.core.mate f) = H.core.oppV f := rfl
                  simp [hv, ho, hU1_5 _ hopp_f_U1, hU2_5 y2 (by simp)]
                · have hi := h6_1.2 z hz; unfold isInternalHalf U1 memBool at hi; unfold isInternalHalf
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
                  simp [hU1_5 _ hi.1, hU1_5 _ hi.2]
        have hge10 : 10 ≤ H.core.twiceInternalEdges U5 := by unfold twiceInternalEdges; simpa [ten] using nodup_subset_len_le h10nd h10sub
        have h3eq := H.core.three_sz_eq_internal_plus_boundary U5
        rw [filter_memBool_len hU5_nd] at h3eq; simp only [List.length_cons, List.length_nil] at h3eq
        have hfl := H.ordered_prefix_floor U5 H.core.marks (fun _ => Nat.le_refl _)
        change exactSizeFloor (subsetCard (H.incidentTerminals U5)) ≤ H.core.boundaryCap U5 at hfl
        rw [hU5_c7] at hfl
        have h6 : exactSizeFloor 7 = 6 := by decide
        rw [h6] at hfl; omega
      · -- `p2 ∉ U1`'s 6 half-edges AND `q2 ∉ U1`'s 6 half-edges (since `oppV q2 = y2 ∉ U1`) -> 10 internal half-edges directly!
        have hmp2_not6 : H.core.mate p2 ∉ ([eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1] : List (Fin (3 * B))) := by
          intro hm; apply hp2_in6
          rcases List.mem_cons.mp hm with h' | hm
          · have : p2 = H.core.mate eA := by rw [← H.core.mate_inv p2, h']
            simp [this]
          · rcases List.mem_cons.mp hm with h' | hm
            · have : p2 = eA := by rw [← H.core.mate_inv p2, h', H.core.mate_inv]
              simp [this]
            · rcases List.mem_cons.mp hm with h' | hm
              · have : p2 = H.core.mate p1 := by rw [← H.core.mate_inv p2, h']
                simp [this]
              · rcases List.mem_cons.mp hm with h' | hm
                · have : p2 = p1 := by rw [← H.core.mate_inv p2, h', H.core.mate_inv]
                  simp [this]
                · rcases List.mem_cons.mp hm with h' | hm
                  · have : p2 = H.core.mate q1 := by rw [← H.core.mate_inv p2, h']
                    simp [this]
                  · rcases List.mem_cons.mp hm with h' | hm
                    · have : p2 = q1 := by rw [← H.core.mate_inv p2, h', H.core.mate_inv]
                      simp [this]
                    · cases hm
        have hnot6_of_y2 : ∀ z : Fin (3 * B), (vOf z = y2 ∨ H.core.oppV z = y2) →
            z ∉ ([eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1] : List (Fin (3 * B))) := fun z hz hm => by
          have hi := h6_1.2 z hm; unfold isInternalHalf U1 memBool at hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
          rcases hz with h' | h'
          · exact hy2_not1 (h' ▸ hi.1)
          · exact hy2_not1 (h' ▸ hi.2)
        have hp2_ne_q2 : p2 ≠ q2 := fun e => hnd2'.2.2.2.1 (hc3.symm.trans ((congrArg vOf e).trans hc4))
        have hp2_ne_mq2 : p2 ≠ H.core.mate q2 := fun e => hnd2'.2.2.2.2.1 (hc3.symm.trans (congrArg vOf e))
        have hmp2_ne_mq2 : H.core.mate p2 ≠ H.core.mate q2 := fun e => hp2_ne_q2 (by rw [← H.core.mate_inv p2, e, H.core.mate_inv])
        let ten := [p2, H.core.mate p2, q2, H.core.mate q2, eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1]
        have h10nd : ten.Nodup := by
          apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
          · simp [(H.core.mate_ne p2).symm, hp2_ne_q2, hp2_ne_mq2, hp2_in6]
          · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
            · simp [Ne.symm hnb4, hmp2_ne_mq2, hmp2_not6]
            · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
              · simp [(H.core.mate_ne q2).symm, hnot6_of_y2 q2 (Or.inr rfl)]
              · apply List.nodup_cons.mpr; refine ⟨hnot6_of_y2 (H.core.mate q2) (Or.inl rfl), h6_1.1⟩
        have h10sub : ∀ z ∈ ten, z ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U5) := by
          intro z hz; apply List.mem_filter.mpr; refine ⟨List.mem_finRange z, ?_⟩
          have hU1_5 : ∀ w, w ∈ ([a1, b1, x1, y1] : List (Fin B)) → U5 w = true := fun w hw => by rw [hU5_eq]; unfold U1 memBool; simp [hw]
          have hU2_5 : ∀ w, w ∈ ([a2, b2, x2, y2] : List (Fin B)) → U5 w = true := fun w hw => by rw [hU5_eq]; unfold U2 memBool; simp [hw]
          rcases List.mem_cons.mp hz with hz0 | hz
          · rw [hz0]; unfold isInternalHalf; simp [hc3, hU2_5 b2 (by simp), hU2_5 x2 (by simp), b2, x2]
          · rcases List.mem_cons.mp hz with hz0 | hz
            · rw [hz0]; unfold isInternalHalf
              have ho : H.core.oppV (H.core.mate p2) = b2 := by unfold oppV; rw [H.core.mate_inv, hc3]
              have hv : vOf (H.core.mate p2) = x2 := rfl
              simp [hv, ho, hU2_5 x2 (by simp), hU2_5 b2 (by simp)]
            · rcases List.mem_cons.mp hz with hz0 | hz
              · rw [hz0]; unfold isInternalHalf; simp [hc4, hU2_5 x2 (by simp), hU2_5 y2 (by simp), x2, y2]
              · rcases List.mem_cons.mp hz with hz0 | hz
                · rw [hz0]; unfold isInternalHalf
                  have ho : H.core.oppV (H.core.mate q2) = x2 := by unfold oppV; rw [H.core.mate_inv, hc4]
                  have hv : vOf (H.core.mate q2) = y2 := rfl
                  simp [hv, ho, hU2_5 y2 (by simp), hU2_5 x2 (by simp)]
                · have hi := h6_1.2 z hz; unfold isInternalHalf U1 memBool at hi; unfold isInternalHalf
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
                  simp [hU1_5 _ hi.1, hU1_5 _ hi.2]
        have hge10 : 10 ≤ H.core.twiceInternalEdges U5 := by unfold twiceInternalEdges; simpa [ten] using nodup_subset_len_le h10nd h10sub
        have h3eq := H.core.three_sz_eq_internal_plus_boundary U5
        rw [filter_memBool_len hU5_nd] at h3eq; simp only [List.length_cons, List.length_nil] at h3eq
        have hfl := H.ordered_prefix_floor U5 H.core.marks (fun _ => Nat.le_refl _)
        change exactSizeFloor (subsetCard (H.incidentTerminals U5)) ≤ H.core.boundaryCap U5 at hfl
        rw [hU5_c7] at hfl
        have h6 : exactSizeFloor 7 = 6 := by decide
        rw [h6] at hfl; omega
  · by_cases hy2_in1 : y2 ∈ ([x1, y1] : List (Fin B))
    · -- Case (B2): `x2 ∉ {x1, y1}` and `y2 ∈ {x1, y1}` -> `U5 = {a1, b1, x1, y1, x2}` (`|U5| = 5`),
      -- and BOTH `p2` and `q2` are incident to `x2 ∉ U1`, so `{p2, mate p2, q2, mate q2}` are 4 new internal half-edges (`10` total -> `b ≤ 5`)!
      let U5 := memBool [a1, b1, x1, y1, x2]
      have hx2_not1 : x2 ∉ ([a1, b1, x1, y1] : List (Fin B)) := by
        intro hm; rcases List.mem_cons.mp hm with h' | hm
        · exact hx2_notE ((hab1 x2).mp (by simp [h']))
        · rcases List.mem_cons.mp hm with h' | hm
          · exact hx2_notE ((hab1 x2).mp (by simp [h']))
          · exact hx2_in1 hm
      have hU5_nd : ([a1, b1, x1, y1, x2] : List (Fin B)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd1 hx2_not1 ⊢
        exact ⟨⟨hnd1.1.1, hnd1.1.2.1, hnd1.1.2.2, Ne.symm hx2_not1.1⟩,
               ⟨hnd1.2.1.1, hnd1.2.1.2, Ne.symm hx2_not1.2.1⟩,
               ⟨hnd1.2.2.1, Ne.symm hx2_not1.2.2.1⟩,
               Ne.symm hx2_not1.2.2.2, (by simp)⟩
      have hU5_eq : U5 = (fun z => U1 z || U2 z) := by
        funext z; unfold U5 U1 U2 memBool
        have ha2_1 : a2 ∈ ([a1, b1] : List (Fin B)) := (hab1 a2).mpr ((hab2 a2).mp (by simp))
        have hb2_1 : b2 ∈ ([a1, b1] : List (Fin B)) := (hab1 b2).mpr ((hab2 b2).mp (by simp))
        have ha1_2 : a1 ∈ ([a2, b2] : List (Fin B)) := (hab2 a1).mpr ((hab1 a1).mp (by simp))
        have hb1_2 : b1 ∈ ([a2, b2] : List (Fin B)) := (hab2 b1).mpr ((hab1 b1).mp (by simp))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2_1 hb2_1 ha1_2 hb1_2 hy2_in1
        by_cases h1 : z ∈ ([a1, b1, x1, y1] : List (Fin B))
        · have hz5 : z ∈ ([a1, b1, x1, y1, x2] : List (Fin B)) := by simp at h1 ⊢; grind
          simp [h1, hz5]
        · by_cases h2 : z ∈ ([a2, b2, x2, y2] : List (Fin B))
          · have hz5 : z ∈ ([a1, b1, x1, y1, x2] : List (Fin B)) := by simp at h2 ⊢; grind
            simp [h1, h2, hz5]
          · have hz5 : z ∉ ([a1, b1, x1, y1, x2] : List (Fin B)) := by simp at h1 h2 ⊢; grind
            simp [h1, h2, hz5]
      have hU5_c7 : subsetCard (H.incidentTerminals U5) = 7 := by
        rw [hU5_eq]; exact hU_union_c7
      have hnot6_of_x2 : ∀ z : Fin (3 * B), (vOf z = x2 ∨ H.core.oppV z = x2) →
          z ∉ ([eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1] : List (Fin (3 * B))) := fun z hz hm => by
        have hi := h6_1.2 z hm; unfold isInternalHalf U1 memBool at hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        rcases hz with h' | h'
        · exact hx2_not1 (h' ▸ hi.1)
        · exact hx2_not1 (h' ▸ hi.2)
      have hp2_ne_q2 : p2 ≠ q2 := fun e => hnd2'.2.2.2.1 (hc3.symm.trans ((congrArg vOf e).trans hc4))
      have hp2_ne_mq2 : p2 ≠ H.core.mate q2 := fun e => hnd2'.2.2.2.2.1 (hc3.symm.trans (congrArg vOf e))
      have hmp2_ne_mq2 : H.core.mate p2 ≠ H.core.mate q2 := fun e => hp2_ne_q2 (by rw [← H.core.mate_inv p2, e, H.core.mate_inv])
      let ten := [p2, H.core.mate p2, q2, H.core.mate q2, eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1]
      have h10nd : ten.Nodup := by
        apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
        · simp [(H.core.mate_ne p2).symm, hp2_ne_q2, hp2_ne_mq2, hnot6_of_x2 p2 (Or.inr rfl)]
        · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
          · simp [Ne.symm hnb4, hmp2_ne_mq2, hnot6_of_x2 (H.core.mate p2) (Or.inl rfl)]
          · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
            · simp [(H.core.mate_ne q2).symm, hnot6_of_x2 q2 (Or.inl hc4)]
            · apply List.nodup_cons.mpr; refine ⟨hnot6_of_x2 (H.core.mate q2) (Or.inr (by unfold oppV; rw [H.core.mate_inv, hc4])), h6_1.1⟩
      have h10sub : ∀ z ∈ ten, z ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U5) := by
        intro z hz; apply List.mem_filter.mpr; refine ⟨List.mem_finRange z, ?_⟩
        have hU1_5 : ∀ w, w ∈ ([a1, b1, x1, y1] : List (Fin B)) → U5 w = true := fun w hw => by rw [hU5_eq]; unfold U1 memBool; simp [hw]
        have hU2_5 : ∀ w, w ∈ ([a2, b2, x2, y2] : List (Fin B)) → U5 w = true := fun w hw => by rw [hU5_eq]; unfold U2 memBool; simp [hw]
        rcases List.mem_cons.mp hz with hz0 | hz
        · rw [hz0]; unfold isInternalHalf; simp [hc3, hU2_5 b2 (by simp), hU2_5 x2 (by simp), b2, x2]
        · rcases List.mem_cons.mp hz with hz0 | hz
          · rw [hz0]; unfold isInternalHalf
            have ho : H.core.oppV (H.core.mate p2) = b2 := by unfold oppV; rw [H.core.mate_inv, hc3]
            have hv : vOf (H.core.mate p2) = x2 := rfl
            simp [hv, ho, hU2_5 x2 (by simp), hU2_5 b2 (by simp)]
          · rcases List.mem_cons.mp hz with hz0 | hz
            · rw [hz0]; unfold isInternalHalf; simp [hc4, hU2_5 x2 (by simp), hU2_5 y2 (by simp), x2, y2]
            · rcases List.mem_cons.mp hz with hz0 | hz
              · rw [hz0]; unfold isInternalHalf
                have ho : H.core.oppV (H.core.mate q2) = x2 := by unfold oppV; rw [H.core.mate_inv, hc4]
                have hv : vOf (H.core.mate q2) = y2 := rfl
                simp [hv, ho, hU2_5 y2 (by simp), hU2_5 x2 (by simp)]
              · have hi := h6_1.2 z hz; unfold isInternalHalf U1 memBool at hi; unfold isInternalHalf
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
                simp [hU1_5 _ hi.1, hU1_5 _ hi.2]
      have hge10 : 10 ≤ H.core.twiceInternalEdges U5 := by unfold twiceInternalEdges; simpa [ten] using nodup_subset_len_le h10nd h10sub
      have h3eq := H.core.three_sz_eq_internal_plus_boundary U5
      rw [filter_memBool_len hU5_nd] at h3eq; simp only [List.length_cons, List.length_nil] at h3eq
      have hfl := H.ordered_prefix_floor U5 H.core.marks (fun _ => Nat.le_refl _)
      change exactSizeFloor (subsetCard (H.incidentTerminals U5)) ≤ H.core.boundaryCap U5 at hfl
      rw [hU5_c7] at hfl
      have h6 : exactSizeFloor 7 = 6 := by decide
      rw [h6] at hfl; omega
    · -- Case (C): `{x1, y1}` and `{x2, y2}` are DISJOINT -> `U6 = {a1, b1, x1, y1, x2, y2}` (`|U6| = 6`)!
      -- The `3` distinct terminals in `L(U1) \ L(E0)` must each lie on a cross-edge between `{x1, y1}` and `{x2, y2}`,
      -- and since each edge has `≤ 2` marks, there exist AT LEAST `2` distinct cross-edges (`14` internal half-edges -> `b(U6) ≤ 4`)!
      let U6 := memBool [a1, b1, x1, y1, x2, y2]
      have hx2_not1 : x2 ∉ ([a1, b1, x1, y1] : List (Fin B)) := by
        intro hm; rcases List.mem_cons.mp hm with h' | hm
        · exact hx2_notE ((hab1 x2).mp (by simp [h']))
        · rcases List.mem_cons.mp hm with h' | hm
          · exact hx2_notE ((hab1 x2).mp (by simp [h']))
          · exact hx2_in1 hm
      have hy2_not1 : y2 ∉ ([a1, b1, x1, y1] : List (Fin B)) := by
        intro hm; rcases List.mem_cons.mp hm with h' | hm
        · exact hy2_notE ((hab1 y2).mp (by simp [h']))
        · rcases List.mem_cons.mp hm with h' | hm
          · exact hy2_notE ((hab1 y2).mp (by simp [h']))
          · exact hy2_in1 hm
      have hU6_nd : ([a1, b1, x1, y1, x2, y2] : List (Fin B)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd1 hx2_not1 hy2_not1 ⊢
        exact ⟨⟨hnd1.1.1, hnd1.1.2.1, hnd1.1.2.2, Ne.symm hx2_not1.1, Ne.symm hy2_not1.1⟩,
               ⟨hnd1.2.1.1, hnd1.2.1.2, Ne.symm hx2_not1.2.1, Ne.symm hy2_not1.2.1⟩,
               ⟨hnd1.2.2.1, Ne.symm hx2_not1.2.2.1, Ne.symm hy2_not1.2.2.1⟩,
               ⟨Ne.symm hx2_not1.2.2.2, Ne.symm hy2_not1.2.2.2⟩,
               hnd2'.2.2.2.2.2, (by simp)⟩
      have hU6_eq : U6 = (fun z => U1 z || U2 z) := by
        funext z; unfold U6 U1 U2 memBool
        have ha2_1 : a2 ∈ ([a1, b1] : List (Fin B)) := (hab1 a2).mpr ((hab2 a2).mp (by simp))
        have hb2_1 : b2 ∈ ([a1, b1] : List (Fin B)) := (hab1 b2).mpr ((hab2 b2).mp (by simp))
        have ha1_2 : a1 ∈ ([a2, b2] : List (Fin B)) := (hab2 a1).mpr ((hab1 a1).mp (by simp))
        have hb1_2 : b1 ∈ ([a2, b2] : List (Fin B)) := (hab2 b1).mpr ((hab1 b1).mp (by simp))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2_1 hb2_1 ha1_2 hb1_2
        by_cases h1 : z ∈ ([a1, b1, x1, y1] : List (Fin B))
        · have hz6 : z ∈ ([a1, b1, x1, y1, x2, y2] : List (Fin B)) := by simp at h1 ⊢; grind
          simp [h1, hz6]
        · by_cases h2 : z ∈ ([a2, b2, x2, y2] : List (Fin B))
          · have hz6 : z ∈ ([a1, b1, x1, y1, x2, y2] : List (Fin B)) := by simp at h2 ⊢; grind
            simp [h1, h2, hz6]
          · have hz6 : z ∉ ([a1, b1, x1, y1, x2, y2] : List (Fin B)) := by simp at h1 h2 ⊢; grind
            simp [h1, h2, hz6]
      have hU6_c7 : subsetCard (H.incidentTerminals U6) = 7 := by
        rw [hU6_eq]; exact hU_union_c7
      -- Extract the 3 terminals in `extW = wires.filter (fun w => U1_L w && !E0_L w)`
      let extPred : Wire → Bool := fun w => H.incidentTerminals U1 w && !H.incidentTerminals E0 w
      have hext_card : (wires.filter extPred).length = 3 := by
        have hadd : ∀ l : List Wire,
            (l.filter (H.incidentTerminals U1)).length =
            (l.filter (H.incidentTerminals E0)).length + (l.filter extPred).length := by
          intro l; induction l with
          | nil => simp
          | cons w ws ih =>
            simp only [List.filter_cons, extPred]
            cases hU : H.incidentTerminals U1 w
            · have hE : H.incidentTerminals E0 w = false := hsubE1 w hU
              simp [hE]; exact ih
            · cases hE : H.incidentTerminals E0 w
              · simp only [extPred, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢; omega
              · simp only [extPred, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢; omega
        have hfull := hadd wires
        change subsetCard (H.incidentTerminals U1) = subsetCard (H.incidentTerminals E0) + (wires.filter extPred).length at hfull
        rw [ht1.2.2.1, hE0_c4] at hfull; omega
      -- Every `w` with `extPred w = true` lies on a cross-edge `c` from `{x1, y1}` to `{x2, y2}`!
      have hcross_of_w : ∀ w : Wire, extPred w = true →
          ∃ c : Fin (3 * B), vOf c ∈ ([x1, y1] : List (Fin B)) ∧ H.core.oppV c ∈ ([x2, y2] : List (Fin B)) ∧ w ∈ H.edgeMarks c := by
        intro w hw
        obtain ⟨hw1, hnotE⟩ := (Bool.and_eq_true _ _).mp hw
        have hwE_f : H.incidentTerminals E0 w = false := by cases h' : H.incidentTerminals E0 w <;> simp_all
        obtain ⟨c1, hc1_U1, hwc1⟩ := (H.mem_incidentTerminals_iff U1 w).mp hw1
        have hw2 : H.incidentTerminals U2 w = true := hA_eq ▸ hw1
        obtain ⟨c2, hc2_U2, hwc2⟩ := (H.mem_incidentTerminals_iff U2 w).mp hw2
        have hc1_xy : vOf c1 ∈ ([x1, y1] : List (Fin B)) := by
          unfold U1 memBool at hc1_U1; simp only [decide_eq_true_eq] at hc1_U1
          rcases List.mem_cons.mp hc1_U1 with h' | hc1_U1
          · exfalso; have := (H.mem_incidentTerminals_iff E0 w).mpr ⟨c1, by unfold E0 memBool; simp [(hab1 (vOf c1)).mp (by simp [h'])], hwc1⟩
            rw [hwE_f] at this; cases this
          · rcases List.mem_cons.mp hc1_U1 with h' | hc1_U1
            · exfalso; have := (H.mem_incidentTerminals_iff E0 w).mpr ⟨c1, by unfold E0 memBool; simp [(hab1 (vOf c1)).mp (by simp [h'])], hwc1⟩
              rw [hwE_f] at this; cases this
            · exact hc1_U1
        have hc2_xy : vOf c2 ∈ ([x2, y2] : List (Fin B)) := by
          unfold U2 memBool at hc2_U2; simp only [decide_eq_true_eq] at hc2_U2
          rcases List.mem_cons.mp hc2_U2 with h' | hc2_U2
          · exfalso; have := (H.mem_incidentTerminals_iff E0 w).mpr ⟨c2, by unfold E0 memBool; simp [(hab2 (vOf c2)).mp (by simp [h'])], hwc2⟩
            rw [hwE_f] at this; cases this
          · rcases List.mem_cons.mp hc2_U2 with h' | hc2_U2
            · exfalso; have := (H.mem_incidentTerminals_iff E0 w).mpr ⟨c2, by unfold E0 memBool; simp [(hab2 (vOf c2)).mp (by simp [h'])], hwc2⟩
              rw [hwE_f] at this; cases this
            · exact hc2_U2
        have hc1_ne_c2 : c1 ≠ c2 := fun e => by
          rw [e] at hc1_xy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2_xy
          rcases hc2_xy with h' | h'
          · exact hx2_in1 (h' ▸ hc1_xy)
          · exact hy2_in1 (h' ▸ hc1_xy)
        have hc2_eq : c2 = H.core.mate c1 := by
          rcases H.edgeMarks_disjoint c1 c2 w hwc1 hwc2 with e | e
          · exact False.elim (hc1_ne_c2 e)
          · rw [e, H.core.mate_inv]
        exact ⟨c1, hc1_xy, by change vOf (H.core.mate c1) ∈ _; rw [← hc2_eq]; exact hc2_xy, hwc1⟩
      -- Pick 3 distinct wires `wA, wB, wC` in `wires.filter extPred` -> their 3 cross-edges cannot all be identical (`marks ≤ 2`)!
      have hex2_cross : ∃ cA cB : Fin (3 * B), cA ≠ cB ∧
          vOf cA ∈ ([x1, y1] : List (Fin B)) ∧ H.core.oppV cA ∈ ([x2, y2] : List (Fin B)) ∧
          vOf cB ∈ ([x1, y1] : List (Fin B)) ∧ H.core.oppV cB ∈ ([x2, y2] : List (Fin B)) := by
        have hndW : (wires.filter extPred).Nodup := (List.nodup_finRange 23).filter _
        cases hL : wires.filter extPred with
        | nil => rw [hL] at hext_card; simp at hext_card
        | cons wA r1 =>
          cases r1 with
          | nil => rw [hL] at hext_card; simp at hext_card
          | cons wB r2 =>
            cases r2 with
            | nil => rw [hL] at hext_card; simp at hext_card
            | cons wC r3 =>
              rw [hL] at hndW
              have hA_p : extPred wA = true := (List.mem_filter.mp (by rw [hL]; simp)).2
              have hB_p : extPred wB = true := (List.mem_filter.mp (by rw [hL]; simp)).2
              have hC_p : extPred wC = true := (List.mem_filter.mp (by rw [hL]; simp)).2
              obtain ⟨cA, hcA1, hcA2, hwA⟩ := hcross_of_w wA hA_p
              obtain ⟨cB, hcB1, hcB2, hwB⟩ := hcross_of_w wB hB_p
              obtain ⟨cC, hcC1, hcC2, hwC⟩ := hcross_of_w wC hC_p
              by_cases hAB : cA = cB
              · by_cases hAC : cA = cC
                · exfalso
                  subst hAB; subst hAC
                  have h3nd : ([wA, wB, wC] : List Wire).Nodup := by
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndW ⊢
                    exact ⟨⟨hndW.1.1, hndW.1.2.1⟩, hndW.2.1.1, (by simp)⟩
                  have hsub3 : ∀ w ∈ ([wA, wB, wC] : List Wire), w ∈ H.edgeMarks cA := by
                    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
                    · exact hwA
                    · rcases List.mem_cons.mp hw with rfl | hw
                      · exact hwB
                      · rcases List.mem_cons.mp hw with rfl | hw
                        · exact hwC
                        · cases hw
                  have hle := nodup_subset_len_le h3nd hsub3
                  rw [H.edgeMarks_len cA] at hle
                  have h2 := H.core.marks_le_two cA
                  simp at hle; omega
                · exact ⟨cA, cC, hAC, hcA1, hcA2, hcC1, hcC2⟩
              · exact ⟨cA, cB, hAB, hcA1, hcA2, hcB1, hcB2⟩
      obtain ⟨cA, cB, hcAB, hcA1, hcA2, hcB1, hcB2⟩ := hex2_cross
      -- Build the 14 pairwise distinct internal half-edges of `U6`:
      -- `[cA, mate cA, cB, mate cB, p2, mate p2, q2, mate q2, eA, mate eA, p1, mate p1, q1, mate q1]`!
      have hdisj_xy : ∀ z, z ∈ ([x1, y1] : List (Fin B)) → z ∈ ([x2, y2] : List (Fin B)) → False := fun z h1 h2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact hx2_in1 h1
        · exact hy2_in1 h1
      have hnot6_of_xy2 : ∀ z : Fin (3 * B), (vOf z ∈ ([x2, y2] : List (Fin B)) ∨ H.core.oppV z ∈ ([x2, y2] : List (Fin B))) →
          z ∉ ([eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1] : List (Fin (3 * B))) := fun z hz hm => by
        have hi := h6_1.2 z hm; unfold isInternalHalf U1 memBool at hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        rcases hz with h' | h'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
          rcases h' with e | e
          · exact hx2_not1 (e ▸ hi.1)
          · exact hy2_not1 (e ▸ hi.1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
          rcases h' with e | e
          · exact hx2_not1 (e ▸ hi.2)
          · exact hy2_not1 (e ▸ hi.2)
      have hnot4_of_xy1 : ∀ z : Fin (3 * B), (vOf z ∈ ([x1, y1] : List (Fin B)) ∨ H.core.oppV z ∈ ([x1, y1] : List (Fin B))) →
          z ∉ ([p2, H.core.mate p2, q2, H.core.mate q2] : List (Fin (3 * B))) := fun z hz hm => by
        have hi := h6_2.2 z (by simp [hm]); unfold isInternalHalf U2 memBool at hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        have hxy1_notU2 : ∀ w, w ∈ ([x1, y1] : List (Fin B)) → w ∉ ([a2, b2, x2, y2] : List (Fin B)) := fun w hw hm' => by
          rcases List.mem_cons.mp hm' with rfl | hm'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with h' | h'
            · exact hx1_notE ((hab2 a2).mp (by simp) |> fun hm2 => by rwa [← h'])
            · exact hy1_notE ((hab2 a2).mp (by simp) |> fun hm2 => by rwa [← h'])
          · rcases List.mem_cons.mp hm' with rfl | hm'
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with h' | h'
              · exact hx1_notE ((hab2 b2).mp (by simp) |> fun hm2 => by rwa [← h'])
              · exact hy1_notE ((hab2 b2).mp (by simp) |> fun hm2 => by rwa [← h'])
            · exact hdisj_xy w hw hm'
        rcases hz with h' | h'
        · exact hxy1_notU2 _ h' hi.1
        · exact hxy1_notU2 _ h' hi.2
      have hcA_ne_mB : cA ≠ H.core.mate cB := fun e => hdisj_xy (vOf cA) hcA1 (by rw [e]; exact hcB2)
      have hmA_ne_cB : H.core.mate cA ≠ cB := fun e => hdisj_xy (vOf cB) hcB1 (by rw [← e]; exact hcA2)
      have hmA_ne_mB : H.core.mate cA ≠ H.core.mate cB := fun e => hcAB (by rw [← H.core.mate_inv cA, e, H.core.mate_inv])
      have hp2_ne_q2 : p2 ≠ q2 := fun e => hnd2'.2.2.2.1 (hc3.symm.trans ((congrArg vOf e).trans hc4))
      have hp2_ne_mq2 : p2 ≠ H.core.mate q2 := fun e => hnd2'.2.2.2.2.1 (hc3.symm.trans (congrArg vOf e))
      have hmp2_ne_mq2 : H.core.mate p2 ≠ H.core.mate q2 := fun e => hp2_ne_q2 (by rw [← H.core.mate_inv p2, e, H.core.mate_inv])
      let l14 := [cA, H.core.mate cA, cB, H.core.mate cB, p2, H.core.mate p2, q2, H.core.mate q2,
                  eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1]
      have h14nd : l14.Nodup := by
        have h10nd : ([p2, H.core.mate p2, q2, H.core.mate q2, eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1] : List (Fin (3 * B))).Nodup := by
          apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
          · simp [(H.core.mate_ne p2).symm, hp2_ne_q2, hp2_ne_mq2, hnot6_of_xy2 p2 (Or.inr (by change H.core.oppV p2 ∈ _; simp [x2]))]
          · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
            · simp [Ne.symm hnb4, hmp2_ne_mq2, hnot6_of_xy2 (H.core.mate p2) (Or.inl (by change vOf (H.core.mate p2) ∈ _; simp [x2, oppV]))]
            · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
              · simp [(H.core.mate_ne q2).symm, hnot6_of_xy2 q2 (Or.inl (by rw [hc4]; simp [x2]))]
              · apply List.nodup_cons.mpr; refine ⟨hnot6_of_xy2 (H.core.mate q2) (Or.inl (by change vOf (H.core.mate q2) ∈ _; simp [y2, oppV])), h6_1.1⟩
        have hnot10 : ∀ z : Fin (3 * B),
            (vOf z ∈ ([x1, y1] : List (Fin B)) ∧ H.core.oppV z ∈ ([x2, y2] : List (Fin B)) ∨
             vOf z ∈ ([x2, y2] : List (Fin B)) ∧ H.core.oppV z ∈ ([x1, y1] : List (Fin B))) →
            z ∉ ([p2, H.core.mate p2, q2, H.core.mate q2, eA, H.core.mate eA, p1, H.core.mate p1, q1, H.core.mate q1] : List (Fin (3 * B))) := by
          intro z hz hm
          rcases List.mem_cons.mp hm with hz0 | hm
          · exact hnot4_of_xy1 z (by rcases hz with ⟨h1, _⟩ | ⟨_, h1⟩; exact Or.inl h1; exact Or.inr h1) (by simp [hz0])
          · rcases List.mem_cons.mp hm with hz0 | hm
            · exact hnot4_of_xy1 z (by rcases hz with ⟨h1, _⟩ | ⟨_, h1⟩; exact Or.inl h1; exact Or.inr h1) (by simp [hz0])
            · rcases List.mem_cons.mp hm with hz0 | hm
              · exact hnot4_of_xy1 z (by rcases hz with ⟨h1, _⟩ | ⟨_, h1⟩; exact Or.inl h1; exact Or.inr h1) (by simp [hz0])
              · rcases List.mem_cons.mp hm with hz0 | hm
                · exact hnot4_of_xy1 z (by rcases hz with ⟨h1, _⟩ | ⟨_, h1⟩; exact Or.inl h1; exact Or.inr h1) (by simp [hz0])
                · exact hnot6_of_xy2 z (by rcases hz with ⟨_, h2⟩ | ⟨h2, _⟩; exact Or.inr h2; exact Or.inl h2) hm
        apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
        · have hn := hnot10 cA (Or.inl ⟨hcA1, hcA2⟩)
          simp only [List.mem_cons, not_or] at hn ⊢
          exact ⟨(H.core.mate_ne cA).symm, hcAB, hcA_ne_mB, hn⟩
        · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
          · have hn := hnot10 (H.core.mate cA) (Or.inr ⟨hcA2, by unfold oppV; rw [H.core.mate_inv]; exact hcA1⟩)
            simp only [List.mem_cons, not_or] at hn ⊢
            exact ⟨hmA_ne_cB, hmA_ne_mB, hn⟩
          · apply List.nodup_cons.mpr; refine ⟨?_, ?_⟩
            · have hn := hnot10 cB (Or.inl ⟨hcB1, hcB2⟩)
              simp only [List.mem_cons, not_or] at hn ⊢
              exact ⟨(H.core.mate_ne cB).symm, hn⟩
            · apply List.nodup_cons.mpr
              exact ⟨hnot10 (H.core.mate cB) (Or.inr ⟨hcB2, by unfold oppV; rw [H.core.mate_inv]; exact hcB1⟩), h10nd⟩
      have h14sub : ∀ z ∈ l14, z ∈ (List.finRange (3 * B)).filter (H.core.isInternalHalf U6) := by
        intro z hz; apply List.mem_filter.mpr; refine ⟨List.mem_finRange z, ?_⟩
        have hU1_6 : ∀ w, w ∈ ([a1, b1, x1, y1] : List (Fin B)) → U6 w = true := fun w hw => by rw [hU6_eq]; unfold U1 memBool; simp [hw]
        have hU2_6 : ∀ w, w ∈ ([a2, b2, x2, y2] : List (Fin B)) → U6 w = true := fun w hw => by rw [hU6_eq]; unfold U2 memBool; simp [hw]
        have hxy1_6 : ∀ w, w ∈ ([x1, y1] : List (Fin B)) → U6 w = true := fun w hw => hU1_6 w (by simp [hw])
        have hxy2_6 : ∀ w, w ∈ ([x2, y2] : List (Fin B)) → U6 w = true := fun w hw => hU2_6 w (by simp [hw])
        rcases List.mem_cons.mp hz with hz0 | hz
        · rw [hz0]; unfold isInternalHalf; simp [hxy1_6 _ hcA1, hxy2_6 _ hcA2]
        · rcases List.mem_cons.mp hz with hz0 | hz
          · rw [hz0]; unfold isInternalHalf
            have ho : H.core.oppV (H.core.mate cA) = vOf cA := by unfold oppV; rw [H.core.mate_inv]
            have hv : vOf (H.core.mate cA) = H.core.oppV cA := rfl
            simp [hv, ho, hxy2_6 _ hcA2, hxy1_6 _ hcA1]
          · rcases List.mem_cons.mp hz with hz0 | hz
            · rw [hz0]; unfold isInternalHalf; simp [hxy1_6 _ hcB1, hxy2_6 _ hcB2]
            · rcases List.mem_cons.mp hz with hz0 | hz
              · rw [hz0]; unfold isInternalHalf
                have ho : H.core.oppV (H.core.mate cB) = vOf cB := by unfold oppV; rw [H.core.mate_inv]
                have hv : vOf (H.core.mate cB) = H.core.oppV cB := rfl
                simp [hv, ho, hxy2_6 _ hcB2, hxy1_6 _ hcB1]
              · rcases List.mem_cons.mp hz with hz0 | hz
                · rw [hz0]; unfold isInternalHalf; simp [hc3, hU2_6 b2 (by simp), hU2_6 x2 (by simp), b2, x2]
                · rcases List.mem_cons.mp hz with hz0 | hz
                  · rw [hz0]; unfold isInternalHalf
                    have ho : H.core.oppV (H.core.mate p2) = b2 := by unfold oppV; rw [H.core.mate_inv, hc3]
                    have hv : vOf (H.core.mate p2) = x2 := rfl
                    simp [hv, ho, hU2_6 x2 (by simp), hU2_6 b2 (by simp)]
                  · rcases List.mem_cons.mp hz with hz0 | hz
                    · rw [hz0]; unfold isInternalHalf; simp [hc4, hU2_6 x2 (by simp), hU2_6 y2 (by simp), x2, y2]
                    · rcases List.mem_cons.mp hz with hz0 | hz
                      · rw [hz0]; unfold isInternalHalf
                        have ho : H.core.oppV (H.core.mate q2) = x2 := by unfold oppV; rw [H.core.mate_inv, hc4]
                        have hv : vOf (H.core.mate q2) = y2 := rfl
                        simp [hv, ho, hU2_6 y2 (by simp), hU2_6 x2 (by simp)]
                      · have hi := h6_1.2 z hz; unfold isInternalHalf U1 memBool at hi; unfold isInternalHalf
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
                        simp [hU1_6 _ hi.1, hU1_6 _ hi.2]
      have hge14 : 14 ≤ H.core.twiceInternalEdges U6 := by unfold twiceInternalEdges; simpa [l14] using nodup_subset_len_le h14nd h14sub
      have h3eq := H.core.three_sz_eq_internal_plus_boundary U6
      rw [filter_memBool_len hU6_nd] at h3eq; simp only [List.length_cons, List.length_nil] at h3eq
      have hfl := H.ordered_prefix_floor U6 H.core.marks (fun _ => Nat.le_refl _)
      change exactSizeFloor (subsetCard (H.incidentTerminals U6)) ≤ H.core.boundaryCap U6 at hfl
      rw [hU6_c7] at hfl
      have h6 : exactSizeFloor 7 = 6 := by decide
      rw [h6] at hfl; omega

/-- **Unique High Path Extension of a Saturated Edge (`EXP-071` §1.4)**:
    For every half-edge `h` (including self-loops), `highExtCount h + highExtCount (mate h) ≤ 1`. -/
theorem unique_high_ext_of_saturated_edge {B : Nat} (H : LabeledCore B) (h : Fin (3 * B)) :
    H.highExtCount h + H.highExtCount (H.core.mate h) ≤ 1 := by
  unfold highExtCount
  rw [H.isSat_mate]
  cases hsat_b : H.isSat h
  · simp
  · simp only [↓reduceIte]
    have hsat : H.core.load (vOf h) + H.core.load (H.core.oppV h) = H.core.marks h + 4 := by
      unfold isSat at hsat_b; exact of_decide_eq_true hsat_b
    let p1 := (otherTwoHe h).1; let p2 := (otherTwoHe h).2
    let e1A := (otherTwoHe (H.core.mate p1)).1; let e1B := (otherTwoHe (H.core.mate p1)).2
    let e2A := (otherTwoHe (H.core.mate p2)).1; let e2B := (otherTwoHe (H.core.mate p2)).2
    let q1 := (otherTwoHe (H.core.mate h)).1; let q2 := (otherTwoHe (H.core.mate h)).2
    let f1A := (otherTwoHe (H.core.mate q1)).1; let f1B := (otherTwoHe (H.core.mate q1)).2
    let f2A := (otherTwoHe (H.core.mate q2)).1; let f2B := (otherTwoHe (H.core.mate q2)).2
    have hp := otherTwoHe_props h
    have he1 := otherTwoHe_props (H.core.mate p1)
    have he2 := otherTwoHe_props (H.core.mate p2)
    have hq := otherTwoHe_props (H.core.mate h)
    have hf1 := otherTwoHe_props (H.core.mate q1)
    have hf2 := otherTwoHe_props (H.core.mate q2)
    dsimp only at hp he1 he2 hq hf1 hf2
    have hmkW : ∀ (eA p q : Fin (3 * B)), (eA = h ∨ eA = H.core.mate h) →
        4 + H.res p + H.res q ≥ 7 →
        H.core.marks eA + H.core.marks p + H.core.marks q + 7 ≤
          H.core.load (vOf eA) + H.core.load (H.core.oppV eA) + H.core.load (H.core.oppV p) + H.core.load (H.core.oppV q) := by
      clear hp he1 he2 hq hf1 hf2
      intro eA p q heA hge
      have hmp := H.core.marks_le_opp_load p
      have hmq := H.core.marks_le_opp_load q
      unfold res at hge
      rcases heA with rfl | rfl
      · omega
      · have ho : H.core.oppV (H.core.mate h) = vOf h := by unfold oppV; rw [H.core.mate_inv]
        have hv : vOf (H.core.mate h) = H.core.oppV h := rfl
        rw [ho, hv, H.core.marks_symm h]; omega
    have hne_mh : H.core.mate h ≠ h := H.core.mate_ne h
    have ho_mh : H.core.oppV (H.core.mate h) = vOf h := by unfold oppV; rw [H.core.mate_inv]
    -- Helper calling `sat_two_high_exts_false` for any two of the 8 extensions (4 on side `vOf h`, 4 on side `oppV h`)
    have hc_s1 : ∀ (pa qa pb qb : Fin (3 * B)),
        vOf pa = vOf h → pa ≠ h → vOf qa = H.core.oppV pa → qa ≠ H.core.mate pa →
        vOf pb = vOf h → pb ≠ h → vOf qb = H.core.oppV pb → qb ≠ H.core.mate pb →
        (pa ≠ pb ∨ qa ≠ qb) →
        4 + H.res pa + H.res qa ≥ 7 → 4 + H.res pb + H.res qb ≥ 7 → False := by
      intro pa qa pb qb h1 h2 h3 h4 h5 h6 h7 h8 hd hg1 hg2
      exact H.sat_two_high_exts_false h (H.core.mate h) pa qa (H.core.mate h) pb qb hsat
        (Or.inr rfl) (Or.inr rfl)
        (by rw [ho_mh]; exact h1) (by rw [H.core.mate_inv]; exact h2) h3 h4
        (by rw [ho_mh]; exact h5) (by rw [H.core.mate_inv]; exact h6) h7 h8
        (Or.inr hd) (hmkW _ pa qa (Or.inr rfl) hg1) (hmkW _ pb qb (Or.inr rfl) hg2)
    have hc_s2 : ∀ (pa qa pb qb : Fin (3 * B)),
        vOf pa = H.core.oppV h → pa ≠ H.core.mate h → vOf qa = H.core.oppV pa → qa ≠ H.core.mate pa →
        vOf pb = H.core.oppV h → pb ≠ H.core.mate h → vOf qb = H.core.oppV pb → qb ≠ H.core.mate pb →
        (pa ≠ pb ∨ qa ≠ qb) →
        4 + H.res pa + H.res qa ≥ 7 → 4 + H.res pb + H.res qb ≥ 7 → False := by
      intro pa qa pb qb h1 h2 h3 h4 h5 h6 h7 h8 hd hg1 hg2
      exact H.sat_two_high_exts_false h h pa qa h pb qb hsat
        (Or.inl rfl) (Or.inl rfl) h1 h2 h3 h4 h5 h6 h7 h8
        (Or.inr hd) (hmkW _ pa qa (Or.inl rfl) hg1) (hmkW _ pb qb (Or.inl rfl) hg2)
    have hc_cross : ∀ (pa qa pb qb : Fin (3 * B)),
        vOf pa = vOf h → pa ≠ h → vOf qa = H.core.oppV pa → qa ≠ H.core.mate pa →
        vOf pb = H.core.oppV h → pb ≠ H.core.mate h → vOf qb = H.core.oppV pb → qb ≠ H.core.mate pb →
        4 + H.res pa + H.res qa ≥ 7 → 4 + H.res pb + H.res qb ≥ 7 → False := by
      intro pa qa pb qb h1 h2 h3 h4 h5 h6 h7 h8 hg1 hg2
      exact H.sat_two_high_exts_false h (H.core.mate h) pa qa h pb qb hsat
        (Or.inr rfl) (Or.inl rfl)
        (by rw [ho_mh]; exact h1) (by rw [H.core.mate_inv]; exact h2) h3 h4
        h5 h6 h7 h8 (Or.inl hne_mh)
        (hmkW _ pa qa (Or.inr rfl) hg1) (hmkW _ pb qb (Or.inl rfl) hg2)
    -- Show each side is `≤ 1` cleanly via the 6 pairwise contradictions, and they cannot both be `≥ 1`!
    have h4_le1 : ∀ (x1 x2 x3 x4 : Nat),
        ¬(x1 ≥ 7 ∧ x2 ≥ 7) → ¬(x1 ≥ 7 ∧ x3 ≥ 7) → ¬(x1 ≥ 7 ∧ x4 ≥ 7) →
        ¬(x2 ≥ 7 ∧ x3 ≥ 7) → ¬(x2 ≥ 7 ∧ x4 ≥ 7) → ¬(x3 ≥ 7 ∧ x4 ≥ 7) →
        countGe7Four x1 x2 x3 x4 ≤ 1 := by
      intro x1 x2 x3 x4 c12 c13 c14 c23 c24 c34
      unfold countGe7Four; split <;> split <;> split <;> split <;> omega
    have hL1 : countGe7Four (4 + H.res p1 + H.res e1A) (4 + H.res p1 + H.res e1B)
                            (4 + H.res p2 + H.res e2A) (4 + H.res p2 + H.res e2B) ≤ 1 :=
      h4_le1 _ _ _ _
        (fun ⟨a, b⟩ => hc_s1 p1 e1A p1 e1B hp.1 hp.2.2.1 he1.1 he1.2.2.1 hp.1 hp.2.2.1 he1.2.1 he1.2.2.2.1 (Or.inr he1.2.2.2.2.1) a b)
        (fun ⟨a, b⟩ => hc_s1 p1 e1A p2 e2A hp.1 hp.2.2.1 he1.1 he1.2.2.1 hp.2.1 hp.2.2.2.1 he2.1 he2.2.2.1 (Or.inl hp.2.2.2.2.1) a b)
        (fun ⟨a, b⟩ => hc_s1 p1 e1A p2 e2B hp.1 hp.2.2.1 he1.1 he1.2.2.1 hp.2.1 hp.2.2.2.1 he2.2.1 he2.2.2.2.1 (Or.inl hp.2.2.2.2.1) a b)
        (fun ⟨a, b⟩ => hc_s1 p1 e1B p2 e2A hp.1 hp.2.2.1 he1.2.1 he1.2.2.2.1 hp.2.1 hp.2.2.2.1 he2.1 he2.2.2.1 (Or.inl hp.2.2.2.2.1) a b)
        (fun ⟨a, b⟩ => hc_s1 p1 e1B p2 e2B hp.1 hp.2.2.1 he1.2.1 he1.2.2.2.1 hp.2.1 hp.2.2.2.1 he2.2.1 he2.2.2.2.1 (Or.inl hp.2.2.2.2.1) a b)
        (fun ⟨a, b⟩ => hc_s1 p2 e2A p2 e2B hp.2.1 hp.2.2.2.1 he2.1 he2.2.2.1 hp.2.1 hp.2.2.2.1 he2.2.1 he2.2.2.2.1 (Or.inr he2.2.2.2.2.1) a b)
    have hR1 : countGe7Four (4 + H.res q1 + H.res f1A) (4 + H.res q1 + H.res f1B)
                            (4 + H.res q2 + H.res f2A) (4 + H.res q2 + H.res f2B) ≤ 1 :=
      h4_le1 _ _ _ _
        (fun ⟨a, b⟩ => hc_s2 q1 f1A q1 f1B hq.1 hq.2.2.1 hf1.1 hf1.2.2.1 hq.1 hq.2.2.1 hf1.2.1 hf1.2.2.2.1 (Or.inr hf1.2.2.2.2.1) a b)
        (fun ⟨a, b⟩ => hc_s2 q1 f1A q2 f2A hq.1 hq.2.2.1 hf1.1 hf1.2.2.1 hq.2.1 hq.2.2.2.1 hf2.1 hf2.2.2.1 (Or.inl hq.2.2.2.2.1) a b)
        (fun ⟨a, b⟩ => hc_s2 q1 f1A q2 f2B hq.1 hq.2.2.1 hf1.1 hf1.2.2.1 hq.2.1 hq.2.2.2.1 hf2.2.1 hf2.2.2.2.1 (Or.inl hq.2.2.2.2.1) a b)
        (fun ⟨a, b⟩ => hc_s2 q1 f1B q2 f2A hq.1 hq.2.2.1 hf1.2.1 hf1.2.2.2.1 hq.2.1 hq.2.2.2.1 hf2.1 hf2.2.2.1 (Or.inl hq.2.2.2.2.1) a b)
        (fun ⟨a, b⟩ => hc_s2 q1 f1B q2 f2B hq.1 hq.2.2.1 hf1.2.1 hf1.2.2.2.1 hq.2.1 hq.2.2.2.1 hf2.2.1 hf2.2.2.2.1 (Or.inl hq.2.2.2.2.1) a b)
        (fun ⟨a, b⟩ => hc_s2 q2 f2A q2 f2B hq.2.1 hq.2.2.2.1 hf2.1 hf2.2.2.1 hq.2.1 hq.2.2.2.1 hf2.2.1 hf2.2.2.2.1 (Or.inr hf2.2.2.2.2.1) a b)
    have hnot_both : ¬ (1 ≤ countGe7Four (4 + H.res p1 + H.res e1A) (4 + H.res p1 + H.res e1B)
                                         (4 + H.res p2 + H.res e2A) (4 + H.res p2 + H.res e2B) ∧
                        1 ≤ countGe7Four (4 + H.res q1 + H.res f1A) (4 + H.res q1 + H.res f1B)
                                         (4 + H.res q2 + H.res f2A) (4 + H.res q2 + H.res f2B)) := by
      intro ⟨hLpos, hRpos⟩
      have hExL : ∃ pa qa, vOf pa = vOf h ∧ pa ≠ h ∧ vOf qa = H.core.oppV pa ∧ qa ≠ H.core.mate pa ∧ 4 + H.res pa + H.res qa ≥ 7 := by
        unfold countGe7Four at hLpos
        by_cases a1 : 4 + H.res p1 + H.res e1A ≥ 7
        · exact ⟨p1, e1A, hp.1, hp.2.2.1, he1.1, he1.2.2.1, a1⟩
        · by_cases a2 : 4 + H.res p1 + H.res e1B ≥ 7
          · exact ⟨p1, e1B, hp.1, hp.2.2.1, he1.2.1, he1.2.2.2.1, a2⟩
          · by_cases a3 : 4 + H.res p2 + H.res e2A ≥ 7
            · exact ⟨p2, e2A, hp.2.1, hp.2.2.2.1, he2.1, he2.2.2.1, a3⟩
            · by_cases a4 : 4 + H.res p2 + H.res e2B ≥ 7
              · exact ⟨p2, e2B, hp.2.1, hp.2.2.2.1, he2.2.1, he2.2.2.2.1, a4⟩
              · simp [a1, a2, a3, a4] at hLpos
      have hExR : ∃ pb qb, vOf pb = H.core.oppV h ∧ pb ≠ H.core.mate h ∧ vOf qb = H.core.oppV pb ∧ qb ≠ H.core.mate pb ∧ 4 + H.res pb + H.res qb ≥ 7 := by
        unfold countGe7Four at hRpos
        by_cases b1 : 4 + H.res q1 + H.res f1A ≥ 7
        · exact ⟨q1, f1A, hq.1, hq.2.2.1, hf1.1, hf1.2.2.1, b1⟩
        · by_cases b2 : 4 + H.res q1 + H.res f1B ≥ 7
          · exact ⟨q1, f1B, hq.1, hq.2.2.1, hf1.2.1, hf1.2.2.2.1, b2⟩
          · by_cases b3 : 4 + H.res q2 + H.res f2A ≥ 7
            · exact ⟨q2, f2A, hq.2.1, hq.2.2.2.1, hf2.1, hf2.2.2.1, b3⟩
            · by_cases b4 : 4 + H.res q2 + H.res f2B ≥ 7
              · exact ⟨q2, f2B, hq.2.1, hq.2.2.2.1, hf2.2.1, hf2.2.2.2.1, b4⟩
              · simp [b1, b2, b3, b4] at hRpos
      obtain ⟨pa, qa, h1, h2, h3, h4, hg1⟩ := hExL
      obtain ⟨pb, qb, h5, h6, h7, h8, hg2⟩ := hExR
      exact hc_cross pa qa pb qb h1 h2 h3 h4 h5 h6 h7 h8 hg1 hg2
    dsimp only [p1, p2, e1A, e1B, e2A, e2B, q1, q2, f1A, f1B, f2A, f2B] at hL1 hR1 hnot_both
    omega

/-! ## Section 4: Global Radius-Two Discharging & Universal Full-Model Bound `G ≥ 36` -/

/-- Lexicographic order predicate on two half-edges by `(marks, load oppV)`. -/
def heLe {B : Nat} (H : LabeledCore B) (a b : Fin (3 * B)) : Bool :=
  pairLe (H.core.marks a) (H.core.load (H.core.oppV a))
         (H.core.marks b) (H.core.load (H.core.oppV b))

private theorem heLe_total {B : Nat} (H : LabeledCore B) (a b : Fin (3 * B)) :
    H.heLe a b = false → H.heLe b a = true := by
  unfold heLe pairLe
  intro h; simp only [decide_eq_false_iff_not] at h
  simp only [decide_eq_true_eq]; omega

private theorem heLe_trans {B : Nat} (H : LabeledCore B) {a b c : Fin (3 * B)} :
    H.heLe a b = true → H.heLe b c = true → H.heLe a c = true := by
  unfold heLe pairLe
  intro h1 h2
  simp only [decide_eq_true_eq] at h1 h2 ⊢; omega

/-- Sort the 3 half-edges of vertex `v` in nondecreasing `(marks, load oppV)` order. -/
def sortedPorts {B : Nat} (H : LabeledCore B) (v : Fin B) : Fin (3 * B) × Fin (3 * B) × Fin (3 * B) :=
  let h0 := heOf v ⟨0, by decide⟩
  let h1 := heOf v ⟨1, by decide⟩
  let h2 := heOf v ⟨2, by decide⟩
  if H.heLe h0 h1 then
    if H.heLe h1 h2 then (h0, h1, h2)
    else if H.heLe h0 h2 then (h0, h2, h1)
    else (h2, h0, h1)
  else
    if H.heLe h0 h2 then (h1, h0, h2)
    else if H.heLe h1 h2 then (h1, h2, h0)
    else (h2, h1, h0)

theorem sortedPorts_props {B : Nat} (H : LabeledCore B) (v : Fin B) :
    let (p0, p1, p2) := H.sortedPorts v
    vOf p0 = v ∧ vOf p1 = v ∧ vOf p2 = v ∧
    p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧
    H.heLe p0 p1 = true ∧ H.heLe p1 p2 = true ∧
    (∀ f : Fin (3 * B) → Nat, f p0 + f p1 + f p2 =
      f (heOf v ⟨0, by decide⟩) + f (heOf v ⟨1, by decide⟩) + f (heOf v ⟨2, by decide⟩)) ∧
    (∀ f : Fin (3 * B) → Int, f p0 + f p1 + f p2 =
      f (heOf v ⟨0, by decide⟩) + f (heOf v ⟨1, by decide⟩) + f (heOf v ⟨2, by decide⟩)) := by
  unfold sortedPorts
  dsimp only
  have h01 : heOf v ⟨0, by decide⟩ ≠ heOf v ⟨1, by decide⟩ := fun e => by have := congrArg Fin.val e; change 3 * v.val + 0 = 3 * v.val + 1 at this; omega
  have h02 : heOf v ⟨0, by decide⟩ ≠ heOf v ⟨2, by decide⟩ := fun e => by have := congrArg Fin.val e; change 3 * v.val + 0 = 3 * v.val + 2 at this; omega
  have h12 : heOf v ⟨1, by decide⟩ ≠ heOf v ⟨2, by decide⟩ := fun e => by have := congrArg Fin.val e; change 3 * v.val + 1 = 3 * v.val + 2 at this; omega
  have hv0 : vOf (heOf v ⟨0, by decide⟩) = v := vOf_heOf v ⟨0, by decide⟩
  have hv1 : vOf (heOf v ⟨1, by decide⟩) = v := vOf_heOf v ⟨1, by decide⟩
  have hv2 : vOf (heOf v ⟨2, by decide⟩) = v := vOf_heOf v ⟨2, by decide⟩
  split
  · rename_i c1
    split
    · rename_i c2
      exact ⟨hv0, hv1, hv2, h01, h02, h12, c1, c2, fun _ => rfl, fun _ => rfl⟩
    · rename_i c2
      have c2' : H.heLe (heOf v ⟨2, by decide⟩) (heOf v ⟨1, by decide⟩) = true :=
        H.heLe_total _ _ (by cases h : H.heLe (heOf v ⟨1, by decide⟩) (heOf v ⟨2, by decide⟩) <;> simp_all)
      split
      · rename_i c3
        exact ⟨hv0, hv2, hv1, h02, h01, Ne.symm h12, c3, c2', fun _ => by dsimp only; omega, fun _ => by dsimp only; omega⟩
      · rename_i c3
        have c3' : H.heLe (heOf v ⟨2, by decide⟩) (heOf v ⟨0, by decide⟩) = true :=
          H.heLe_total _ _ (by cases h : H.heLe (heOf v ⟨0, by decide⟩) (heOf v ⟨2, by decide⟩) <;> simp_all)
        exact ⟨hv2, hv0, hv1, Ne.symm h02, Ne.symm h12, h01, c3', c1, fun _ => by dsimp only; omega, fun _ => by dsimp only; omega⟩
  · rename_i c1
    have c1' : H.heLe (heOf v ⟨1, by decide⟩) (heOf v ⟨0, by decide⟩) = true :=
      H.heLe_total _ _ (by cases h : H.heLe (heOf v ⟨0, by decide⟩) (heOf v ⟨1, by decide⟩) <;> simp_all)
    split
    · rename_i c2
      exact ⟨hv1, hv0, hv2, Ne.symm h01, h12, h02, c1', c2, fun _ => by dsimp only; omega, fun _ => by dsimp only; omega⟩
    · rename_i c2
      have c2' : H.heLe (heOf v ⟨2, by decide⟩) (heOf v ⟨0, by decide⟩) = true :=
        H.heLe_total _ _ (by cases h : H.heLe (heOf v ⟨0, by decide⟩) (heOf v ⟨2, by decide⟩) <;> simp_all)
      split
      · rename_i c3
        exact ⟨hv1, hv2, hv0, h12, Ne.symm h01, Ne.symm h02, c3, c2', fun _ => by dsimp only; omega, fun _ => by dsimp only; omega⟩
      · rename_i c3
        have c3' : H.heLe (heOf v ⟨2, by decide⟩) (heOf v ⟨1, by decide⟩) = true :=
          H.heLe_total _ _ (by cases h : H.heLe (heOf v ⟨1, by decide⟩) (heOf v ⟨2, by decide⟩) <;> simp_all)
        exact ⟨hv2, hv1, hv0, Ne.symm h12, Ne.symm h02, Ne.symm h01, c3', c1', fun _ => by dsimp only; omega, fun _ => by dsimp only; omega⟩

/-- Canonical local type index `typeId v : Fin 73`. -/
def typeId {B : Nat} (H : LabeledCore B) (v : Fin B) : Fin 73 :=
  let (p0, p1, p2) := H.sortedPorts v
  findTypeId (H.core.marks p0) (H.core.load (H.core.oppV p0))
             (H.core.marks p1) (H.core.load (H.core.oppV p1))
             (H.core.marks p2) (H.core.load (H.core.oppV p2))

theorem localTypeOf_typeId {B : Nat} (H : LabeledCore B) (v : Fin B) :
    let (p0, p1, p2) := H.sortedPorts v
    localTypeOf (H.typeId v) =
      ⟨H.core.load v,
       H.core.marks p0, H.core.load (H.core.oppV p0),
       H.core.marks p1, H.core.load (H.core.oppV p1),
       H.core.marks p2, H.core.load (H.core.oppV p2)⟩ := by
  have hp := H.sortedPorts_props v
  dsimp only [typeId] at hp ⊢
  let p0 := (H.sortedPorts v).1
  let p1 := (H.sortedPorts v).2.1
  let p2 := (H.sortedPorts v).2.2
  have hload_eq : H.core.marks p0 + H.core.marks p1 + H.core.marks p2 = H.core.load v :=
    hp.2.2.2.2.2.2.2.2.1 H.core.marks
  have hm0 : H.core.marks p0 < 3 := Nat.lt_succ_of_le (H.core.marks_le_two p0)
  have hm1 : H.core.marks p1 < 3 := Nat.lt_succ_of_le (H.core.marks_le_two p1)
  have hm2 : H.core.marks p2 < 3 := Nat.lt_succ_of_le (H.core.marks_le_two p2)
  have ht0 : H.core.load (H.core.oppV p0) < 4 := Nat.lt_succ_of_le (H.core.load_le_three H.small_cluster_cuts _)
  have ht1 : H.core.load (H.core.oppV p1) < 4 := Nat.lt_succ_of_le (H.core.load_le_three H.small_cluster_cuts _)
  have ht2 : H.core.load (H.core.oppV p2) < 4 := Nat.lt_succ_of_le (H.core.load_le_three H.small_cluster_cuts _)
  have hwk : ∀ a b : Fin (3 * B), vOf a = v → vOf b = v → a ≠ b →
      H.core.load v + H.core.load (H.core.oppV a) + H.core.load (H.core.oppV b) ≤
      H.core.marks a + H.core.marks b + 5 := by
    intro a b hva hvb hab
    have h0 := H.core.walk2_load_bound H.small_cluster_cuts v
      (i := ⟨a.val % 3, by omega⟩) (j := ⟨b.val % 3, by omega⟩)
      (fun heq => by
        have hval : a.val % 3 = b.val % 3 := congrArg Fin.val heq
        have hav : a.val / 3 = v.val := congrArg Fin.val hva
        have hbv : b.val / 3 = v.val := congrArg Fin.val hvb
        exact hab (Fin.ext (by omega)))
    have ha : heOf v ⟨a.val % 3, by omega⟩ = a := Fin.ext (by have hav : a.val / 3 = v.val := congrArg Fin.val hva; change 3 * v.val + a.val % 3 = a.val; omega)
    have hb : heOf v ⟨b.val % 3, by omega⟩ = b := Fin.ext (by have hbv : b.val / 3 = v.val := congrArg Fin.val hvb; change 3 * v.val + b.val % 3 = b.val; omega)
    rw [ha, hb] at h0; exact h0
  have hadm : sortedLocalAdm (H.core.marks p0) (H.core.load (H.core.oppV p0))
                             (H.core.marks p1) (H.core.load (H.core.oppV p1))
                             (H.core.marks p2) (H.core.load (H.core.oppV p2)) = true := by
    unfold sortedLocalAdm
    have hs3 := H.core.load_le_three H.small_cluster_cuts v
    have he0 := H.core.edge_load_bound H.small_cluster_cuts p0; rw [hp.1] at he0
    have he1 := H.core.edge_load_bound H.small_cluster_cuts p1; rw [hp.2.1] at he1
    have he2 := H.core.edge_load_bound H.small_cluster_cuts p2; rw [hp.2.2.1] at he2
    have hmo0 := H.core.marks_le_opp_load p0
    have hmo1 := H.core.marks_le_opp_load p1
    have hmo2 := H.core.marks_le_opp_load p2
    have hw01 := hwk p0 p1 hp.1 hp.2.1 hp.2.2.2.1
    have hw02 := hwk p0 p2 hp.1 hp.2.2.1 hp.2.2.2.2.1
    have hw12 := hwk p1 p2 hp.2.1 hp.2.2.1 hp.2.2.2.2.2.1
    have hle01 : pairLe (H.core.marks p0) (H.core.load (H.core.oppV p0)) (H.core.marks p1) (H.core.load (H.core.oppV p1)) = true := hp.2.2.2.2.2.2.1
    have hle12 : pairLe (H.core.marks p1) (H.core.load (H.core.oppV p1)) (H.core.marks p2) (H.core.load (H.core.oppV p2)) = true := hp.2.2.2.2.2.2.2.1
    rw [hload_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hle01, hle12, true_and]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs3, hmo0⟩, hmo1⟩, hmo2⟩, he0⟩, he1⟩, he2⟩, hw01⟩, hw02⟩, hw12⟩
  have hres := localTypeOf_findTypeId
    ⟨H.core.marks p0, hm0⟩ ⟨H.core.marks p1, hm1⟩ ⟨H.core.marks p2, hm2⟩
    ⟨H.core.load (H.core.oppV p0), ht0⟩ ⟨H.core.load (H.core.oppV p1), ht1⟩ ⟨H.core.load (H.core.oppV p2), ht2⟩ hadm
  dsimp only at hres
  rw [hload_eq] at hres
  exact hres

/-- Removing `(marks p, load (vOf p))` from `localTypeOf (typeId (oppV p))` succeeds and returns the exact
    unordered pair `{res eA, res eB}` of the two other half-edges `(eA, eB) = otherTwoHe (mate p)`. -/
theorem remTwo_eq_otherTwo {B : Nat} (H : LabeledCore B) (p : Fin (3 * B)) :
    let (ok, a, b) := remTwo (localTypeOf (H.typeId (H.core.oppV p))) (H.core.marks p) (H.core.load (vOf p))
    let (eA, eB) := otherTwoHe (H.core.mate p)
    ok = true ∧ ((a = H.res eA ∧ b = H.res eB) ∨ (a = H.res eB ∧ b = H.res eA)) := by
  let u := H.core.oppV p
  let q0 := (H.sortedPorts u).1
  let q1 := (H.sortedPorts u).2.1
  let q2 := (H.sortedPorts u).2.2
  have hq := H.sortedPorts_props u
  have hlt := H.localTypeOf_typeId u
  dsimp only at hq hlt ⊢
  rw [hlt]
  unfold remTwo
  dsimp only
  have hmp_v : vOf (H.core.mate p) = u := rfl
  have hmp_m : H.core.marks (H.core.mate p) = H.core.marks p := H.core.marks_symm p
  have hmp_t : H.core.load (H.core.oppV (H.core.mate p)) = H.core.load (vOf p) := by
    unfold oppV; rw [H.core.mate_inv]
  -- `mate p` is one of `{q0, q1, q2}`, and the other two are `{eA, eB}`!
  have he := otherTwoHe_props (H.core.mate p)
  dsimp only at he
  let eA := (otherTwoHe (H.core.mate p)).1
  let eB := (otherTwoHe (H.core.mate p)).2
  have hslot : ∀ x : Fin (3 * B), vOf x = u → x = H.core.mate p ∨ x = eA ∨ x = eB := he.2.2.2.2.2
  have h3_perm : (q0 = H.core.mate p ∧ (q1 = eA ∧ q2 = eB ∨ q1 = eB ∧ q2 = eA)) ∨
                 (q1 = H.core.mate p ∧ (q0 = eA ∧ q2 = eB ∨ q0 = eB ∧ q2 = eA)) ∨
                 (q2 = H.core.mate p ∧ (q0 = eA ∧ q1 = eB ∨ q0 = eB ∧ q1 = eA)) := by
    rcases hslot q0 hq.1 with h0 | h0 | h0 <;>
    rcases hslot q1 hq.2.1 with h1 | h1 | h1 <;>
    rcases hslot q2 hq.2.2.1 with h2 | h2 | h2
    all_goals first
      | exact False.elim (hq.2.2.2.1 (h0.trans h1.symm))
      | exact False.elim (hq.2.2.2.2.1 (h0.trans h2.symm))
      | exact False.elim (hq.2.2.2.2.2.1 (h1.trans h2.symm))
      | exact Or.inl ⟨h0, Or.inl ⟨h1, h2⟩⟩
      | exact Or.inl ⟨h0, Or.inr ⟨h1, h2⟩⟩
      | exact Or.inr (Or.inl ⟨h1, Or.inl ⟨h0, h2⟩⟩)
      | exact Or.inr (Or.inl ⟨h1, Or.inr ⟨h0, h2⟩⟩)
      | exact Or.inr (Or.inr ⟨h2, Or.inl ⟨h0, h1⟩⟩)
      | exact Or.inr (Or.inr ⟨h2, Or.inr ⟨h0, h1⟩⟩)
  -- Check the 3 `if` branches of `remTwo`:
  change (let (ok, a, b) :=
      if (H.core.marks q0 == H.core.marks p && H.core.load (H.core.oppV q0) == H.core.load (vOf p)) = true then
        (true, H.core.load (H.core.oppV q1) - H.core.marks q1, H.core.load (H.core.oppV q2) - H.core.marks q2)
      else if (H.core.marks q1 == H.core.marks p && H.core.load (H.core.oppV q1) == H.core.load (vOf p)) = true then
        (true, H.core.load (H.core.oppV q0) - H.core.marks q0, H.core.load (H.core.oppV q2) - H.core.marks q2)
      else if (H.core.marks q2 == H.core.marks p && H.core.load (H.core.oppV q2) == H.core.load (vOf p)) = true then
        (true, H.core.load (H.core.oppV q0) - H.core.marks q0, H.core.load (H.core.oppV q1) - H.core.marks q1)
      else (false, 0, 0)
    ok = true ∧ ((a = H.res eA ∧ b = H.res eB) ∨ (a = H.res eB ∧ b = H.res eA)))
  cases c0 : (H.core.marks q0 == H.core.marks p && H.core.load (H.core.oppV q0) == H.core.load (vOf p))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases c1 : (H.core.marks q1 == H.core.marks p && H.core.load (H.core.oppV q1) == H.core.load (vOf p))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have c2 : (H.core.marks q2 == H.core.marks p && H.core.load (H.core.oppV q2) == H.core.load (vOf p)) = true := by
        rcases h3_perm with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · exfalso; rw [h0, hmp_m, hmp_t] at c0; simp at c0
        · exfalso; rw [h1, hmp_m, hmp_t] at c1; simp at c1
        · rw [h2, hmp_m, hmp_t]; simp
      simp only [c2, ↓reduceIte, true_and]
      rcases h3_perm with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
      · exfalso; rw [h0, hmp_m, hmp_t] at c0; simp at c0
      · exfalso; rw [h1, hmp_m, hmp_t] at c1; simp at c1
      · exact Or.inl ⟨by unfold res; rw [h0], by unfold res; rw [h1]⟩
      · exact Or.inr ⟨by unfold res; rw [h0], by unfold res; rw [h1]⟩
    · simp only [↓reduceIte, true_and]
      simp only [Bool.and_eq_true, beq_iff_eq] at c1
      rcases h3_perm with ⟨h0, _⟩ | ⟨_, ⟨h0, h2⟩ | ⟨h0, h2⟩⟩ | ⟨h2, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
      · exfalso; rw [h0, hmp_m, hmp_t] at c0; simp at c0
      · exact Or.inl ⟨by unfold res; rw [h0], by unfold res; rw [h2]⟩
      · exact Or.inr ⟨by unfold res; rw [h0], by unfold res; rw [h2]⟩
      · exact Or.inl ⟨by unfold res; rw [h0], by unfold res; rw [h2, hmp_m, hmp_t, ← c1.1, ← c1.2, h1]⟩
      · exact Or.inr ⟨by unfold res; rw [h0], by unfold res; rw [h2, hmp_m, hmp_t, ← c1.1, ← c1.2, h1]⟩
  · simp only [↓reduceIte, true_and]
    simp only [Bool.and_eq_true, beq_iff_eq] at c0
    rcases h3_perm with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h1, ⟨h0, h2⟩ | ⟨h0, h2⟩⟩ | ⟨h2, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · exact Or.inl ⟨by unfold res; rw [h1], by unfold res; rw [h2]⟩
    · exact Or.inr ⟨by unfold res; rw [h1], by unfold res; rw [h2]⟩
    · exact Or.inl ⟨by unfold res; rw [h1, hmp_m, hmp_t, ← c0.1, ← c0.2, h0], by unfold res; rw [h2]⟩
    · exact Or.inr ⟨by unfold res; rw [h1, hmp_m, hmp_t, ← c0.1, ← c0.2, h0], by unfold res; rw [h2]⟩
    · exact Or.inr ⟨by unfold res; rw [h1], by unfold res; rw [h2, hmp_m, hmp_t, ← c0.1, ← c0.2, h0]⟩
    · exact Or.inl ⟨by unfold res; rw [h1], by unfold res; rw [h2, hmp_m, hmp_t, ← c0.1, ← c0.2, h0]⟩

/-- Directed integer edge transfer `alpha(typeId v, typeId u, marks h)`. -/
def heAlpha {B : Nat} (H : LabeledCore B) (h : Fin (3 * B)) : Int :=
  alpha (H.typeId (vOf h)).val (H.typeId (H.core.oppV h)).val (H.core.marks h)

/-- Sum of outgoing antisymmetric transfers at vertex `v`. -/
def vertexAlpha {B : Nat} (H : LabeledCore B) (v : Fin B) : Int :=
  H.heAlpha (heOf v ⟨0, by decide⟩) + H.heAlpha (heOf v ⟨1, by decide⟩) + H.heAlpha (heOf v ⟨2, by decide⟩)

/-- Per-half-edge extension charge `2 * H(v, h) - 1` on saturated half-edges, `0` otherwise. -/
def heExtCharge {B : Nat} (H : LabeledCore B) (h : Fin (3 * B)) : Int :=
  if H.isSat h then 2 * (H.highExtCount h : Int) - 1 else 0

/-- Vertex extension charge `c_v = 2 * sum_{sat e} H(v, e) - nsat(v)`. -/
def extCharge {B : Nat} (H : LabeledCore B) (v : Fin B) : Int :=
  H.heExtCharge (heOf v ⟨0, by decide⟩) + H.heExtCharge (heOf v ⟨1, by decide⟩) + H.heExtCharge (heOf v ⟨2, by decide⟩)

private theorem sum_int_by_vertex_eq_he {B : Nat} (f : Fin (3 * B) → Int) :
    ((List.finRange B).map (fun v => f (heOf v ⟨0, by decide⟩) + f (heOf v ⟨1, by decide⟩) + f (heOf v ⟨2, by decide⟩))).sum =
    ((List.finRange (3 * B)).map f).sum := by
  have htriple : ∀ n : Nat, (hn : n ≤ B) →
      (((List.finRange n).map (fun x => (⟨x.val, by omega⟩ : Fin B))).map
        (fun v => f (heOf v ⟨0, by decide⟩) + f (heOf v ⟨1, by decide⟩) + f (heOf v ⟨2, by decide⟩))).sum =
      (((List.finRange (3 * n)).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B)))).map f).sum := by
    intro n hn; induction n with
    | zero => simp
    | succ k ih =>
      have ihk := ih (by omega)
      rw [List.finRange_succ_last, List.map_append, List.map_append, List.sum_append]
      have hstep : (List.finRange (3 * (k + 1))).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B))) =
          ((List.finRange (3 * k)).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B)))) ++
          [heOf ⟨k, by omega⟩ ⟨0, by decide⟩, heOf ⟨k, by omega⟩ ⟨1, by decide⟩, heOf ⟨k, by omega⟩ ⟨2, by decide⟩] := by
        have hcast : ∀ (m : Nat) (hm : m + 1 ≤ 3 * B),
            (List.finRange (m + 1)).map (fun h : Fin (m + 1) => (⟨h.val, by omega⟩ : Fin (3 * B))) =
            (List.finRange m).map (fun h : Fin m => (⟨h.val, by omega⟩ : Fin (3 * B))) ++ [⟨m, hm⟩] := by
          intro m hm
          rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.map_map]
          rfl
        have h1 := hcast (3 * k + 2) (by omega)
        have h2 := hcast (3 * k + 1) (by omega)
        have h3 := hcast (3 * k) (by omega)
        have hEq : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
        calc (List.finRange (3 * (k + 1))).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B)))
            = (List.finRange ((3 * k + 2) + 1)).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B))) := by
                cases hEq; rfl
          _ = (List.finRange (3 * k)).map (fun h => (⟨h.val, by omega⟩ : Fin (3 * B))) ++
              [⟨3 * k, by omega⟩, ⟨3 * k + 1, by omega⟩, ⟨3 * k + 2, by omega⟩] := by
                rw [h1, h2, h3]; simp [List.append_assoc]
          _ = _ := rfl
      rw [hstep, List.map_append, List.sum_append]
      have hih_eq : (List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin B)) =
          ((List.finRange k).map Fin.castSucc).map (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin B)) := by
        rw [List.map_map]; rfl
      rw [← hih_eq, ihk]
      simp [Int.add_assoc]
  have hfull := htriple B (Nat.le_refl B)
  have h1 : (List.finRange B).map (fun x : Fin B => (⟨x.val, x.isLt⟩ : Fin B)) = List.finRange B := by simp
  have h2 : (List.finRange (3 * B)).map (fun h : Fin (3 * B) => (⟨h.val, h.isLt⟩ : Fin (3 * B))) = List.finRange (3 * B) := by simp
  rw [h1, h2] at hfull; exact hfull

private theorem sum_int_involution_le {N : Nat} (m : Fin N → Fin N) (hm : ∀ x, m (m x) = x)
    (f : Fin N → Int) (hle : ∀ x, f x + f (m x) ≤ 0) :
    ((List.finRange N).map f).sum ≤ 0 := by
  have hperm : ((List.finRange N).map (fun x => f (m x))).sum = ((List.finRange N).map f).sum := by
    have haux : ∀ (A C : List (Fin N)), A.Nodup → C.Nodup → (∀ x, x ∈ A ↔ x ∈ C) →
        (A.map f).sum = (C.map f).sum := by
      intro A C hA hC hiff
      induction A generalizing C with
      | nil => cases C with | nil => rfl | cons c _ => exfalso; exact List.not_mem_nil ((hiff c).mpr (by simp))
      | cons a sa ih =>
        obtain ⟨ha, hsa⟩ := List.nodup_cons.mp hA
        have haC : a ∈ C := (hiff a).mp (by simp)
        have her : ((C.erase a).map f).sum + f a = (C.map f).sum := by
          clear ih hsa hiff; induction C with
          | nil => cases haC
          | cons x xs ihl =>
            by_cases hxa : x = a
            · subst hxa; simp [List.erase_cons_head, Int.add_comm]
            · have hxmem : a ∈ xs := (List.mem_cons.mp haC).resolve_left (Ne.symm hxa)
              rw [List.erase_cons, beq_false_of_ne hxa]
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              have := ihl (List.nodup_cons.mp hC).2 hxmem; omega
        have hrec := ih (C.erase a) hsa (hC.erase a) (fun y => by
          constructor
          · intro hy
            have hya : y ≠ a := fun e => by subst e; exact ha hy
            exact (List.mem_erase_of_ne hya).mpr ((hiff y).mp (by simp [hy]))
          · intro hy
            have hya : y ≠ a := fun e => by subst e; exact not_mem_erase_self_of_nodup hC hy
            exact ((List.mem_cons.mp ((hiff y).mpr (List.mem_of_mem_erase hy))).resolve_left hya))
        simp only [List.map_cons, List.sum_cons]; omega
    have hcomp : (List.finRange N).map (fun x => f (m x)) = ((List.finRange N).map m).map f := by
      rw [List.map_map]; rfl
    rw [hcomp]
    apply haux ((List.finRange N).map m) (List.finRange N)
    · exact nodup_map_inj (fun x y hxy => by rw [← hm x, ← hm y, hxy]) (List.nodup_finRange N)
    · exact List.nodup_finRange N
    · intro x; constructor
      · intro _; exact List.mem_finRange x
      · intro _; exact List.mem_map.mpr ⟨m x, List.mem_finRange (m x), hm x⟩
  have hadd : ∀ l : List (Fin N), (l.map (fun x => f x + f (m x))).sum =
      (l.map f).sum + (l.map (fun x => f (m x))).sum := by
    intro l; induction l with | nil => simp | cons x xs ih => simp [ih]; omega
  have hle_sum : ∀ l : List (Fin N), (l.map (fun x => f x + f (m x))).sum ≤ 0 := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; have := hle x; omega
  have h2 := hle_sum (List.finRange N)
  rw [hadd, hperm] at h2; omega

/-- **Global Antisymmetric Edge-Transfer Cancellation (`EXP-071` §1.5)**:
    `∑_v vertexAlpha v = 0`, including self-loops and parallel edges. -/
theorem sum_alpha_zero {B : Nat} (H : LabeledCore B) :
    ((List.finRange B).map H.vertexAlpha).sum = 0 := by
  unfold vertexAlpha
  rw [sum_int_by_vertex_eq_he]
  have hle1 : ((List.finRange (3 * B)).map H.heAlpha).sum ≤ 0 :=
    sum_int_involution_le H.core.mate H.core.mate_inv H.heAlpha (fun h => by
      unfold heAlpha oppV; rw [H.core.mate_inv, H.core.marks_symm]
      have := alpha_antisymm (H.typeId (vOf h)).val (H.typeId (vOf (H.core.mate h))).val (H.core.marks h)
      omega)
  have hle2 : ((List.finRange (3 * B)).map (fun h => -H.heAlpha h)).sum ≤ 0 :=
    sum_int_involution_le H.core.mate H.core.mate_inv (fun h => -H.heAlpha h) (fun h => by
      unfold heAlpha oppV; rw [H.core.mate_inv, H.core.marks_symm]
      have := alpha_antisymm (H.typeId (vOf h)).val (H.typeId (vOf (H.core.mate h))).val (H.core.marks h)
      omega)
  have hneg : ∀ l : List (Fin (3 * B)), (l.map (fun h => -H.heAlpha h)).sum = -(l.map H.heAlpha).sum := by
    intro l; induction l with | nil => simp | cons x xs ih => simp [ih]; omega
  rw [hneg] at hle2; omega

/-- **Global Saturated-Edge Extension Charge Inequality (`EXP-071` §1.5)**:
    `∑_v c_v ≤ 0`, including self-loops and parallel edges. -/
theorem sum_extCharge_le_zero {B : Nat} (H : LabeledCore B) :
    ((List.finRange B).map H.extCharge).sum ≤ 0 := by
  unfold extCharge
  rw [sum_int_by_vertex_eq_he]
  apply sum_int_involution_le H.core.mate H.core.mate_inv H.heExtCharge
  intro h
  unfold heExtCharge
  rw [H.isSat_mate]
  cases H.isSat h
  · simp
  · have h1 := H.unique_high_ext_of_saturated_edge h
    simp only [↓reduceIte]; omega

/-- Connect every vertex `v` of `H : LabeledCore B` to `HeptadTables.star_discharge_ineq`! -/
theorem vertex_radius2_discharge_ineq {B : Nat} (H : LabeledCore B) (v : Fin B) :
    54 * (H.core.load v : Int) ≤ 102 + H.vertexAlpha v + 2 * H.extCharge v := by
  let p0 := (H.sortedPorts v).1
  let p1 := (H.sortedPorts v).2.1
  let p2 := (H.sortedPorts v).2.2
  have hp := H.sortedPorts_props v
  have hlt := H.localTypeOf_typeId v
  dsimp only at hp hlt
  let i := H.typeId v
  let j0 := H.typeId (H.core.oppV p0)
  let j1 := H.typeId (H.core.oppV p1)
  let j2 := H.typeId (H.core.oppV p2)
  have hr0 := H.remTwo_eq_otherTwo p0
  have hr1 := H.remTwo_eq_otherTwo p1
  have hr2 := H.remTwo_eq_otherTwo p2
  dsimp only at hr0 hr1 hr2
  rw [hp.1] at hr0; rw [hp.2.1] at hr1; rw [hp.2.2.1] at hr2
  let e0A := (otherTwoHe (H.core.mate p0)).1; let e0B := (otherTwoHe (H.core.mate p0)).2
  let e1A := (otherTwoHe (H.core.mate p1)).1; let e1B := (otherTwoHe (H.core.mate p1)).2
  let e2A := (otherTwoHe (H.core.mate p2)).1; let e2B := (otherTwoHe (H.core.mate p2)).2
  have he0p := otherTwoHe_props (H.core.mate p0)
  have he1p := otherTwoHe_props (H.core.mate p1)
  have he2p := otherTwoHe_props (H.core.mate p2)
  dsimp only at he0p he1p he2p
  -- Helper: any 4-path through `(mate p_r, p_q, e)` has `s + res_q + res_r + res e ≤ 7`!
  have hpath4 : ∀ (pq pr e : Fin (3 * B)), vOf pq = v → vOf pr = v → pq ≠ pr →
      vOf e = H.core.oppV pq → e ≠ H.core.mate pq →
      H.core.load v + H.core.load (H.core.oppV pq) - H.core.marks pq + H.res pr + H.res e ≤ 7 := by
    intro pq pr e hvq hvr hne hve hne_m
    have hm1 := H.core.marks_le_opp_load pq
    have hm2 := H.core.marks_le_opp_load pr
    have hm3 := H.core.marks_le_opp_load e
    have h4 := (H.four_path_load_le_7 (H.core.mate pr) pq e
      (by unfold oppV; rw [H.core.mate_inv, hvr, hvq])
      (by rw [H.core.mate_inv]; exact hne) hve hne_m).1
    have ho : H.core.oppV (H.core.mate pr) = v := by unfold oppV; rw [H.core.mate_inv, hvr]
    have hv : vOf (H.core.mate pr) = H.core.oppV pr := rfl
    rw [hv, ho, H.core.marks_symm pr] at h4
    unfold res; omega
  -- Helper: `portOptionOk = true` for each port `q ∈ {0, 1, 2}`
  have hport_ok : ∀ (pq pr1 pr2 : Fin (3 * B)), vOf pq = v → vOf pr1 = v → vOf pr2 = v →
      pq ≠ pr1 → pq ≠ pr2 →
      portOptionOk (H.core.load v) (H.core.marks pq) (H.core.load (H.core.oppV pq))
        (max (H.res pr1) (H.res pr2)) (H.typeId (H.core.oppV pq)) = true := by
    intro pq pr1 pr2 hvq hvr1 hvr2 hne1 hne2
    unfold portOptionOk
    have hltu := H.localTypeOf_typeId (H.core.oppV pq)
    dsimp only at hltu
    have hs_eq : (localTypeOf (H.typeId (H.core.oppV pq))).s = H.core.load (H.core.oppV pq) := by rw [hltu]
    simp only [hs_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hrem := H.remTwo_eq_otherTwo pq
    dsimp only at hrem; rw [hvq] at hrem
    have hpe := otherTwoHe_props (H.core.mate pq); dsimp only at hpe
    have hb1A := hpath4 pq pr1 (otherTwoHe (H.core.mate pq)).1 hvq hvr1 hne1 hpe.1 hpe.2.2.1
    have hb1B := hpath4 pq pr1 (otherTwoHe (H.core.mate pq)).2 hvq hvr1 hne1 hpe.2.1 hpe.2.2.2.1
    have hb2A := hpath4 pq pr2 (otherTwoHe (H.core.mate pq)).1 hvq hvr2 hne2 hpe.1 hpe.2.2.1
    have hb2B := hpath4 pq pr2 (otherTwoHe (H.core.mate pq)).2 hvq hvr2 hne2 hpe.2.1 hpe.2.2.2.1
    rcases hrem with ⟨hok, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hok, by rw [ha, hb]; omega⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hok, by rw [ha, hb]; omega⟩
  have hok0 := hport_ok p0 p1 p2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
  have hok1 := hport_ok p1 p0 p2 hp.2.1 hp.1 hp.2.2.1 (Ne.symm hp.2.2.2.1) hp.2.2.2.2.2.1
  have hok2 := hport_ok p2 p0 p1 hp.2.2.1 hp.1 hp.2.1 (Ne.symm hp.2.2.2.2.1) (Ne.symm hp.2.2.2.2.2.1)
  -- Helper: symmetry of `countGe7` and `countGe7Four` under pair swaps
  have hcg7_symm : ∀ base a b c d e a' b' c' d',
      ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) → ((c' = c ∧ d' = d) ∨ (c' = d ∧ d' = c)) →
      countGe7 base a' b' c' d' e = countGe7 base a b c d e := by
    intro base a b c d e a' b' c' d' h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (unfold countGe7; omega)
  have hcg4_symm : ∀ x1 x2 x3 x4 y1 y2 y3 y4,
      ((y1 = x1 ∧ y2 = x2) ∨ (y1 = x2 ∧ y2 = x1)) → ((y3 = x3 ∧ y4 = x4) ∨ (y3 = x4 ∧ y4 = x3)) →
      countGe7Four y1 y2 y3 y4 = countGe7Four x1 x2 x3 x4 := by
    intro x1 x2 x3 x4 y1 y2 y3 y4 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (unfold countGe7Four; omega)
  have hcg4_swap : ∀ x1 x2 x3 x4, countGe7Four x1 x2 x3 x4 = countGe7Four x3 x4 x1 x2 := by
    intro x1 x2 x3 x4; unfold countGe7Four; omega
  -- Helper: `otherTwoHe p_k` is `{p_a, p_b}` in some order -> `highExtCount p_k` matches `h_k` in `starCVal`!
  have hhigh_eq : ∀ (pq pa pb : Fin (3 * B)), vOf pq = v → vOf pa = v → vOf pb = v →
      pq ≠ pa → pq ≠ pb → pa ≠ pb →
      ∀ (ra1 ra2 rb1 rb2 : Nat),
      ((ra1 = H.res (otherTwoHe (H.core.mate pa)).1 ∧ ra2 = H.res (otherTwoHe (H.core.mate pa)).2) ∨
       (ra1 = H.res (otherTwoHe (H.core.mate pa)).2 ∧ ra2 = H.res (otherTwoHe (H.core.mate pa)).1)) →
      ((rb1 = H.res (otherTwoHe (H.core.mate pb)).1 ∧ rb2 = H.res (otherTwoHe (H.core.mate pb)).2) ∨
       (rb1 = H.res (otherTwoHe (H.core.mate pb)).2 ∧ rb2 = H.res (otherTwoHe (H.core.mate pb)).1)) →
      (if decide (H.core.load v + H.core.load (H.core.oppV pq) == H.core.marks pq + 4) then
         countGe7Four (4 + H.res pa + ra1) (4 + H.res pa + ra2) (4 + H.res pb + rb1) (4 + H.res pb + rb2)
       else 0) = H.highExtCount pq := by
    intro pq pa pb hvq hva hvb hqa hqb hab ra1 ra2 rb1 rb2 hra hrb
    unfold highExtCount isSat
    rw [hvq]
    have hbeq : decide (H.core.load v + H.core.load (H.core.oppV pq) == H.core.marks pq + 4) =
                decide (H.core.load v + H.core.load (H.core.oppV pq) = H.core.marks pq + 4) := by
      cases h : (H.core.load v + H.core.load (H.core.oppV pq) == H.core.marks pq + 4) <;>
        simp [beq_iff_eq] at h ⊢ <;> simp [h]
    rw [hbeq]
    cases decide (H.core.load v + H.core.load (H.core.oppV pq) = H.core.marks pq + 4)
    · rfl
    · simp only [↓reduceIte]
      have hot := otherTwoHe_props pq; dsimp only at hot
      have hslot := hot.2.2.2.2.2
      have hpa_m : pa = (otherTwoHe pq).1 ∨ pa = (otherTwoHe pq).2 :=
        (hslot pa (hva.trans hvq.symm)).resolve_left (Ne.symm hqa)
      have hpb_m : pb = (otherTwoHe pq).1 ∨ pb = (otherTwoHe pq).2 :=
        (hslot pb (hvb.trans hvq.symm)).resolve_left (Ne.symm hqb)
      have heq_pa_pb : (pa = (otherTwoHe pq).1 ∧ pb = (otherTwoHe pq).2) ∨ (pa = (otherTwoHe pq).2 ∧ pb = (otherTwoHe pq).1) := by
        rcases hpa_m with h1 | h1 <;> rcases hpb_m with h2 | h2
        · exact False.elim (hab (h1.trans h2.symm))
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact False.elim (hab (h1.trans h2.symm))
      rcases heq_pa_pb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcg4_symm _ _ _ _ _ _ _ _
          (by rcases hra with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨by rw [h1], by rw [h2]⟩; exact Or.inr ⟨by rw [h1], by rw [h2]⟩)
          (by rcases hrb with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨by rw [h1], by rw [h2]⟩; exact Or.inr ⟨by rw [h1], by rw [h2]⟩)
      · rw [hcg4_swap]
        exact hcg4_symm _ _ _ _ _ _ _ _
          (by rcases hrb with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨by rw [h1], by rw [h2]⟩; exact Or.inr ⟨by rw [h1], by rw [h2]⟩)
          (by rcases hra with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨by rw [h1], by rw [h2]⟩; exact Or.inr ⟨by rw [h1], by rw [h2]⟩)
  -- Prove `starCVal i j0 j1 j2 = some (H.extCharge v)`!
  have hstar : starCVal i j0 j1 j2 = some (H.extCharge v) := by
    unfold starCVal
    rw [hlt]
    dsimp only
    change (if !(portOptionOk (H.core.load v) (H.core.marks p0) (H.core.load (H.core.oppV p0)) (max (H.res p1) (H.res p2)) j0 &&
                 portOptionOk (H.core.load v) (H.core.marks p1) (H.core.load (H.core.oppV p1)) (max (H.res p0) (H.res p2)) j1 &&
                 portOptionOk (H.core.load v) (H.core.marks p2) (H.core.load (H.core.oppV p2)) (max (H.res p0) (H.res p1)) j2) then none
            else _) = _
    rw [hok0, hok1, hok2]
    simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Establish `c01 ≤ 1`, `c02 ≤ 1`, `c12 ≤ 1` from `unique_high_ext_of_walk2`
    have hc01_eq := hcg7_symm (H.core.load v + H.res p0 + H.res p1) (H.res e0A) (H.res e0B) (H.res e1A) (H.res e1B) (H.res p2)
      (remTwo (localTypeOf j0) (H.core.marks p0) (H.core.load v)).2.1 (remTwo (localTypeOf j0) (H.core.marks p0) (H.core.load v)).2.2
      (remTwo (localTypeOf j1) (H.core.marks p1) (H.core.load v)).2.1 (remTwo (localTypeOf j1) (H.core.marks p1) (H.core.load v)).2.2
      hr0.2 hr1.2
    have hc02_eq := hcg7_symm (H.core.load v + H.res p0 + H.res p2) (H.res e0A) (H.res e0B) (H.res e2A) (H.res e2B) (H.res p1)
      (remTwo (localTypeOf j0) (H.core.marks p0) (H.core.load v)).2.1 (remTwo (localTypeOf j0) (H.core.marks p0) (H.core.load v)).2.2
      (remTwo (localTypeOf j2) (H.core.marks p2) (H.core.load v)).2.1 (remTwo (localTypeOf j2) (H.core.marks p2) (H.core.load v)).2.2
      hr0.2 hr2.2
    have hc12_eq := hcg7_symm (H.core.load v + H.res p1 + H.res p2) (H.res e1A) (H.res e1B) (H.res e2A) (H.res e2B) (H.res p0)
      (remTwo (localTypeOf j1) (H.core.marks p1) (H.core.load v)).2.1 (remTwo (localTypeOf j1) (H.core.marks p1) (H.core.load v)).2.2
      (remTwo (localTypeOf j2) (H.core.marks p2) (H.core.load v)).2.1 (remTwo (localTypeOf j2) (H.core.marks p2) (H.core.load v)).2.2
      hr1.2 hr2.2
    have hc01_le1 : countGe7 (H.core.load v + H.res p0 + H.res p1) (H.res e0A) (H.res e0B) (H.res e1A) (H.res e1B) (H.res p2) ≤ 1 :=
      H.unique_high_ext_of_walk2 v p0 p1 p2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
    have hc02_le1 : countGe7 (H.core.load v + H.res p0 + H.res p2) (H.res e0A) (H.res e0B) (H.res e2A) (H.res e2B) (H.res p1) ≤ 1 :=
      H.unique_high_ext_of_walk2 v p0 p2 p1 hp.1 hp.2.2.1 hp.2.1 hp.2.2.2.2.1 hp.2.2.2.1 (Ne.symm hp.2.2.2.2.2.1)
    have hc12_le1 : countGe7 (H.core.load v + H.res p1 + H.res p2) (H.res e1A) (H.res e1B) (H.res e2A) (H.res e2B) (H.res p0) ≤ 1 :=
      H.unique_high_ext_of_walk2 v p1 p2 p0 hp.2.1 hp.2.2.1 hp.1 hp.2.2.2.2.2.1 (Ne.symm hp.2.2.2.1) (Ne.symm hp.2.2.2.2.1)
    have hgt1_f : ∀ n : Nat, n ≤ 1 → decide (n > 1) = false := fun n hn => decide_eq_false (by omega)
    change (if decide (countGe7 (H.core.load v + H.res p0 + H.res p1) _ _ _ _ (H.res p2) > 1) ||
               decide (countGe7 (H.core.load v + H.res p0 + H.res p2) _ _ _ _ (H.res p1) > 1) ||
               decide (countGe7 (H.core.load v + H.res p1 + H.res p2) _ _ _ _ (H.res p0) > 1) then none else _) = _
    rw [hc01_eq, hc02_eq, hc12_eq, hgt1_f _ hc01_le1, hgt1_f _ hc02_le1, hgt1_f _ hc12_le1]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    -- Match `h0, h1, h2` with `H.highExtCount p0, p1, p2` and establish `h0, h1, h2 ≤ 1`!
    have hh0_eq := hhigh_eq p0 p1 p2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 _ _ _ _ hr1.2 hr2.2
    have hh1_eq := hhigh_eq p1 p0 p2 hp.2.1 hp.1 hp.2.2.1 (Ne.symm hp.2.2.2.1) hp.2.2.2.2.2.1 hp.2.2.2.2.1 _ _ _ _ hr0.2 hr2.2
    have hh2_eq := hhigh_eq p2 p0 p1 hp.2.2.1 hp.1 hp.2.1 (Ne.symm hp.2.2.2.2.1) (Ne.symm hp.2.2.2.2.2.1) hp.2.2.2.1 _ _ _ _ hr0.2 hr1.2
    have hh0_le1 : H.highExtCount p0 ≤ 1 := by have := H.unique_high_ext_of_saturated_edge p0; omega
    have hh1_le1 : H.highExtCount p1 ≤ 1 := by have := H.unique_high_ext_of_saturated_edge p1; omega
    have hh2_le1 : H.highExtCount p2 ≤ 1 := by have := H.unique_high_ext_of_saturated_edge p2; omega
    dsimp only [res, p0, p1, p2] at hh0_eq hh1_eq hh2_eq
    change (if decide (_ > 1) || decide (_ > 1) || decide (_ > 1) then none else _) = _
    rw [hh0_eq, hh1_eq, hh2_eq, hgt1_f _ hh0_le1, hgt1_f _ hh1_le1, hgt1_f _ hh2_le1]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    congr 1
    -- Match `2 * (highExtCount p0 + highExtCount p1 + highExtCount p2) - nsat = extCharge v`!
    have hext_perm : H.extCharge v = H.heExtCharge p0 + H.heExtCharge p1 + H.heExtCharge p2 := by
      unfold extCharge; exact (hp.2.2.2.2.2.2.2.2.2 H.heExtCharge).symm
    rw [hext_perm]
    have hterm : ∀ pq : Fin (3 * B), vOf pq = v →
        2 * (H.highExtCount pq : Int) - (if decide (H.core.load v + H.core.load (H.core.oppV pq) == H.core.marks pq + 4) then 1 else 0) =
        H.heExtCharge pq := by
      intro pq hvq
      unfold heExtCharge highExtCount isSat
      rw [hvq]
      have hbeq : decide (H.core.load v + H.core.load (H.core.oppV pq) == H.core.marks pq + 4) =
                  decide (H.core.load v + H.core.load (H.core.oppV pq) = H.core.marks pq + 4) := by
        cases h : (H.core.load v + H.core.load (H.core.oppV pq) == H.core.marks pq + 4) <;>
          simp [beq_iff_eq] at h ⊢ <;> simp [h]
      rw [hbeq]
      cases decide (H.core.load v + H.core.load (H.core.oppV pq) = H.core.marks pq + 4) <;> simp
    rw [← hterm p0 hp.1, ← hterm p1 hp.2.1, ← hterm p2 hp.2.2.1]
    dsimp only [p0, p1, p2]
    have halg : ∀ (a b c : Nat) (x y z : Int),
        2 * ((a + b + c : Nat) : Int) - (x + y + z) = (2 * (a : Int) - x) + (2 * (b : Int) - y) + (2 * (c : Int) - z) := by
      intro a b c x y z; omega
    exact halg _ _ _ _ _ _
  have hineq := star_discharge_ineq i j0 j1 j2 (H.extCharge v) hstar
  rw [hlt] at hineq
  dsimp only at hineq
  have hineq' : 54 * (H.core.load v : Int) ≤
      102 + alpha i.val j0.val (H.core.marks p0)
          + alpha i.val j1.val (H.core.marks p1)
          + alpha i.val j2.val (H.core.marks p2)
          + 2 * H.extCharge v := hineq
  have halpha_perm : H.vertexAlpha v =
      alpha i.val j0.val (H.core.marks p0) +
      alpha i.val j1.val (H.core.marks p1) +
      alpha i.val j2.val (H.core.marks p2) := by
    unfold vertexAlpha
    rw [← hp.2.2.2.2.2.2.2.2.2 H.heAlpha]
    unfold heAlpha
    rw [hp.1, hp.2.1, hp.2.2.1]
  rw [halpha_perm]
  omega

/-- **Main Core-Vertex Bound (`EXP-071`, `B ≥ 25`)**:
    Summing `54 * s_v ≤ 102 + vertexAlpha v + 2 * extCharge v` over all `B` vertices cancels
    `∑ vertexAlpha = 0`, applies `∑ extCharge ≤ 0` and `∑ s_v = 46`, yielding `2484 ≤ 102 * B`,
    hence **`25 ≤ B`**. -/
theorem core_vertices_ge_25 {B : Nat} (H : LabeledCore B) : 25 ≤ B := by
  have hsum_le : ∀ l : List (Fin B),
      (l.map (fun v => 54 * (H.core.load v : Int))).sum ≤
      (l.map (fun v => 102 + H.vertexAlpha v + 2 * H.extCharge v)).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := H.vertex_radius2_discharge_ineq x
      omega
  have hsplitL : ∀ l : List (Fin B),
      (l.map (fun v => 54 * (H.core.load v : Int))).sum = 54 * ((l.map H.core.load).sum : Int) := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hsplitR : ∀ l : List (Fin B),
      (l.map (fun v => 102 + H.vertexAlpha v + 2 * H.extCharge v)).sum =
      102 * (l.length : Int) + (l.map H.vertexAlpha).sum + 2 * (l.map H.extCharge).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have hmain := hsum_le (List.finRange B)
  rw [hsplitL, hsplitR, H.core.sum_all_loads_eq_46, H.sum_alpha_zero, List.length_finRange] at hmain
  have hext := H.sum_extCharge_le_zero
  omega

/-- **Labeled-core CNOT bound (`EXP-071`, `G ≥ 36`)**:
    Since `B + 46 = 2 * G` forces `B` to be even, `25 ≤ B` implies **`26 ≤ B ∧ 36 ≤ G`**. -/
theorem heptad_terminal_core_cnot_ge_36 {G B : Nat} (hB : B + 46 = 2 * G)
    (H : LabeledCore B) : 26 ≤ B ∧ 36 ≤ G := by
  have h25 := H.core_vertices_ge_25
  omega

end LabeledCore
end Golay
