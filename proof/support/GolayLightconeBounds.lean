import Proof.GolayDepth5Bounds2
import Proof.GolayR3RankBounds

/-! # EXP-031: Formally Proven Multi-Generator Topological Lightcone Obstructions (`r = 1, 2, 3`)

Directly over the canonical full ancilla-free 23-qubit Clifford model (`Proof.Core`),
define the purely topological forward lightcone `circuitCone c S0` of any initial wire
subset `S0` across any CNOT circuit `c` (of ANY depth `D`, completely independent of ALL
single-qubit Clifford gates!).

We formally prove:
1. `Golay.circuitP_in_cone`: Every initial pure-Z stabilizer supported inside `S0` evolves
   to a target stabilizer supported strictly inside `circuitCone c S0`.
2. `Golay.lightcone_rank1_ge_7`: Every single input wire has forward lightcone size `≥ 7`.
3. `Golay.lightcone_rank2_ge_8`: Every 2 distinct input wires have union lightcone size `≥ 8`.
4. `Golay.lightcone_rank3_ge_11`: Every 3 distinct input wires have union lightcone size `≥ 11`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace Golay

/-- One-gate topological lightcone expansion across a CNOT `(a, b)`. -/
def cxCone (A : Wire → Bool) (e : Pair) : Wire → Bool :=
  fun x =>
    if x = e.1 ∨ x = e.2 then A e.1 || A e.2 else A x

/-- One-layer topological lightcone expansion (order-independent for disjoint layers). -/
def gatesCone (A : Wire → Bool) (g : List Pair) : Wire → Bool :=
  g.foldl cxCone A

/-- Full multi-layer topological forward lightcone of initial subset `A` (completely
    independent of all single-qubit Clifford gates `c.before` and `l.afterGates`). -/
def circuitCone (c : Circuit) (A : Wire → Bool) : Wire → Bool :=
  c.layers.foldl (fun S l => gatesCone S l.gates) A

/-- Cardinality of a boolean wire subset. -/
def subsetCard (A : Wire → Bool) : Nat :=
  (wires.filter A).length

private theorem cxP_in_cxCone {A : Wire → Bool} {p : Pa}
    (hp : Inside (fun x => A x = true) p) (e : Pair) :
    Inside (fun x => cxCone A e x = true) (cxP p e) := by
  intro i hi
  unfold cxP
  by_cases h1 : i = e.1
  · subst h1
    have hfa : cxCone A e e.1 = false := Bool.eq_false_iff.mpr hi
    have hnot : (A e.1 || A e.2) = false := by
      unfold cxCone at hfa; simp only [true_or, ↓reduceIte] at hfa; exact hfa
    have hAa : A e.1 = false := by cases hA : A e.1 <;> simp [hA] at hnot ⊢
    have hAb : A e.2 = false := by cases hB : A e.2 <;> simp [hAa, hB] at hnot ⊢
    simp only [↓reduceIte, hp e.1 (by simp [hAa]), hp e.2 (by simp [hAb])]
    decide
  · by_cases h2 : i = e.2
    · subst h2
      have hfb : cxCone A e e.2 = false := Bool.eq_false_iff.mpr hi
      have hnot : (A e.1 || A e.2) = false := by
        unfold cxCone at hfb; simp only [or_true, ↓reduceIte] at hfb; exact hfb
      have hAa : A e.1 = false := by cases hA : A e.1 <;> simp [hA] at hnot ⊢
      have hAb : A e.2 = false := by cases hB : A e.2 <;> simp [hAa, hB] at hnot ⊢
      simp only [h1, ↓reduceIte, hp e.1 (by simp [hAa]), hp e.2 (by simp [hAb])]
      decide
    · have hAi : A i = false := by
        have hfx : cxCone A e i = false := Bool.eq_false_iff.mpr hi
        unfold cxCone at hfx
        have hnor : ¬(i = e.1 ∨ i = e.2) := fun h => h.elim h1 h2
        simp only [hnor, ↓reduceIte] at hfx
        exact hfx
      simp only [h1, h2, ↓reduceIte]
      exact hp i (by simp [hAi])

private theorem gatesP_in_gatesCone (g : List Pair) (A : Wire → Bool) (p : Pa)
    (hp : Inside (fun x => A x = true) p) :
    Inside (fun x => gatesCone A g x = true) (gatesP p g) := by
  induction g generalizing A p with
  | nil => exact hp
  | cons e g ih =>
    exact ih (cxCone A e) (cxP p e) (cxP_in_cxCone hp e)

private theorem layersP_in_cone (ls : List Layer) (A : Wire → Bool) (p : Pa)
    (hp : Inside (fun x => A x = true) p) :
    Inside (fun x => ls.foldl (fun S l => gatesCone S l.gates) A x = true)
      (layersP ls p) := by
  induction ls generalizing A p with
  | nil => exact hp
  | cons l ls ih =>
    have h1 : Inside (fun x => gatesCone A l.gates x = true) (roundP p l) :=
      locals_in (gatesP_in_gatesCone l.gates A p hp) l.afterGates
    exact ih (gatesCone A l.gates) (roundP p l) h1

/-- Theorem 0 (`EXP-031`): Purely topological containment — every input Pauli supported inside `A`
    evolves under ANY ancilla-free Clifford circuit `c` (arbitrary depth, arbitrary local Cliffords)
    into a Pauli supported strictly inside `circuitCone c A`. -/
theorem circuitP_in_cone (c : Circuit) (A : Wire → Bool) (p : Pa)
    (hp : Inside (fun x => A x = true) p) :
    Inside (fun x => circuitCone c A x = true) (circuitP c p) := by
  unfold circuitP circuitCone
  exact layersP_in_cone c.layers A (localsP p c.before) (locals_in hp c.before)

private theorem wt_le_subsetCard {A : Wire → Bool} {p : Pa}
    (hp : Inside (fun x => A x = true) p) : wt p ≤ subsetCard A := by
  unfold wt subsetCard
  have aux : ∀ l : List Wire, over l (fun i => active (p i)) ≤ (l.filter A).length := by
    intro l
    induction l with
    | nil => simp [over]
    | cons x l ih =>
      rw [over_cons, List.filter_cons]
      cases hA : A x
      · have hx0 : p x = off := hp x (by simp [hA])
        have ha0 : active (p x) = 0 := by rw [hx0]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hcap : ∀ a : Axis, active a ≤ 1 := by decide
        have := hcap (p x)
        simp only [↓reduceIte, List.length_cons]
        omega
  exact aux wires

private theorem wt_pos_of_ne_off_loc {p : Pa} {w : Wire} (hw : p w ≠ off) : 0 < wt p := by
  have ha : 0 < active (p w) := by
    cases h : p w with
    | mk a b =>
      cases a <;> cases b
      · exact False.elim (hw h)
      · decide
      · decide
      · decide
  have hsum := total_erase w (fun i => active (p i))
  unfold wt
  omega

private theorem circuitP_pos_loc (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid) {p : Pa}
    (hp : 0 < wt p) : 0 < wt (circuitP c p) := by
  unfold circuitP
  have h0 : 0 < wt (localsP p c.before) := by rw [locals_wt]; exact hp
  have aux : ∀ (ls : List Layer), (∀ l ∈ ls, l.valid) → ∀ q : Pa, 0 < wt q →
      0 < wt (layersP ls q) := by
    intro ls
    induction ls with
    | nil => intro _ q hq; exact hq
    | cons l ls ih =>
      intro hls q hq
      have hl : l.valid := hls l List.mem_cons_self
      have h1 : 0 < wt (roundP q l) := by have := (step_wt l hl q).2; omega
      exact ih (fun x hx => hls x (List.mem_cons_of_mem _ hx)) (roundP q l) h1
  exact aux c.layers hc (localsP p c.before) h0

private theorem circuitP_join_loc (c : Circuit) (p q : Pa) :
    circuitP c (joinP p q) = joinP (circuitP c p) (circuitP c q) := by
  unfold circuitP
  rw [localsP_join]
  have aux : ∀ (ls : List Layer) (u v : Pa),
      layersP ls (joinP u v) = joinP (layersP ls u) (layersP ls v) := by
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons l ls ih => intro u v; simp only [layersP, List.foldl_cons, roundP_join]; exact ih _ _
  exact aux c.layers _ _

private theorem eigen_layers_loc (ls : List Layer) (hls : ∀ l ∈ ls, l.valid)
    (ψ : Wave) (p : Pa) (h : Eigen ψ p) : Eigen (ls.foldl applyLayer ψ) (layersP ls p) := by
  induction ls generalizing ψ p with
  | nil => exact h
  | cons l ls ih =>
    exact ih (fun x hx => hls x (List.mem_cons_of_mem _ hx)) (applyLayer ψ l) (roundP p l)
      (eigen_round h (hls l List.mem_cons_self))

private theorem circuitP_target_loc (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (u : Pa) (hu : PureZ u) :
    TargetPa (circuitP c u) :=
  eigen_target (eigen_layers_loc c.layers hc _ _ (eigen_locals (eigen_initial u hu) c.before)) v

private theorem pureZ_zAt_loc (i : Wire) : PureZ (zAt i) := fun _ => rfl

private theorem pureZ_join_loc {u v : Pa} (hu : PureZ u) (hv : PureZ v) : PureZ (joinP u v) := by
  intro j; change ((u j).1 ^^ (v j).1) = false; rw [hu j, hv j]; rfl

private theorem no_two_commuting_local_in_le10 {A : Wire → Bool} (hA : subsetCard A ≤ 10)
    (p q : Pa) (tp : TargetPa p) (tq : TargetPa q) (tr : TargetPa (joinP p q))
    (hp : Inside (fun x => A x = true) p) (hq : Inside (fun x => A x = true) q)
    (hclash : clash p q = 0)
    (wp : 0 < wt p) (wq : 0 < wt q) (wr : 0 < wt (joinP p q)) : False := by
  have h22 := golay_triple_weight_ge_22 p q tp tq tr wp wq wr
  have hm : mass p q ≤ subsetCard A := by
    unfold mass subsetCard
    have aux : ∀ l : List Wire, over l (fun i => occupied (p i) (q i)) ≤ (l.filter A).length := by
      intro l
      induction l with
      | nil => simp [over]
      | cons x l ih =>
        rw [over_cons, List.filter_cons]
        cases hAx : A x
        · have hx1 : p x = off := hp x (by simp [hAx])
          have hx2 : q x = off := hq x (by simp [hAx])
          have ho0 : occupied (p x) (q x) = 0 := by rw [hx1, hx2]; rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · have hcap : ∀ a b : Axis, occupied a b ≤ 1 := by decide
          have := hcap (p x) (q x)
          simp only [↓reduceIte, List.length_cons]
          omega
    exact aux wires
  omega

private theorem clash_zero_of_xs_empty {p q : Pa} (hp : Xs p = emptyW) (hq : Xs q = emptyW) :
    clash p q = 0 := by
  unfold clash
  have aux : ∀ l : List Wire, over l (fun i => cross (p i) (q i)) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [over_cons, ih]
      have hx1 : (p x).1 = false := congrFun hp x
      have hx2 : (q x).1 = false := congrFun hq x
      cases h1 : p x with
      | mk a1 b1 =>
        cases h2 : q x with
        | mk a2 b2 =>
          rw [h1] at hx1; rw [h2] at hx2; dsimp at hx1 hx2
          subst hx1; subst hx2
          cases b1 <;> cases b2 <;> rfl
  exact aux wires

private theorem at_most_one_x_in_le10 {A : Wire → Bool} (hA : subsetCard A ≤ 10)
    (p q : Pa) (tp : TargetPa p) (tq : TargetPa q)
    (hp : Inside (fun x => A x = true) p) (hq : Inside (fun x => A x = true) q) :
    Xs p = emptyW ∨ Xs q = emptyW ∨ Xs p = Xs q := by
  by_cases hxp : Xs p = emptyW
  · exact .inl hxp
  by_cases hxq : Xs q = emptyW
  · exact .inr (.inl hxq)
  by_cases heq : Xs p = Xs q
  · exact .inr (.inr heq)
  exfalso
  have hp_in : ∀ x : Wire, A x = false → Xs p x = false := fun x hx => by
    have h0 := hp x (by simp [hx]); unfold Xs; rw [h0]; rfl
  have hq_in : ∀ x : Wire, A x = false → Xs q x = false := fun x hx => by
    have h0 := hq x (by simp [hx]); unfold Xs; rw [h0]; rfl
  have hxp_ge8 : 8 ≤ bw (Xs p) := by
    rcases minimal_zero (Xs p) tp.1 with h | h
    · exact False.elim (hxp h)
    · exact h
  have hxq_ge8 : 8 ≤ bw (Xs q) := by
    rcases minimal_zero (Xs q) tq.1 with h | h
    · exact False.elim (hxq h)
    · exact h
  have hxr_dual : dual (bx (Xs p) (Xs q)) := fun j => by
    rw [parity_add, tp.1 j, tq.1 j]; rfl
  have hxr_ne : bx (Xs p) (Xs q) ≠ emptyW := by
    intro hz; apply heq; funext i
    have hi := congrFun hz i
    change (Xs p i ^^ Xs q i) = false at hi
    cases a : Xs p i <;> cases b : Xs q i <;> simp [a, b] at hi ⊢
  have hxr_ge8 : 8 ≤ bw (bx (Xs p) (Xs q)) := by
    rcases minimal_zero (bx (Xs p) (Xs q)) hxr_dual with h | h
    · exact False.elim (hxr_ne h)
    · exact h
  have hsum : bw (Xs p) + bw (Xs q) + bw (bx (Xs p) (Xs q)) ≤ 2 * subsetCard A := by
    unfold bw subsetCard
    have aux : ∀ l : List Wire,
        over l (fun i => (Xs p i).toNat) + over l (fun i => (Xs q i).toNat) +
        over l (fun i => (bx (Xs p) (Xs q) i).toNat) ≤ 2 * (l.filter A).length := by
      intro l
      induction l with
      | nil => simp [over]
      | cons x l ih =>
        rw [over_cons, over_cons, over_cons, List.filter_cons]
        cases hAx : A x
        · have hx1 := hp_in x hAx
          have hx2 := hq_in x hAx
          have hx3 : bx (Xs p) (Xs q) x = false := by
            change (Xs p x ^^ Xs q x) = false; rw [hx1, hx2]; rfl
          simp only [hx1, hx2, hx3, Bool.toNat_false, Bool.false_eq_true, ↓reduceIte]
          omega
        · have hloc : ∀ a b : Bool, a.toNat + b.toNat + (a ^^ b).toNat ≤ 2 := by decide
          have := hloc (Xs p x) (Xs q x)
          change (Xs p x).toNat + over l (fun i => (Xs p i).toNat) +
            ((Xs q x).toNat + over l (fun i => (Xs q i).toNat)) +
            (((Xs p x) ^^ (Xs q x)).toNat + over l (fun i => (bx (Xs p) (Xs q) i).toNat)) ≤
            2 * (if true = true then x :: l.filter A else l.filter A).length
          simp only [↓reduceIte, List.length_cons]
          omega
    exact aux wires
  omega

/-- Theorem 1 (`EXP-031`, Rank-1 Topological Lightcone Bound):
    For ANY valid ancilla-free Clifford circuit `c` (of any depth) preparing `Golay.exactRay`,
    every single input wire `i` has forward lightcone size `≥ 7`. -/
theorem lightcone_rank1_ge_7 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (i : Wire) :
    7 ≤ subsetCard (circuitCone c (fun x => decide (x = i))) := by
  let S0 : Wire → Bool := fun x => decide (x = i)
  have hin0 : Inside (fun x => S0 x = true) (zAt i) := by
    intro x hx
    have hne : x ≠ i := fun eq => hx (by simp [S0, eq])
    simp [zAt, hne, off]
  have hin := circuitP_in_cone c S0 (zAt i) hin0
  have tp := circuitP_target_loc c hc v (zAt i) (pureZ_zAt_loc i)
  have hpos := circuitP_pos_loc c hc (by rw [zAt_wt]; omega : 0 < wt (zAt i))
  have h7 := target_distance _ tp hpos
  have hle := wt_le_subsetCard hin
  dsimp only [S0] at hle
  omega

/-- Theorem 2 (`EXP-031`, Rank-2 Topological Lightcone Bound):
    For ANY valid ancilla-free Clifford circuit `c` (of any depth) preparing `Golay.exactRay`,
    every pair of distinct input wires `i ≠ j` has union forward lightcone size `≥ 8`. -/
theorem lightcone_rank2_ge_8 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) {i j : Wire} (ne : i ≠ j) :
    8 ≤ subsetCard (circuitCone c (fun x => decide (x = i ∨ x = j))) := by
  let S0 : Wire → Bool := fun x => decide (x = i ∨ x = j)
  let A := circuitCone c S0
  have hi0 : Inside (fun x => S0 x = true) (zAt i) := by
    intro x hx; have hne : x ≠ i := fun eq => hx (by simp [S0, eq]); simp [zAt, hne, off]
  have hj0 : Inside (fun x => S0 x = true) (zAt j) := by
    intro x hx; have hne : x ≠ j := fun eq => hx (by simp [S0, eq]); simp [zAt, hne, off]
  let p := circuitP c (zAt i)
  let q := circuitP c (zAt j)
  have hp : Inside (fun x => A x = true) p := circuitP_in_cone c S0 (zAt i) hi0
  have hq : Inside (fun x => A x = true) q := circuitP_in_cone c S0 (zAt j) hj0
  have hr : Inside (fun x => A x = true) (joinP p q) := in_join hp hq
  have tp : TargetPa p := circuitP_target_loc c hc v (zAt i) (pureZ_zAt_loc i)
  have tq : TargetPa q := circuitP_target_loc c hc v (zAt j) (pureZ_zAt_loc j)
  have tr : TargetPa (joinP p q) := by
    rw [← circuitP_join_loc]
    exact circuitP_target_loc c hc v _ (pureZ_join_loc (pureZ_zAt_loc i) (pureZ_zAt_loc j))
  have wp : 0 < wt p := circuitP_pos_loc c hc (by rw [zAt_wt]; omega)
  have wq : 0 < wt q := circuitP_pos_loc c hc (by rw [zAt_wt]; omega)
  have wr : 0 < wt (joinP p q) := by
    rw [← circuitP_join_loc]
    exact circuitP_pos_loc c hc (by rw [(zAt_pair i j ne).1]; omega)
  have h22 := golay_triple_weight_ge_22 p q tp tq tr wp wq wr
  have hwt := weight_triple p q
  have hle_p := wt_le_subsetCard hp
  have hle_q := wt_le_subsetCard hq
  have hle_r := wt_le_subsetCard hr
  dsimp only [A, S0] at hle_p hle_q hle_r
  omega

/-- Theorem 3 (`EXP-031`, Rank-3 Topological Lightcone Bound):
    For ANY valid ancilla-free Clifford circuit `c` (of any depth) preparing `Golay.exactRay`,
    every triple of distinct input wires `i, j, k` has union forward lightcone size `≥ 11`. -/
theorem lightcone_rank3_ge_11 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) {i j k : Wire} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    11 ≤ subsetCard (circuitCone c (fun x => decide (x = i ∨ x = j ∨ x = k))) := by
  apply Classical.byContradiction
  intro hlt
  have hle10 : subsetCard (circuitCone c (fun x => decide (x = i ∨ x = j ∨ x = k))) ≤ 10 := by omega
  let S0 : Wire → Bool := fun x => decide (x = i ∨ x = j ∨ x = k)
  let A := circuitCone c S0
  let comb (b0 b1 b2 : Bool) : Pa :=
    circuitP c (fun x =>
      if x = i then (if b0 then (false, true) else off)
      else if x = j then (if b1 then (false, true) else off)
      else if x = k then (if b2 then (false, true) else off)
      else off)
  have comb_pureZ (b0 b1 b2 : Bool) :
      PureZ (fun x =>
        if x = i then (if b0 then (false, true) else off)
        else if x = j then (if b1 then (false, true) else off)
        else if x = k then (if b2 then (false, true) else off)
        else off) := by
    intro x
    by_cases h1 : x = i
    · subst h1; cases b0 <;> simp [off]
    by_cases h2 : x = j
    · subst h2; cases b1 <;> simp [h1, off]
    by_cases h3 : x = k
    · subst h3; cases b2 <;> simp [h1, h2, off]
    simp [h1, h2, h3, off]
  have comb_in (b0 b1 b2 : Bool) : Inside (fun x => A x = true) (comb b0 b1 b2) := by
    apply circuitP_in_cone c S0
    intro x hx
    have h1 : x ≠ i := fun eq => hx (by simp [S0, eq])
    have h2 : x ≠ j := fun eq => hx (by simp [S0, eq])
    have h3 : x ≠ k := fun eq => hx (by simp [S0, eq])
    simp [h1, h2, h3]
  have comb_target (b0 b1 b2 : Bool) : TargetPa (comb b0 b1 b2) :=
    circuitP_target_loc c hc v _ (comb_pureZ b0 b1 b2)
  have comb_pos (b0 b1 b2 : Bool) (hne : (b0 || b1 || b2) = true) : 0 < wt (comb b0 b1 b2) := by
    apply circuitP_pos_loc c hc
    cases b0
    · cases b1
      · cases b2
        · simp at hne
        · apply wt_pos_of_ne_off_loc (w := k); simp [Ne.symm hik, Ne.symm hjk, off]
      · apply wt_pos_of_ne_off_loc (w := j); simp [Ne.symm hij, off]
    · apply wt_pos_of_ne_off_loc (w := i); simp [off]
  have comb_join (a0 a1 a2 b0 b1 b2 : Bool) :
      joinP (comb a0 a1 a2) (comb b0 b1 b2) = comb (a0 ^^ b0) (a1 ^^ b1) (a2 ^^ b2) := by
    unfold comb
    rw [← circuitP_join_loc]
    congr 1; funext x
    by_cases h1 : x = i
    · subst h1; cases a0 <;> cases b0 <;> simp [joinP, mix, off]
    by_cases h2 : x = j
    · subst h2; cases a1 <;> cases b1 <;> simp [h1, joinP, mix, off]
    by_cases h3 : x = k
    · subst h3; cases a2 <;> cases b2 <;> simp [h1, h2, joinP, mix, off]
    simp [h1, h2, h3, joinP, mix, off]
  have xs_eq_zero {u w : Pa} (h : Xs u = Xs w) : Xs (joinP u w) = emptyW := by
    funext x; change (Xs u x ^^ Xs w x) = false; rw [h, Bool.xor_self]
  have kill2 (a0 a1 a2 b0 b1 b2 : Bool)
      (hxa : Xs (comb a0 a1 a2) = emptyW) (hxb : Xs (comb b0 b1 b2) = emptyW)
      (ha : (a0 || a1 || a2) = true) (hb : (b0 || b1 || b2) = true)
      (hab : ((a0 ^^ b0) || (a1 ^^ b1) || (a2 ^^ b2)) = true) : False := by
    have htr : TargetPa (joinP (comb a0 a1 a2) (comb b0 b1 b2)) := by
      rw [comb_join]; exact comb_target _ _ _
    have hwr : 0 < wt (joinP (comb a0 a1 a2) (comb b0 b1 b2)) := by
      rw [comb_join]; exact comb_pos _ _ _ hab
    exact no_two_commuting_local_in_le10 hle10 (comb a0 a1 a2) (comb b0 b1 b2)
      (comb_target _ _ _) (comb_target _ _ _) htr
      (comb_in _ _ _) (comb_in _ _ _) (clash_zero_of_xs_empty hxa hxb)
      (comb_pos _ _ _ ha) (comb_pos _ _ _ hb) hwr
  let p0 := comb true false false
  let p1 := comb false true false
  let p2 := comb false false true
  by_cases h0 : Xs p0 = emptyW
  · by_cases h1 : Xs p1 = emptyW
    · exact kill2 true false false false true false h0 h1 rfl rfl rfl
    · by_cases h2 : Xs p2 = emptyW
      · exact kill2 true false false false false true h0 h2 rfl rfl rfl
      · have h12 := at_most_one_x_in_le10 hle10 p1 p2 (comb_target _ _ _) (comb_target _ _ _)
          (comb_in _ _ _) (comb_in _ _ _)
        rcases h12 with h1' | h2' | heq
        · exact h1 h1'
        · exact h2 h2'
        · have h12z : Xs (comb false true true) = emptyW := by
            have hj : joinP p1 p2 = comb false true true := comb_join false true false false false true
            rw [← hj]; exact xs_eq_zero heq
          exact kill2 true false false false true true h0 h12z rfl rfl rfl
  · by_cases h1 : Xs p1 = emptyW
    · by_cases h2 : Xs p2 = emptyW
      · exact kill2 false true false false false true h1 h2 rfl rfl rfl
      · have h02 := at_most_one_x_in_le10 hle10 p0 p2 (comb_target _ _ _) (comb_target _ _ _)
          (comb_in _ _ _) (comb_in _ _ _)
        rcases h02 with h0' | h2' | heq
        · exact h0 h0'
        · exact h2 h2'
        · have h02z : Xs (comb true false true) = emptyW := by
            have hj : joinP p0 p2 = comb true false true := comb_join true false false false false true
            rw [← hj]; exact xs_eq_zero heq
          exact kill2 false true false true false true h1 h02z rfl rfl rfl
    · have h01 := at_most_one_x_in_le10 hle10 p0 p1 (comb_target _ _ _) (comb_target _ _ _)
        (comb_in _ _ _) (comb_in _ _ _)
      rcases h01 with h0' | h1' | heq01
      · exact h0 h0'
      · exact h1 h1'
      · have h01z : Xs (comb true true false) = emptyW := by
          have hj : joinP p0 p1 = comb true true false := comb_join true false false false true false
          rw [← hj]; exact xs_eq_zero heq01
        by_cases h2 : Xs p2 = emptyW
        · exact kill2 true true false false false true h01z h2 rfl rfl rfl
        · have h02 := at_most_one_x_in_le10 hle10 p0 p2 (comb_target _ _ _) (comb_target _ _ _)
            (comb_in _ _ _) (comb_in _ _ _)
          rcases h02 with h0' | h2' | heq02
          · exact h0 h0'
          · exact h2 h2'
          · have h02z : Xs (comb true false true) = emptyW := by
              have hj : joinP p0 p2 = comb true false true := comb_join true false false false false true
              rw [← hj]; exact xs_eq_zero heq02
            exact kill2 true true false true false true h01z h02z rfl rfl rfl

end Golay
