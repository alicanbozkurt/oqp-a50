import Proof.Lemmas.Lower

/-!
# Depth-5 Full-Clifford Structural Exclusion & Layer-Width Lower Bounds for Golay |0_L> (EXP-023)

Extends Anson Ye's formalized support-flow framework (`Flow.lean`, `Block.lean`, `Barrier.lean`,
`Lower.lean`) from depth 4 to depth 5 under the FULL canonical ancilla-free Clifford model
(arbitrary single-qubit Cliffords `H`, `S` before, between, and after every CNOT layer; NO CSS
restriction).

Main machine-checked theorems proved for EVERY valid 5-layer Clifford circuit
`⟨s, [l1, l2, l3, l4, l5]⟩` preparing `Golay.exactRay`:
  1. `no_triple_idle_123`            : No wire may be idle in L1, L2, and L3.
  2. `no_idle_124`                   : No wire idle in L1 and L2 may be idle in L4.
  3. `no_idle_12_partner_4`          : If wire i is idle in L1 & L2 and paired with j in L3, j is active in L4.
  4. `no_idle_l1_pair_in_l2_idle_l3` : No pair (i,j) in L2 with both i,j idle in L1 may have i idle in L3.
  5. `no_idle_l12_pair_in_l3`        : No pair (i,j) in L3 may have both i,j idle in L1 and L2.
  6. `depth5_width_bounds`           :
       * `12 ≤ w1 + w2 + w3`
       * `12 ≤ w1 + w2 + w4`
       * `12 ≤ 2 * w1 + w3`
       * `23 ≤ 2 * w1 + w2 + 2 * w3`
       * `23 ≤ 2 * w1 + 2 * w2 + w3`
       * `23 ≤ 2 * w1 + 2 * w2 + w4`
       * `6  ≤ w1 + w2`
     where `w_t = l_t.gates.length` (each `≤ 11`).
-/

namespace Golay

def fiveP (s : List Local) (l1 l2 l3 l4 l5 : Layer) (p : Pa) : Pa :=
  lastThree l3 l4 l5 (roundP (roundP (localsP p s) l1) l2)

theorem five_rows {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    (v : exactRay (output ⟨s, [l1, l2, l3, l4, l5]⟩)) (p : Pa) (hp : ∀ i, (p i).1 = false) :
    TargetPa (fiveP s l1 l2 l3 l4 l5 p) :=
  eigen_target (eigen_round (eigen_round (eigen_round (eigen_round (eigen_round
    (eigen_locals (eigen_initial p hp) s) h1) h2) h3) h4) h5) v

private theorem pos_round {l : Layer} (hl : l.valid) {p : Pa} (hp : 0 < wt p) :
    0 < wt (roundP p l) := by
  have h := (step_wt l hl p).2
  omega

private theorem pos_five_zAt {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid) (i : Wire) :
    0 < wt (fiveP s l1 l2 l3 l4 l5 (zAt i)) := by
  unfold fiveP lastThree lastTwo
  apply pos_round h5
  apply pos_round h4
  apply pos_round h3
  apply pos_round h2
  apply pos_round h1
  rw [locals_wt, zAt_wt]
  omega

private theorem pos_five_pair {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    {i j : Wire} (ne : i ≠ j) :
    0 < wt (fiveP s l1 l2 l3 l4 l5 (joinP (zAt i) (zAt j))) := by
  unfold fiveP lastThree lastTwo
  apply pos_round h5
  apply pos_round h4
  apply pos_round h3
  apply pos_round h2
  apply pos_round h1
  rw [locals_wt, (zAt_pair i j ne).1]
  omega

private theorem inside_mono {A B : Wire → Prop} {p : Pa}
    (sub : ∀ x, A x → B x) (hp : Inside A p) : Inside B p :=
  fun x hx => hp x (fun ha => hx (sub x ha))

private theorem round_in {A : Wire → Prop} {l : Layer} {p : Pa}
    (hp : Inside A p) (hc : ClosedOn l.gates A) : Inside A (roundP p l) :=
  locals_in (gates_in hp hc) _

private theorem cap_active : ∀ a : Axis, active a ≤ 1 := by decide
private theorem cap_occ : ∀ a b : Axis, occupied a b ≤ 1 := by decide
private theorem cap_cross : ∀ a b : Axis, cross a b ≤ 1 := by decide

/-- Theorem 1: No wire may be idle in all three of L1, L2, and L3. -/
theorem no_triple_idle_123 {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    (v : exactRay (output ⟨s, [l1, l2, l3, l4, l5]⟩))
    {i : Wire} (hi1 : i ∉ ends l1.gates) (hi2 : i ∉ ends l2.gates) (hi3 : i ∉ ends l3.gates) :
    False := by
  let p1 := firstRow s l1 i
  let p2 := roundP p1 l2
  let p3 := roundP p2 l3
  have in1 : Inside (fun x => x = i) p1 := first_in s rfl (closed_idle hi1)
  have in2 : Inside (fun x => x = i) p2 := round_in in1 (closed_idle hi2)
  have in3 : Inside (fun x => x = i) p3 := round_in in2 (closed_idle hi3)
  have w3 : wt p3 = active (p3 i) := total_single i _ (fun j hj => by rw [in3 j hj]; rfl)
  have w3_le : wt p3 ≤ 1 := by have := cap_active (p3 i); omega
  have w4_le : wt (roundP p3 l4) ≤ 2 * wt p3 := (step_wt l4 h4 p3).1
  have w5_le : wt (roundP (roundP p3 l4) l5) ≤ 2 * wt (roundP p3 l4) := (step_wt l5 h5 _).1
  have t5 : TargetPa (fiveP s l1 l2 l3 l4 l5 (zAt i)) := five_rows h1 h2 h3 h4 h5 v (zAt i) (fun _ => rfl)
  have d5 : 7 ≤ wt (fiveP s l1 l2 l3 l4 l5 (zAt i)) :=
    target_distance _ t5 (pos_five_zAt h1 h2 h3 h4 h5 i)
  have eq5 : fiveP s l1 l2 l3 l4 l5 (zAt i) = roundP (roundP p3 l4) l5 := rfl
  rw [eq5] at d5
  omega

/-- Theorem 2 & 3: If wire `i` is idle in L1 & L2 and paired with `j` in L3, then NEITHER `i` NOR `j`
    may be idle in L4. -/
theorem no_idle_l4_of_l12_pair_in_l3 {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    (v : exactRay (output ⟨s, [l1, l2, l3, l4, l5]⟩))
    {i j : Wire} (ne : j ≠ i) (hi1 : i ∉ ends l1.gates) (hi2 : i ∉ ends l2.gates)
    (cl3 : ClosedOn l3.gates (fun x => x = j ∨ x = i))
    {b : Wire} (hb_mem : b = j ∨ b = i) (hb4 : b ∉ ends l4.gates) :
    False := by
  let p1 := firstRow s l1 i
  let p2 := roundP p1 l2
  let p3 := roundP p2 l3
  have in1 : Inside (fun x => x = i) p1 := first_in s rfl (closed_idle hi1)
  have in2 : Inside (fun x => x = i) p2 := round_in in1 (closed_idle hi2)
  have in2' : Inside (fun x => x = j ∨ x = i) p2 := inside_mono (fun _ h => .inr h) in2
  have in3 : Inside (fun x => x = j ∨ x = i) p3 := round_in in2' cl3
  have w3 : wt p3 = active (p3 j) + active (p3 i) :=
    total_pair j i ne _ (fun x hxj hxi => by rw [in3 x (not_or_intro hxj hxi)]; rfl)
  have idle4 : wt (roundP p3 l4) + active (p3 b) ≤ 2 * wt p3 := (idle_flow l4 h4 b hb4 p3 p3).1
  have w5_le : wt (roundP (roundP p3 l4) l5) ≤ 2 * wt (roundP p3 l4) := (step_wt l5 h5 _).1
  have t5 : TargetPa (fiveP s l1 l2 l3 l4 l5 (zAt i)) := five_rows h1 h2 h3 h4 h5 v (zAt i) (fun _ => rfl)
  have d5 : 7 ≤ wt (fiveP s l1 l2 l3 l4 l5 (zAt i)) :=
    target_distance _ t5 (pos_five_zAt h1 h2 h3 h4 h5 i)
  have eq5 : fiveP s l1 l2 l3 l4 l5 (zAt i) = roundP (roundP p3 l4) l5 := rfl
  rw [eq5] at d5
  have cj := cap_active (p3 j)
  have ci := cap_active (p3 i)
  rcases hb_mem with rfl | rfl <;> omega

theorem no_idle_124 {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    (v : exactRay (output ⟨s, [l1, l2, l3, l4, l5]⟩))
    {i : Wire} (hi1 : i ∉ ends l1.gates) (hi2 : i ∉ ends l2.gates) (hi4 : i ∉ ends l4.gates) :
    False := by
  have hi3 : i ∈ ends l3.gates :=
    Classical.byContradiction (fun h => no_triple_idle_123 h1 h2 h3 h4 h5 v hi1 hi2 h)
  obtain ⟨j, ne, _, cl3⟩ := closed_pair h3 hi3
  exact no_idle_l4_of_l12_pair_in_l3 h1 h2 h3 h4 h5 v ne hi1 hi2 cl3 (.inr rfl) hi4

/-- Theorem 4 (Exact 5-Layer Lifting of Ye's Bell Obstruction):
    If two distinct wires `i, j` are both idle in L1 and paired together in L2,
    then neither wire may be idle in L3. -/
theorem no_idle_l1_pair_in_l2_idle_l3 {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    (v : exactRay (output ⟨s, [l1, l2, l3, l4, l5]⟩))
    {i j : Wire} (ne : j ≠ i) (hi1 : i ∉ ends l1.gates) (hj1 : j ∉ ends l1.gates)
    (cl2 : ClosedOn l2.gates (fun x => x = j ∨ x = i)) (hi3 : i ∉ ends l3.gates) :
    False := by
  let p1 := firstRow s l1 i
  let q1 := firstRow s l1 j
  let p2 := roundP p1 l2
  let q2 := roundP q1 l2
  have hp2 : Inside (fun x => x = j ∨ x = i) p2 :=
    round_in (inside_mono (fun _ h => .inr h) (first_in s rfl (closed_idle hi1))) cl2
  have hq2 : Inside (fun x => x = j ∨ x = i) q2 :=
    round_in (inside_mono (fun _ h => .inl h) (first_in s rfl (closed_idle hj1))) cl2
  have tp : TargetPa (lastThree l3 l4 l5 p2) :=
    five_rows h1 h2 h3 h4 h5 v (zAt i) (fun _ => rfl)
  have tq : TargetPa (lastThree l3 l4 l5 q2) :=
    five_rows h1 h2 h3 h4 h5 v (zAt j) (fun _ => rfl)
  have tr : TargetPa (lastThree l3 l4 l5 (joinP p2 q2)) := by
    have f := five_rows h1 h2 h3 h4 h5 v (joinP (zAt i) (zAt j)) (fun _ => rfl)
    unfold fiveP at f
    rw [localsP_join, roundP_join, roundP_join] at f
    exact f
  have p2_pos : 0 < wt p2 := pos_round h2 (first_pos s l1 h1 i)
  have q2_pos : 0 < wt q2 := pos_round h2 (first_pos s l1 h1 j)
  have r2_pos : 0 < wt (joinP p2 q2) := by
    have h0 : 0 < wt (localsP (joinP (zAt i) (zAt j)) s) := by
      rw [locals_wt, (zAt_pair i j (Ne.symm ne)).1]; omega
    have h1p := pos_round h1 h0
    have h2p := pos_round h2 h1p
    rw [localsP_join, roundP_join, roundP_join] at h2p
    exact h2p
  have wp := final_min golay_obstruction h3 h4 h5 p2_pos tp
  have wq := final_min golay_obstruction h3 h4 h5 q2_pos tq
  have wr := final_min golay_obstruction h3 h4 h5 r2_pos tr
  have even : clash p2 q2 % 2 = 0 := by
    have e1 := (round_flow l1 h1 (localsP (zAt i) s) (localsP (zAt j) s)).2.2.2.2.2
    have e2 := (round_flow l2 h2 p1 q1).2.2.2.2.2
    rw [locals_clash, (zAt_pair i j (Ne.symm ne)).2] at e1
    change clash p1 q1 % 2 = 0 at e1
    change clash p2 q2 % 2 = clash p1 q1 % 2 at e2
    omega
  have init := bell_start h3 ne hi3 p2 q2 hp2 hq2 even wp.1 wq.1 wr.1
  exact bell_finish golay_obstruction h3 h4 h5 hi3 p2 q2 init tp tq tr wp.2 wq.2 wr.2

/-- Theorem 5: No two distinct wires both idle in L1 and L2 may be paired together in L3
    (even with ZERO idle wires in L4 and L5, distance 7 alone yields 21 ≤ 20). -/
theorem no_idle_l12_pair_in_l3 {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    (v : exactRay (output ⟨s, [l1, l2, l3, l4, l5]⟩))
    {i j : Wire} (ne : j ≠ i)
    (hi1 : i ∉ ends l1.gates) (hj1 : j ∉ ends l1.gates)
    (hi2 : i ∉ ends l2.gates) (hj2 : j ∉ ends l2.gates)
    (cl3 : ClosedOn l3.gates (fun x => x = j ∨ x = i)) :
    False := by
  let p2 := roundP (firstRow s l1 i) l2
  let q2 := roundP (firstRow s l1 j) l2
  let p3 := roundP p2 l3
  let q3 := roundP q2 l3
  have hp3 : Inside (fun x => x = j ∨ x = i) p3 :=
    round_in (inside_mono (fun _ h => .inr h) (round_in (first_in s rfl (closed_idle hi1)) (closed_idle hi2))) cl3
  have hq3 : Inside (fun x => x = j ∨ x = i) q3 :=
    round_in (inside_mono (fun _ h => .inl h) (round_in (first_in s rfl (closed_idle hj1)) (closed_idle hj2))) cl3
  have m3_eq : mass p3 q3 = occupied (p3 j) (q3 j) + occupied (p3 i) (q3 i) :=
    total_pair j i ne _ (fun x hxj hxi => by
      rw [hp3 x (not_or_intro hxj hxi), hq3 x (not_or_intro hxj hxi)]; rfl)
  have d3_eq : clash p3 q3 = cross (p3 j) (q3 j) + cross (p3 i) (q3 i) :=
    total_pair j i ne _ (fun x hxj hxi => by
      rw [hp3 x (not_or_intro hxj hxi), hq3 x (not_or_intro hxj hxi)]; rfl)
  have m3_le : mass p3 q3 ≤ 2 := by have := cap_occ (p3 j) (q3 j); have := cap_occ (p3 i) (q3 i); omega
  have d3_le : clash p3 q3 ≤ 2 := by have := cap_cross (p3 j) (q3 j); have := cap_cross (p3 i) (q3 i); omega
  have f4 := (round_flow l4 h4 p3 q3).2.2
  have f5 := (round_flow l5 h5 (roundP p3 l4) (roundP q3 l4)).2.2
  let p5 := roundP (roundP p3 l4) l5
  let q5 := roundP (roundP q3 l4) l5
  have tp5 : TargetPa p5 := five_rows h1 h2 h3 h4 h5 v (zAt i) (fun _ => rfl)
  have tq5 : TargetPa q5 := five_rows h1 h2 h3 h4 h5 v (zAt j) (fun _ => rfl)
  have tr5 : TargetPa (joinP p5 q5) := by
    have f := five_rows h1 h2 h3 h4 h5 v (joinP (zAt i) (zAt j)) (fun _ => rfl)
    unfold fiveP lastThree lastTwo at f
    rw [localsP_join, roundP_join, roundP_join, roundP_join, roundP_join, roundP_join] at f
    exact f
  have wp5 : 7 ≤ wt p5 := target_distance _ tp5 (pos_five_zAt h1 h2 h3 h4 h5 i)
  have wq5 : 7 ≤ wt q5 := target_distance _ tq5 (pos_five_zAt h1 h2 h3 h4 h5 j)
  have wr5 : 7 ≤ wt (joinP p5 q5) := by
    have hpos := pos_five_pair (s := s) h1 h2 h3 h4 h5 (Ne.symm ne)
    unfold fiveP lastThree lastTwo at hpos
    rw [localsP_join, roundP_join, roundP_join, roundP_join, roundP_join, roundP_join] at hpos
    exact target_distance _ tr5 hpos
  have trip := weight_triple p5 q5
  have bound5 : mass p5 q5 + clash p5 q5 ≤ 10 := by
    change mass (roundP (roundP p3 l4) l5) (roundP (roundP q3 l4) l5) +
           clash (roundP (roundP p3 l4) l5) (roundP (roundP q3 l4) l5) ≤ 10
    omega
  omega

/-! ### Finite Subset & Matching Counting Lemmas on `Fin 23` -/

private theorem ends_length_eq (g : List Pair) : (ends g).length = 2 * g.length := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    change (e.1 :: e.2 :: ends g).length = 2 * (g.length + 1)
    rw [List.length_cons, List.length_cons, ih]; omega

private theorem filter_compl_sum {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases ha : p a <;> simp [List.filter, ha] <;> omega

private theorem filter_inter_ge {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter p).length + (xs.filter q).length ≤ xs.length + (xs.filter (fun x => p x && q x)).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq] <;> omega

private theorem filter_triple_disjoint {α : Type} (xs : List α) (p q r : α → Bool)
    (h : ∀ x ∈ xs, !(p x && q x && r x) = true) :
    (xs.filter p).length + (xs.filter q).length + (xs.filter r).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hxs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;>
      simp [List.filter, hp, hq, hr] at ha ⊢
    all_goals omega

private theorem filter_subset_le {α : Type} {xs ys : List α} (nx : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length :=
  nx.length_le_of_subset sub

private theorem wires_filter_ends_eq (l : Layer) (hl : l.valid) :
    (wires.filter (fun i => decide (i ∈ ends l.gates))).length = 2 * l.gates.length := by
  have h1 : (wires.filter (fun i => decide (i ∈ ends l.gates))).length ≤ (ends l.gates).length := by
    apply filter_subset_le ((List.nodup_finRange 23).filter _)
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have h2 : (ends l.gates).length ≤ (wires.filter (fun i => decide (i ∈ ends l.gates))).length := by
    apply filter_subset_le hl
    intro x hx
    exact List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
  rw [ends_length_eq] at h1 h2
  omega

private theorem wires_filter_idle_eq (l : Layer) (hl : l.valid) :
    (wires.filter (fun i => decide (i ∉ ends l.gates))).length = 23 - 2 * l.gates.length := by
  have hsum := filter_compl_sum wires (fun i => decide (i ∈ ends l.gates))
  have hact := wires_filter_ends_eq l hl
  have hlen : wires.length = 23 := List.length_finRange
  have heq : (wires.filter (fun i => !decide (i ∈ ends l.gates))) =
      (wires.filter (fun i => decide (i ∉ ends l.gates))) := by
    congr 1
  rw [heq, hact, hlen] at hsum
  omega

private theorem wires_filter_eq_ends_filter (l : Layer) (hl : l.valid) (S : Wire → Bool)
    (sub : ∀ x, S x = true → x ∈ ends l.gates) :
    (wires.filter S).length = ((ends l.gates).filter S).length := by
  have h1 : (wires.filter S).length ≤ ((ends l.gates).filter S).length := by
    apply filter_subset_le ((List.nodup_finRange 23).filter _)
    intro x hx
    have hs := (List.mem_filter.mp hx).2
    exact List.mem_filter.mpr ⟨sub x hs, hs⟩
  have h2 : ((ends l.gates).filter S).length ≤ (wires.filter S).length := by
    apply filter_subset_le (hl.filter _)
    intro x hx
    exact List.mem_filter.mpr ⟨List.mem_finRange x, (List.mem_filter.mp hx).2⟩
  omega

private theorem ends_filter_le_gates (g : List Pair) (S : Wire → Bool)
    (no_both : ∀ e ∈ g, !(S e.1 && S e.2) = true) :
    ((ends g).filter S).length ≤ g.length := by
  induction g with
  | nil => simp [ends]
  | cons e g ih =>
    have he := no_both e List.mem_cons_self
    have hg := ih (fun u hu => no_both u (List.mem_cons_of_mem _ hu))
    change ((e.1 :: e.2 :: ends g).filter S).length ≤ g.length + 1
    cases h1 : S e.1 <;> cases h2 : S e.2 <;> simp [List.filter, h1, h2] at he ⊢ <;> omega

private theorem ends_filter_le_partner (g : List Pair) (S T : Wire → Bool)
    (no_both : ∀ e ∈ g, !(S e.1 && S e.2) = true)
    (partner : ∀ e ∈ g, (S e.1 = true → T e.2 = true) ∧ (S e.2 = true → T e.1 = true)) :
    ((ends g).filter S).length ≤ ((ends g).filter T).length := by
  induction g with
  | nil => simp [ends]
  | cons e g ih =>
    have he := no_both e List.mem_cons_self
    have hp := partner e List.mem_cons_self
    have hg := ih (fun u hu => no_both u (List.mem_cons_of_mem _ hu))
      (fun u hu => partner u (List.mem_cons_of_mem _ hu))
    change ((e.1 :: e.2 :: ends g).filter S).length ≤ ((e.1 :: e.2 :: ends g).filter T).length
    cases h1 : S e.1 <;> cases h2 : S e.2
    · cases t1 : T e.1 <;> cases t2 : T e.2 <;> simp [List.filter, h1, h2, t1, t2] <;> omega
    · have t1 := hp.2 h2
      cases t2 : T e.2 <;> simp [List.filter, h1, h2, t1, t2] <;> omega
    · have t2 := hp.1 h1
      cases t1 : T e.1 <;> simp [List.filter, h1, h2, t1, t2] <;> omega
    · simp [h1, h2] at he

private theorem ends_filter_two_le_both (g : List Pair) (S T : Wire → Bool)
    (no_both : ∀ e ∈ g, !(S e.1 && S e.2) = true)
    (both_T : ∀ e ∈ g, (S e.1 = true ∨ S e.2 = true) → T e.1 = true ∧ T e.2 = true) :
    2 * ((ends g).filter S).length ≤ ((ends g).filter T).length := by
  induction g with
  | nil => simp [ends]
  | cons e g ih =>
    have he := no_both e List.mem_cons_self
    have hb := both_T e List.mem_cons_self
    have hg := ih (fun u hu => no_both u (List.mem_cons_of_mem _ hu))
      (fun u hu => both_T u (List.mem_cons_of_mem _ hu))
    change 2 * ((e.1 :: e.2 :: ends g).filter S).length ≤ ((e.1 :: e.2 :: ends g).filter T).length
    cases h1 : S e.1 <;> cases h2 : S e.2
    · cases t1 : T e.1 <;> cases t2 : T e.2 <;> simp [List.filter, h1, h2, t1, t2] <;> omega
    · obtain ⟨t1, t2⟩ := hb (.inr h2)
      simp [List.filter, h1, h2, t1, t2]; omega
    · obtain ⟨t1, t2⟩ := hb (.inl h1)
      simp [List.filter, h1, h2, t1, t2]; omega
    · simp [h1, h2] at he

private theorem closed_of_mem_gate {g : List Pair} (hg : Good g) {e : Pair} (he : e ∈ g) :
    e.1 ≠ e.2 ∧ ClosedOn g (fun x => x = e.2 ∨ x = e.1) := by
  induction g with
  | nil => contradiction
  | cons u g ih =>
    obtain ⟨ne, hx, hy, gg⟩ := good_cons hg
    rcases List.mem_cons.mp he with rfl | he'
    · refine ⟨ne, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · simp
      · obtain ⟨hz1, hz2⟩ := mem_ends hz'
        exact iff_of_false (by rintro (h | h); exact hy (h ▸ hz1); exact hx (h ▸ hz1))
          (by rintro (h | h); exact hy (h ▸ hz2); exact hx (h ▸ hz2))
    · obtain ⟨ene, cl⟩ := ih gg he'
      obtain ⟨he1, he2⟩ := mem_ends he'
      refine ⟨ene, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact iff_of_false (by rintro (h | h); exact hx (h.symm ▸ he2); exact hx (h.symm ▸ he1))
          (by rintro (h | h); exact hy (h.symm ▸ he2); exact hy (h.symm ▸ he1))
      · exact cl z hz'

/-- Master Theorem (EXP-023): Exact Full-Clifford Depth-5 Layer-Width Lower Bounds for Golay |0_L>.
    Holds for EVERY valid 5-layer Clifford circuit preparing `Golay.exactRay` (zero CSS restriction). -/
theorem depth5_width_bounds {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    (v : exactRay (output ⟨s, [l1, l2, l3, l4, l5]⟩)) :
    let w1 := l1.gates.length
    let w2 := l2.gates.length
    let w3 := l3.gates.length
    let w4 := l4.gates.length
    12 ≤ w1 + w2 + w3 ∧
    12 ≤ w1 + w2 + w4 ∧
    12 ≤ 2 * w1 + w3 ∧
    23 ≤ 2 * w1 + w2 + 2 * w3 ∧
    23 ≤ 2 * w1 + 2 * w2 + w3 ∧
    23 ≤ 2 * w1 + 2 * w2 + w4 ∧
    6 ≤ w1 + w2 := by
  intro w1 w2 w3 w4
  let i1 : Wire → Bool := fun x => decide (x ∉ ends l1.gates)
  let i2 : Wire → Bool := fun x => decide (x ∉ ends l2.gates)
  let i3 : Wire → Bool := fun x => decide (x ∉ ends l3.gates)
  let i4 : Wire → Bool := fun x => decide (x ∉ ends l4.gates)
  have c1 : (wires.filter i1).length = 23 - 2 * w1 := wires_filter_idle_eq l1 h1
  have c2 : (wires.filter i2).length = 23 - 2 * w2 := wires_filter_idle_eq l2 h2
  have c3 : (wires.filter i3).length = 23 - 2 * w3 := wires_filter_idle_eq l3 h3
  have c4 : (wires.filter i4).length = 23 - 2 * w4 := wires_filter_idle_eq l4 h4
  have w1_le : 2 * w1 ≤ 23 := by
    have := wires_filter_ends_eq l1 h1
    have := filter_compl_sum wires (fun i => decide (i ∈ ends l1.gates))
    have hlen : wires.length = 23 := List.length_finRange
    omega
  have w2_le : 2 * w2 ≤ 23 := by
    have := wires_filter_ends_eq l2 h2
    have := filter_compl_sum wires (fun i => decide (i ∈ ends l2.gates))
    have hlen : wires.length = 23 := List.length_finRange
    omega
  have w3_le : 2 * w3 ≤ 23 := by
    have := wires_filter_ends_eq l3 h3
    have := filter_compl_sum wires (fun i => decide (i ∈ ends l3.gates))
    have hlen : wires.length = 23 := List.length_finRange
    omega
  have w4_le : 2 * w4 ≤ 23 := by
    have := wires_filter_ends_eq l4 h4
    have := filter_compl_sum wires (fun i => decide (i ∈ ends l4.gates))
    have hlen : wires.length = 23 := List.length_finRange
    omega

  -- Bound 1: 12 ≤ w1 + w2 + w3 (from I1 ∩ I2 ∩ I3 = ∅)
  have b_123 : 12 ≤ w1 + w2 + w3 := by
    have ht := filter_triple_disjoint wires i1 i2 i3 (fun x _ => by
      by_cases a : x ∉ ends l1.gates <;> by_cases b : x ∉ ends l2.gates <;> by_cases c : x ∉ ends l3.gates
      · exfalso; exact no_triple_idle_123 h1 h2 h3 h4 h5 v a b c
      all_goals simp [i1, i2, i3, a, b, c])
    have hlen : wires.length = 23 := List.length_finRange
    omega

  -- Bound 2: 12 ≤ w1 + w2 + w4 (from I1 ∩ I2 ∩ I4 = ∅)
  have b_124 : 12 ≤ w1 + w2 + w4 := by
    have ht := filter_triple_disjoint wires i1 i2 i4 (fun x _ => by
      by_cases a : x ∉ ends l1.gates <;> by_cases b : x ∉ ends l2.gates <;> by_cases c : x ∉ ends l4.gates
      · exfalso; exact no_idle_124 h1 h2 h3 h4 h5 v a b c
      all_goals simp [i1, i2, i4, a, b, c])
    have hlen : wires.length = 23 := List.length_finRange
    omega

  -- Bounds 3 & 4: Inject I1 ∩ I3 via L2 into ends(L1)
  let s13 : Wire → Bool := fun x => i1 x && i3 x
  let a1 : Wire → Bool := fun x => decide (x ∈ ends l1.gates)
  have s13_in_l2 : ∀ x, s13 x = true → x ∈ ends l2.gates := by
    intro x hx
    simp only [s13, i1, i3, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact Classical.byContradiction (fun h => no_triple_idle_123 h1 h2 h3 h4 h5 v hx.1 h hx.2)
  have s13_no_both : ∀ e ∈ l2.gates, !(s13 e.1 && s13 e.2) = true := by
    intro e he
    obtain ⟨ene, cl2⟩ := closed_of_mem_gate h2 he
    by_cases h1e : s13 e.1 = true
    · by_cases h2e : s13 e.2 = true
      · simp only [s13, i1, i3, Bool.and_eq_true, decide_eq_true_eq] at h1e h2e
        exfalso
        exact no_idle_l1_pair_in_l2_idle_l3 h1 h2 h3 h4 h5 v (Ne.symm ene) h1e.1 h2e.1 cl2 h1e.2
      · simp [h1e, h2e]
    · simp [h1e]
  have s13_partner : ∀ e ∈ l2.gates, (s13 e.1 = true → a1 e.2 = true) ∧ (s13 e.2 = true → a1 e.1 = true) := by
    intro e he
    obtain ⟨ene, cl2⟩ := closed_of_mem_gate h2 he
    constructor
    · intro h1e
      simp only [s13, i1, i3, Bool.and_eq_true, decide_eq_true_eq] at h1e
      simp only [a1, decide_eq_true_eq]
      exact Classical.byContradiction (fun h =>
        no_idle_l1_pair_in_l2_idle_l3 h1 h2 h3 h4 h5 v (Ne.symm ene) h1e.1 h cl2 h1e.2)
    · intro h2e
      simp only [s13, i1, i3, Bool.and_eq_true, decide_eq_true_eq] at h2e
      simp only [a1, decide_eq_true_eq]
      have cl2' : ClosedOn l2.gates (fun x => x = e.1 ∨ x = e.2) :=
        fun u hu => by simpa only [or_comm] using cl2 u hu
      exact Classical.byContradiction (fun h =>
        no_idle_l1_pair_in_l2_idle_l3 h1 h2 h3 h4 h5 v ene h2e.1 h cl2' h2e.2)
  have s13_ge : (wires.filter i1).length + (wires.filter i3).length ≤ 23 + (wires.filter s13).length := by
    have h := filter_inter_ge wires i1 i3
    change (wires.filter i1).length + (wires.filter i3).length ≤ wires.length + (wires.filter s13).length at h
    have hlen : wires.length = 23 := List.length_finRange
    omega
  have s13_eq : (wires.filter s13).length = ((ends l2.gates).filter s13).length :=
    wires_filter_eq_ends_filter l2 h2 s13 s13_in_l2
  have s13_le_w2 : ((ends l2.gates).filter s13).length ≤ w2 :=
    ends_filter_le_gates l2.gates s13 s13_no_both
  have s13_le_a1 : ((ends l2.gates).filter s13).length ≤ (wires.filter a1).length := by
    have hp := ends_filter_le_partner l2.gates s13 a1 s13_no_both s13_partner
    have hsub : ((ends l2.gates).filter a1).length ≤ (wires.filter a1).length :=
      filter_subset_le (h2.filter _) (fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, (List.mem_filter.mp hx).2⟩)
    omega
  have a1_eq : (wires.filter a1).length = 2 * w1 := wires_filter_ends_eq l1 h1
  have b_2w1_w3 : 12 ≤ 2 * w1 + w3 := by omega
  have b_2w1_w2_2w3 : 23 ≤ 2 * w1 + w2 + 2 * w3 := by omega

  -- Bounds 5, 6, 7: Inject I1 ∩ I2 via L3 into ends(L4) (both endpoints active in L4!)
  let s12 : Wire → Bool := fun x => i1 x && i2 x
  let a4 : Wire → Bool := fun x => decide (x ∈ ends l4.gates)
  have s12_in_l3 : ∀ x, s12 x = true → x ∈ ends l3.gates := by
    intro x hx
    simp only [s12, i1, i2, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact Classical.byContradiction (fun h => no_triple_idle_123 h1 h2 h3 h4 h5 v hx.1 hx.2 h)
  have s12_no_both : ∀ e ∈ l3.gates, !(s12 e.1 && s12 e.2) = true := by
    intro e he
    obtain ⟨ene, cl3⟩ := closed_of_mem_gate h3 he
    by_cases h1e : s12 e.1 = true
    · by_cases h2e : s12 e.2 = true
      · simp only [s12, i1, i2, Bool.and_eq_true, decide_eq_true_eq] at h1e h2e
        exfalso
        exact no_idle_l12_pair_in_l3 h1 h2 h3 h4 h5 v (Ne.symm ene) h1e.1 h2e.1 h1e.2 h2e.2 cl3
      · simp [h1e, h2e]
    · simp [h1e]
  have s12_both_a4 : ∀ e ∈ l3.gates, (s12 e.1 = true ∨ s12 e.2 = true) → a4 e.1 = true ∧ a4 e.2 = true := by
    intro e he hor
    obtain ⟨ene, cl3⟩ := closed_of_mem_gate h3 he
    rcases hor with h1e | h2e
    · simp only [s12, i1, i2, Bool.and_eq_true, decide_eq_true_eq] at h1e
      simp only [a4, decide_eq_true_eq]
      exact ⟨Classical.byContradiction (fun h => no_idle_l4_of_l12_pair_in_l3 h1 h2 h3 h4 h5 v (Ne.symm ene) h1e.1 h1e.2 cl3 (.inr rfl) h),
             Classical.byContradiction (fun h => no_idle_l4_of_l12_pair_in_l3 h1 h2 h3 h4 h5 v (Ne.symm ene) h1e.1 h1e.2 cl3 (.inl rfl) h)⟩
    · simp only [s12, i1, i2, Bool.and_eq_true, decide_eq_true_eq] at h2e
      have cl3' : ClosedOn l3.gates (fun x => x = e.1 ∨ x = e.2) :=
        fun u hu => by simpa only [or_comm] using cl3 u hu
      simp only [a4, decide_eq_true_eq]
      exact ⟨Classical.byContradiction (fun h => no_idle_l4_of_l12_pair_in_l3 h1 h2 h3 h4 h5 v ene h2e.1 h2e.2 cl3' (.inl rfl) h),
             Classical.byContradiction (fun h => no_idle_l4_of_l12_pair_in_l3 h1 h2 h3 h4 h5 v ene h2e.1 h2e.2 cl3' (.inr rfl) h)⟩
  have s12_ge : (wires.filter i1).length + (wires.filter i2).length ≤ 23 + (wires.filter s12).length := by
    have h := filter_inter_ge wires i1 i2
    change (wires.filter i1).length + (wires.filter i2).length ≤ wires.length + (wires.filter s12).length at h
    have hlen : wires.length = 23 := List.length_finRange
    omega
  have s12_eq : (wires.filter s12).length = ((ends l3.gates).filter s12).length :=
    wires_filter_eq_ends_filter l3 h3 s12 s12_in_l3
  have s12_le_w3 : ((ends l3.gates).filter s12).length ≤ w3 :=
    ends_filter_le_gates l3.gates s12 s12_no_both
  have s12_two_le_a4 : 2 * ((ends l3.gates).filter s12).length ≤ (wires.filter a4).length := by
    have hb := ends_filter_two_le_both l3.gates s12 a4 s12_no_both s12_both_a4
    have hsub : ((ends l3.gates).filter a4).length ≤ (wires.filter a4).length :=
      filter_subset_le (h3.filter _) (fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, (List.mem_filter.mp hx).2⟩)
    omega
  have a4_eq : (wires.filter a4).length = 2 * w4 := wires_filter_ends_eq l4 h4
  have b_2w1_2w2_w3 : 23 ≤ 2 * w1 + 2 * w2 + w3 := by omega
  have b_2w1_2w2_w4 : 23 ≤ 2 * w1 + 2 * w2 + w4 := by omega
  have b_w1_w2 : 6 ≤ w1 + w2 := by omega

  exact ⟨b_123, b_124, b_2w1_w3, b_2w1_w2_2w3, b_2w1_2w2_w3, b_2w1_2w2_w4, b_w1_w2⟩

end Golay
