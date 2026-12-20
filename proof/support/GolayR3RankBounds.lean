import Proof.Lemmas.Lower

/-! # EXP-029: Formally Proven Exact Low-Weight Stabilizer Rank Bounds at the 3-Layer Boundary

Directly over the canonical full ancilla-free 23-qubit Clifford model (`Proof.Core`),
for ANY three-layer prefix `(s, l1, l2, l3)` starting from `|0⟩^{⊗23}` with layer widths
`w1 = l1.gates.length` and `w2 = l2.gates.length`, we prove that the evolved 23-qubit
stabilizer group `S3 = { threeP s l1 l2 l3 u | Xs u = emptyW }` contains:

1. An F_2-linearly independent subset `B4 ⊆ S3` of stabilizers of Pauli weight `≤ 4` with
   `B4.length ≥ 23 - 2 * w1` AND `B4.length ≥ 23 - 2 * w2`
   (in particular `r4 ≥ max(23 - 2*w1, 23 - 2*w2) ≥ 1`, since `2 * w1 ≤ 22` and `2 * w2 ≤ 22`).
2. An F_2-linearly independent subset `B6 ⊆ S3` of stabilizers of Pauli weight `≤ 6` with
   `B6.length ≥ 23 - w1`
   (in particular `r6 ≥ 23 - w1 ≥ 12`, since `w1 ≤ 11`).

Consequently, EVERY `R3` state obtained by peeling the final two layers of ANY valid
5-layer ancilla-free Clifford preparation circuit (not restricted to CSS) MUST satisfy:
- `r4 ≥ 1`, `r6 ≥ 12`,
- `2 * w1 ≥ 23 - r4`, `w1 ≥ 23 - r6`, `2 * w2 ≥ 23 - r4`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace Golay

/-- Three-layer forward Pauli conjugation under `(s, l1, l2, l3)`. -/
def threeP (s : List Local) (l1 l2 l3 : Layer) (p : Pa) : Pa :=
  roundP (roundP (roundP (localsP p s) l1) l2) l3

/-- Pure-Z Pauli on `Fin 23` (elements of the initial stabilizer group of `|0⟩^{⊗23}`). -/
def PureZ (u : Pa) : Prop := ∀ i : Wire, (u i).1 = false

/-- Output stabilizer belonging to the 3-layer prefix state. -/
def InPrefixStab (s : List Local) (l1 l2 l3 : Layer) (p : Pa) : Prop :=
  ∃ u : Pa, PureZ u ∧ threeP s l1 l2 l3 u = p

/-- F_2 linear combination (product in the unsigned Pauli group) of a list of Paulis. -/
def pauliComb : List Bool → List Pa → Pa
  | [], _ => fun _ => off
  | _, [] => fun _ => off
  | b :: bs, p :: ps =>
    if b then joinP p (pauliComb bs ps) else pauliComb bs ps

/-- Exact F_2 linear independence of a list of Pauli operators. -/
def PauliLinIndep (ps : List Pa) : Prop :=
  ∀ cs : List Bool, cs.length = ps.length → (∃ b ∈ cs, b = true) → 0 < wt (pauliComb cs ps)

private theorem zero_pa : ∀ i : Wire, (fun _ : Wire => off) i = off := fun _ => rfl

private theorem joinP_off_left (p : Pa) : joinP (fun _ => off) p = p := by
  funext i
  change mix off (p i) = p i
  cases p i with
  | mk a b => cases a <;> cases b <;> rfl

private theorem joinP_off_right (p : Pa) : joinP p (fun _ => off) = p := by
  funext i
  change mix (p i) off = p i
  cases p i with
  | mk a b => cases a <;> cases b <;> rfl

private theorem localsP_off (ls : List Local) : localsP (fun _ => off) ls = (fun _ => off) := by
  induction ls with
  | nil => rfl
  | cons o ls ih =>
    have h1 : oneP (fun _ => off) o = (fun _ => off) := by
      funext i; cases o <;> simp [oneP, hAxis, sAxis, off]
    unfold localsP
    rw [List.foldl_cons, h1]
    exact ih

private theorem gatesP_off (g : List Pair) : gatesP (fun _ => off) g = (fun _ => off) := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    have h1 : cxP (fun _ => off) e = (fun _ => off) := by
      funext i; simp [cxP, ctrl, targ, off]
    unfold gatesP
    rw [List.foldl_cons, h1]
    exact ih

private theorem roundP_off (l : Layer) : roundP (fun _ => off) l = (fun _ => off) := by
  unfold roundP
  rw [gatesP_off, localsP_off]

private theorem threeP_off (s : List Local) (l1 l2 l3 : Layer) :
    threeP s l1 l2 l3 (fun _ => off) = (fun _ => off) := by
  unfold threeP
  rw [localsP_off, roundP_off, roundP_off, roundP_off]

private theorem threeP_join (s : List Local) (l1 l2 l3 : Layer) (p q : Pa) :
    threeP s l1 l2 l3 (joinP p q) = joinP (threeP s l1 l2 l3 p) (threeP s l1 l2 l3 q) := by
  unfold threeP
  rw [localsP_join, roundP_join, roundP_join, roundP_join]

private theorem threeP_comb (s : List Local) (l1 l2 l3 : Layer) :
    ∀ (cs : List Bool) (us : List Pa), cs.length = us.length →
      threeP s l1 l2 l3 (pauliComb cs us) = pauliComb cs (us.map (threeP s l1 l2 l3))
  | [], [], _ => threeP_off s l1 l2 l3
  | b :: bs, u :: us, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.map_cons, pauliComb]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact threeP_comb s l1 l2 l3 bs us hlen
    · simp only [↓reduceIte]
      rw [threeP_join, threeP_comb s l1 l2 l3 bs us hlen]

private theorem pos_round {l : Layer} (hl : l.valid) {p : Pa} (hp : 0 < wt p) :
    0 < wt (roundP p l) := by
  have h := (step_wt l hl p).2
  omega

private theorem threeP_pos {s : List Local} {l1 l2 l3 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) {u : Pa} (hu : 0 < wt u) :
    0 < wt (threeP s l1 l2 l3 u) := by
  unfold threeP
  have h0 : 0 < wt (localsP u s) := by rw [locals_wt]; exact hu
  exact pos_round h3 (pos_round h2 (pos_round h1 h0))

private theorem linIndep_map_threeP {s : List Local} {l1 l2 l3 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) {us : List Pa}
    (hi : PauliLinIndep us) : PauliLinIndep (us.map (threeP s l1 l2 l3)) := by
  intro cs hlen hne
  rw [List.length_map] at hlen
  rw [← threeP_comb s l1 l2 l3 cs us hlen]
  exact threeP_pos h1 h2 h3 (hi cs hlen hne)

private theorem pureZ_zAt (i : Wire) : PureZ (zAt i) := fun _ => rfl

private theorem pureZ_join {u v : Pa} (hu : PureZ u) (hv : PureZ v) : PureZ (joinP u v) := by
  intro j
  change ((u j).1 ^^ (v j).1) = false
  rw [hu j, hv j]; rfl

private theorem inside_comb {A : Wire → Prop} :
    ∀ (cs : List Bool) (us : List Pa),
      (∀ u ∈ us, Inside A u) → Inside A (pauliComb cs us)
  | [], _, _ => fun _ _ => rfl
  | _ :: _, [], _ => fun _ _ => rfl
  | b :: bs, u :: us, hin => by
    have hu : Inside A u := hin u List.mem_cons_self
    have hus : Inside A (pauliComb bs us) :=
      inside_comb bs us (fun v hv => hin v (List.mem_cons_of_mem _ hv))
    simp only [pauliComb]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hus
    · simp only [↓reduceIte]; exact in_join hu hus

private theorem wt_pos_of_ne_off {p : Pa} {w : Wire} (hw : p w ≠ off) : 0 < wt p := by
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

private theorem inside_disjoint_linIndep {A B : Wire → Prop}
    (hdisj : ∀ x, A x → ¬B x)
    {us vs : List Pa}
    (hAu : ∀ u ∈ us, Inside A u) (hBv : ∀ v ∈ vs, Inside B v)
    (hiu : PauliLinIndep us) (hiv : PauliLinIndep vs) :
    PauliLinIndep (us ++ vs) := by
  intro cs hlen hne
  have htake_len : (cs.take us.length).length = us.length := by
    rw [List.length_take, hlen, List.length_append]; omega
  have hdrop_len : (cs.drop us.length).length = vs.length := by
    rw [List.length_drop, hlen, List.length_append]; omega
  have hsplit : pauliComb cs (us ++ vs) =
      joinP (pauliComb (cs.take us.length) us) (pauliComb (cs.drop us.length) vs) := by
    have aux : ∀ (l1 : List Pa) (c : List Bool), c.length = l1.length + vs.length →
        pauliComb c (l1 ++ vs) =
          joinP (pauliComb (c.take l1.length) l1) (pauliComb (c.drop l1.length) vs) := by
      intro l1
      induction l1 with
      | nil =>
        intro c _
        simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero, pauliComb,
          joinP_off_left]
      | cons u l1 ih =>
        intro c hc
        cases c with
        | nil => simp only [List.length_nil, List.length_cons] at hc; omega
        | cons b bs =>
          simp only [List.length_cons] at hc
          have hc' : bs.length = l1.length + vs.length := by omega
          have hrec := ih bs hc'
          simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
            pauliComb]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
          · simp only [↓reduceIte]; rw [hrec]
            funext i
            cases u i; cases pauliComb (bs.take l1.length) l1 i; cases pauliComb (bs.drop l1.length) vs i
            simp [joinP, mix]
    rw [List.length_append] at hlen
    exact aux us cs hlen
  have hne_or : (∃ b ∈ cs.take us.length, b = true) ∨ (∃ b ∈ cs.drop us.length, b = true) := by
    obtain ⟨b, hb, rfl⟩ := hne
    have hcat : cs.take us.length ++ cs.drop us.length = cs := List.take_append_drop us.length cs
    rw [← hcat, List.mem_append] at hb
    rcases hb with h1 | h2
    · exact .inl ⟨true, h1, rfl⟩
    · exact .inr ⟨true, h2, rfl⟩
  have hA : Inside A (pauliComb (cs.take us.length) us) := inside_comb _ _ hAu
  have hB : Inside B (pauliComb (cs.drop us.length) vs) := inside_comb _ _ hBv
  rw [hsplit]
  rcases hne_or with hne1 | hne2
  · have hpos := hiu (cs.take us.length) htake_len hne1
    have hex : ∃ w : Wire, pauliComb (cs.take us.length) us w ≠ off := by
      apply Classical.byContradiction
      intro hall
      have hz : wt (pauliComb (cs.take us.length) us) = 0 := by
        unfold wt
        have hzero : ∀ l : List Wire, over l (fun i => active (pauliComb (cs.take us.length) us i)) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons a l ih =>
            have ha : pauliComb (cs.take us.length) us a = off :=
              Classical.byContradiction (fun hn => hall ⟨a, hn⟩)
            rw [over_cons, ha, ih]; rfl
        exact hzero wires
      omega
    obtain ⟨w, hw⟩ := hex
    have hwA : A w := Classical.byContradiction (fun hna => hw (hA w hna))
    have hwB : pauliComb (cs.drop us.length) vs w = off := hB w (hdisj w hwA)
    apply wt_pos_of_ne_off (w := w)
    show mix (pauliComb (cs.take us.length) us w) (pauliComb (cs.drop us.length) vs w) ≠ off
    rw [hwB]
    have hmo : ∀ a : Axis, mix a off = a := by decide
    rw [hmo]; exact hw
  · have hpos := hiv (cs.drop us.length) hdrop_len hne2
    have hex : ∃ w : Wire, pauliComb (cs.drop us.length) vs w ≠ off := by
      apply Classical.byContradiction
      intro hall
      have hz : wt (pauliComb (cs.drop us.length) vs) = 0 := by
        unfold wt
        have hzero : ∀ l : List Wire, over l (fun i => active (pauliComb (cs.drop us.length) vs i)) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons a l ih =>
            have ha : pauliComb (cs.drop us.length) vs a = off :=
              Classical.byContradiction (fun hn => hall ⟨a, hn⟩)
            rw [over_cons, ha, ih]; rfl
        exact hzero wires
      omega
    obtain ⟨w, hw⟩ := hex
    have hwB : B w := Classical.byContradiction (fun hnb => hw (hB w hnb))
    have hwA : pauliComb (cs.take us.length) us w = off :=
      hA w (fun hna => hdisj w hna hwB)
    apply wt_pos_of_ne_off (w := w)
    show mix (pauliComb (cs.take us.length) us w) (pauliComb (cs.drop us.length) vs w) ≠ off
    rw [hwA]
    have hmo : ∀ a : Axis, mix off a = a := by decide
    rw [hmo]; exact hw

/-! ### Core Per-Factor Weight Bounds After Layers 1, 2, 3 -/

private theorem single_factor_wt_le_4 {s : List Local} {l1 l2 l3 : Layer}
    (h2 : l2.valid) (h3 : l3.valid) {i : Wire} (hi1 : i ∉ ends l1.gates) :
    wt (threeP s l1 l2 l3 (zAt i)) ≤ 4 := by
  have hp1 : Inside (fun x => x = i) (firstRow s l1 i) := first_in s rfl (closed_idle hi1)
  have cap : ∀ a : Axis, active a ≤ 1 := by decide
  have w1 : wt (firstRow s l1 i) ≤ 1 := by
    have eq : wt (firstRow s l1 i) = active (firstRow s l1 i i) :=
      total_single i (fun x => active (firstRow s l1 i x)) (fun j hj => by rw [hp1 j hj]; rfl)
    have := cap (firstRow s l1 i i)
    omega
  have w2 := (step_wt l2 h2 (firstRow s l1 i)).1
  have w3 := (step_wt l3 h3 (roundP (firstRow s l1 i) l2)).1
  change wt (roundP (roundP (firstRow s l1 i) l2) l3) ≤ 4
  omega

private theorem pair_initial_bounds {s : List Local} {l1 : Layer}
    {a b : Wire} (ne : a ≠ b) (cl1 : ClosedOn l1.gates (fun x => x = a ∨ x = b)) :
    let p1 := firstRow s l1 a
    let q1 := firstRow s l1 b
    wt p1 ≤ 2 ∧ wt q1 ≤ 2 ∧ mass p1 q1 ≤ 2 ∧ clash p1 q1 ≤ 2 ∧
    mass p1 q1 = occupied (p1 a) (q1 a) + occupied (p1 b) (q1 b) ∧
    clash p1 q1 = cross (p1 a) (q1 a) + cross (p1 b) (q1 b) := by
  intro p1 q1
  have hp1 : Inside (fun x => x = a ∨ x = b) p1 := first_in s (.inl rfl) cl1
  have hq1 : Inside (fun x => x = a ∨ x = b) q1 := first_in s (.inr rfl) cl1
  have hwp : wt p1 = active (p1 a) + active (p1 b) :=
    total_pair a b ne _ (fun x ha hb => by rw [hp1 x (not_or_intro ha hb)]; rfl)
  have hwq : wt q1 = active (q1 a) + active (q1 b) :=
    total_pair a b ne _ (fun x ha hb => by rw [hq1 x (not_or_intro ha hb)]; rfl)
  have hm : mass p1 q1 = occupied (p1 a) (q1 a) + occupied (p1 b) (q1 b) :=
    total_pair a b ne _ (fun x ha hb => by rw [hp1 x (not_or_intro ha hb), hq1 x (not_or_intro ha hb)]; rfl)
  have hd : clash p1 q1 = cross (p1 a) (q1 a) + cross (p1 b) (q1 b) :=
    total_pair a b ne _ (fun x ha hb => by rw [hp1 x (not_or_intro ha hb), hq1 x (not_or_intro ha hb)]; rfl)
  have ca : ∀ x : Axis, active x ≤ 1 := by decide
  have co : ∀ x y : Axis, occupied x y ≤ 1 := by decide
  have cc : ∀ x y : Axis, cross x y ≤ 1 := by decide
  have := ca (p1 a); have := ca (p1 b); have := ca (q1 a); have := ca (q1 b)
  have := co (p1 a) (q1 a); have := co (p1 b) (q1 b)
  have := cc (p1 a) (q1 a); have := cc (p1 b) (q1 b)
  omega

/-- Every Bell factor `(a, b)` in Layer 1 yields at least ONE nonidentity stabilizer of weight `≤ 6`
    after Layers 2 and 3 (using Ye's `round_flow` + `weight_triple`: `2*m3 + d3 ≤ 18`). -/
theorem bell_factor_has_wt_le_6 {s : List Local} {l1 l2 l3 : Layer}
    (h2 : l2.valid) (h3 : l3.valid)
    {a b : Wire} (ne : a ≠ b) (cl1 : ClosedOn l1.gates (fun x => x = a ∨ x = b)) :
    ∃ u : Pa, PureZ u ∧ Inside (fun x => x = a ∨ x = b) u ∧ 0 < wt u ∧
      wt (threeP s l1 l2 l3 u) ≤ 6 := by
  let p1 := firstRow s l1 a
  let q1 := firstRow s l1 b
  have hb := pair_initial_bounds (s := s) ne cl1
  have hm1 : mass p1 q1 ≤ 2 := hb.2.2.1
  have hd1 : clash p1 q1 ≤ 2 := hb.2.2.2.1
  have f2 := (round_flow l2 h2 p1 q1).2.2
  have f3 := (round_flow l3 h3 (roundP p1 l2) (roundP q1 l2)).2.2
  have ht := weight_triple (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3)
  have hsum : wt (roundP (roundP p1 l2) l3) + wt (roundP (roundP q1 l2) l3) +
      wt (joinP (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3)) ≤ 18 := by
    omega
  by_cases hpa : wt (roundP (roundP p1 l2) l3) ≤ 6
  · refine ⟨zAt a, pureZ_zAt a, fun x hx => ?_, by rw [zAt_wt]; omega, hpa⟩
    have hxa : x ≠ a := fun eq => hx (.inl eq)
    simp [zAt, hxa, off]
  · by_cases hqb : wt (roundP (roundP q1 l2) l3) ≤ 6
    · refine ⟨zAt b, pureZ_zAt b, fun x hx => ?_, by rw [zAt_wt]; omega, hqb⟩
      have hxb : x ≠ b := fun eq => hx (.inr eq)
      simp [zAt, hxb, off]
    · have hrc : wt (joinP (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3)) ≤ 6 := by omega
      refine ⟨joinP (zAt a) (zAt b), pureZ_join (pureZ_zAt a) (pureZ_zAt b), ?_, ?_, ?_⟩
      · exact in_join (fun x hx => by have : x ≠ a := fun e => hx (.inl e); simp [zAt, this, off])
                      (fun x hx => by have : x ≠ b := fun e => hx (.inr e); simp [zAt, this, off])
      · rw [(zAt_pair a b ne).1]; omega
      · rw [threeP_join]; exact hrc

/-- If at least one endpoint of a Layer-1 pair `(a, b)` is idle in Layer 2, then that pair yields
    at least ONE nonidentity stabilizer of weight `≤ 4` after Layers 2 and 3
    (using `idle_flow` + `round_flow` + `weight_triple`: `2*m3 + d3 ≤ 14`). -/
theorem bell_factor_one_idle_has_wt_le_4 {s : List Local} {l1 l2 l3 : Layer}
    (h2 : l2.valid) (h3 : l3.valid)
    {a b : Wire} (ne : a ≠ b) (cl1 : ClosedOn l1.gates (fun x => x = a ∨ x = b))
    (hidle : a ∉ ends l2.gates ∨ b ∉ ends l2.gates) :
    ∃ u : Pa, PureZ u ∧ Inside (fun x => x = a ∨ x = b) u ∧ 0 < wt u ∧
      wt (threeP s l1 l2 l3 u) ≤ 4 := by
  let p1 := firstRow s l1 a
  let q1 := firstRow s l1 b
  have hb := pair_initial_bounds (s := s) ne cl1
  have hm1_eq : mass p1 q1 = occupied (p1 a) (q1 a) + occupied (p1 b) (q1 b) := hb.2.2.2.2.1
  have hd1_eq : clash p1 q1 = cross (p1 a) (q1 a) + cross (p1 b) (q1 b) := hb.2.2.2.2.2
  have co : ∀ x y : Axis, occupied x y ≤ 1 := by decide
  have cc_le : ∀ x y : Axis, cross x y ≤ occupied x y := by decide
  have hsum : wt (roundP (roundP p1 l2) l3) + wt (roundP (roundP q1 l2) l3) +
      wt (joinP (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3)) ≤ 14 := by
    have f3 := (round_flow l3 h3 (roundP p1 l2) (roundP q1 l2)).2.2
    have ht := weight_triple (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3)
    have hca := cc_le (p1 a) (q1 a); have hcb := cc_le (p1 b) (q1 b)
    have hoa := co (p1 a) (q1 a); have hob := co (p1 b) (q1 b)
    rcases hidle with ha2 | hb2
    · have f2 := (idle_flow l2 h2 a ha2 p1 q1).2
      omega
    · have f2 := (idle_flow l2 h2 b hb2 p1 q1).2
      omega
  by_cases hpa : wt (roundP (roundP p1 l2) l3) ≤ 4
  · refine ⟨zAt a, pureZ_zAt a, fun x hx => ?_, by rw [zAt_wt]; omega, hpa⟩
    have hxa : x ≠ a := fun eq => hx (.inl eq)
    simp [zAt, hxa, off]
  · by_cases hqb : wt (roundP (roundP q1 l2) l3) ≤ 4
    · refine ⟨zAt b, pureZ_zAt b, fun x hx => ?_, by rw [zAt_wt]; omega, hqb⟩
      have hxb : x ≠ b := fun eq => hx (.inr eq)
      simp [zAt, hxb, off]
    · have hrc : wt (joinP (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3)) ≤ 4 := by omega
      refine ⟨joinP (zAt a) (zAt b), pureZ_join (pureZ_zAt a) (pureZ_zAt b), ?_, ?_, ?_⟩
      · exact in_join (fun x hx => by have : x ≠ a := fun e => hx (.inl e); simp [zAt, this, off])
                      (fun x hx => by have : x ≠ b := fun e => hx (.inr e); simp [zAt, this, off])
      · rw [(zAt_pair a b ne).1]; omega
      · rw [threeP_join]; exact hrc

/-- If BOTH endpoints of a Layer-1 pair `(a, b)` are idle in Layer 2, then BOTH `zAt a` and `zAt b`
    evolve to weight `≤ 4` after Layer 3. -/
theorem bell_factor_both_idle_wt_le_4 {s : List Local} {l1 l2 l3 : Layer}
    (h3 : l3.valid)
    {a b : Wire} (ne : a ≠ b) (cl1 : ClosedOn l1.gates (fun x => x = a ∨ x = b))
    (ha2 : a ∉ ends l2.gates) (hb2 : b ∉ ends l2.gates) :
    wt (threeP s l1 l2 l3 (zAt a)) ≤ 4 ∧ wt (threeP s l1 l2 l3 (zAt b)) ≤ 4 := by
  let p1 := firstRow s l1 a
  let q1 := firstRow s l1 b
  have hb := pair_initial_bounds (s := s) ne cl1
  have hwp1 : wt p1 ≤ 2 := hb.1
  have hwq1 : wt q1 ≤ 2 := hb.2.1
  have hp1 : Inside (fun x => x = a ∨ x = b) p1 := first_in s (.inl rfl) cl1
  have hq1 : Inside (fun x => x = a ∨ x = b) q1 := first_in s (.inr rfl) cl1
  have cl2 : ClosedOn l2.gates (fun x => x = a ∨ x = b) := by
    intro e he
    have ht := mem_ends he
    exact iff_of_false
      (by rintro (rfl | rfl); exact ha2 ht.1; exact hb2 ht.1)
      (by rintro (rfl | rfl); exact ha2 ht.2; exact hb2 ht.2)
  have fix_l2 : ∀ p : Pa, Inside (fun x => x = a ∨ x = b) p → gatesP p l2.gates = p := by
    intro p hp; funext x
    by_cases hx : x = a ∨ x = b
    · rcases hx with hx1 | hx2
      · subst hx1; exact gatesP_out p l2.gates x ha2
      · subst hx2; exact gatesP_out p l2.gates x hb2
    · rw [gates_in hp cl2 x hx, hp x hx]
  have wp2 : wt (roundP p1 l2) = wt p1 := by
    unfold roundP; rw [locals_wt, fix_l2 p1 hp1]
  have wq2 : wt (roundP q1 l2) = wt q1 := by
    unfold roundP; rw [locals_wt, fix_l2 q1 hq1]
  have s3p := (step_wt l3 h3 (roundP p1 l2)).1
  have s3q := (step_wt l3 h3 (roundP q1 l2)).1
  change wt (roundP (roundP p1 l2) l3) ≤ 4 ∧ wt (roundP (roundP q1 l2) l3) ≤ 4
  omega

/-! ### Assembling Independent Bases Across All Disjoint Layer-1 Factors -/

private theorem linIndep_singleton {u : Pa} (hu : 0 < wt u) : PauliLinIndep [u] := by
  intro cs hlen hne
  cases cs with
  | nil => simp at hlen
  | cons b bs =>
    cases bs with
    | cons _ _ => simp at hlen
    | nil =>
      obtain ⟨b', hb', rfl⟩ := hne
      simp only [List.mem_singleton] at hb'
      subst hb'
      simp only [pauliComb, joinP_off_right]
      exact hu

private theorem linIndep_pair_zAt {a b : Wire} (ne : a ≠ b) : PauliLinIndep [zAt a, zAt b] := by
  intro cs hlen hne
  cases cs with
  | nil => simp at hlen
  | cons b1 bs =>
    cases bs with
    | nil => simp at hlen
    | cons b2 bs2 =>
      cases bs2 with
      | cons _ _ => simp at hlen
      | nil =>
        cases b1 <;> cases b2
        · obtain ⟨x, hx, rfl⟩ := hne; simp at hx
        · simp only [pauliComb, Bool.false_eq_true, ↓reduceIte, joinP_off_right]; rw [zAt_wt]; omega
        · simp only [pauliComb, Bool.false_eq_true, ↓reduceIte, joinP_off_right]; rw [zAt_wt]; omega
        · simp only [pauliComb, ↓reduceIte, joinP_off_right]; rw [(zAt_pair a b ne).1]; omega

private theorem singles_basis {s : List Local} {l1 l2 l3 : Layer}
    (h2 : l2.valid) (h3 : l3.valid) :
    ∀ ws : List Wire, ws.Nodup → (∀ i ∈ ws, i ∉ ends l1.gates) →
      ∃ us : List Pa,
        us.length = ws.length ∧
        (∀ u ∈ us, PureZ u ∧ Inside (fun x => x ∈ ws) u ∧ wt (threeP s l1 l2 l3 u) ≤ 4) ∧
        PauliLinIndep us := by
  intro ws
  induction ws with
  | nil =>
    intro _ _
    refine ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
    intro cs hlen hne
    cases cs with
    | nil => obtain ⟨_, h, _⟩ := hne; simp at h
    | cons _ _ => simp at hlen
  | cons i ws ih =>
    intro hnd hidle
    rw [List.nodup_cons] at hnd
    obtain ⟨us, hlen, hspec, hind⟩ := ih hnd.2 (fun j hj => hidle j (List.mem_cons_of_mem _ hj))
    have hi_idle : i ∉ ends l1.gates := hidle i List.mem_cons_self
    have hw4 := single_factor_wt_le_4 (s := s) (l1 := l1) h2 h3 hi_idle
    have hdisj : ∀ x, x = i → ¬(x ∈ ws) := fun x hx hmem => hnd.1 (hx ▸ hmem)
    have hAu : ∀ u ∈ [zAt i], Inside (fun x => x = i) u := by
      intro u hu; simp only [List.mem_singleton] at hu; subst hu
      intro x hx; simp [zAt, hx, off]
    have hcomb_ind : PauliLinIndep ([zAt i] ++ us) :=
      inside_disjoint_linIndep hdisj hAu (fun u hu => (hspec u hu).2.1)
        (linIndep_singleton (by rw [zAt_wt]; omega)) hind
    refine ⟨[zAt i] ++ us, by simp [hlen], ?_, hcomb_ind⟩
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2m
    · simp only [List.mem_singleton] at h1; subst h1
      exact ⟨pureZ_zAt i, fun x hx => by
        have hne : x ≠ i := fun eq => hx (eq ▸ List.mem_cons_self)
        simp [zAt, hne, off], hw4⟩
    · obtain ⟨hpz, hin, hw⟩ := hspec u h2m
      exact ⟨hpz, fun x hx => hin x (fun hm => hx (List.mem_cons_of_mem _ hm)), hw⟩

private def idleCountInPair (l2 : Layer) (e : Pair) : Nat :=
  (if e.1 ∈ ends l2.gates then 0 else 1) + (if e.2 ∈ ends l2.gates then 0 else 1)

private theorem closedOn_pair_of_mem {g : List Pair} (hg : Good g) {e : Pair} (he : e ∈ g) :
    e.1 ≠ e.2 ∧ ClosedOn g (fun x => x = e.1 ∨ x = e.2) := by
  induction g with
  | nil => simp at he
  | cons f g ih =>
    obtain ⟨a, b⟩ := f
    obtain ⟨ne, ha, hb, gg⟩ := good_cons hg
    rcases List.mem_cons.mp he with rfl | he'
    · refine ⟨ne, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · simp
      · obtain ⟨h1, h2⟩ := mem_ends hu'
        exact iff_of_false
          (by rintro (rfl | rfl); exact ha h1; exact hb h1)
          (by rintro (rfl | rfl); exact ha h2; exact hb h2)
    · obtain ⟨ne', hcl⟩ := ih gg he'
      obtain ⟨he1, he2⟩ := mem_ends he'
      refine ⟨ne', ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact iff_of_false
          (by rintro (rfl | rfl); exact ha he1; exact ha he2)
          (by rintro (rfl | rfl); exact hb he1; exact hb he2)
      · exact hcl u hu'

private theorem pairs_wt6_basis {s : List Local} {l1 l2 l3 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) :
    ∀ g : List Pair, Good g → (∀ e ∈ g, e ∈ l1.gates) →
      ∃ us : List Pa,
        us.length = g.length ∧
        (∀ u ∈ us, PureZ u ∧ Inside (fun x => x ∈ ends g) u ∧ wt (threeP s l1 l2 l3 u) ≤ 6) ∧
        PauliLinIndep us := by
  intro g
  induction g with
  | nil =>
    intro _ _
    refine ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
    intro cs hlen hne
    cases cs with
    | nil => obtain ⟨_, h, _⟩ := hne; simp at h
    | cons _ _ => simp at hlen
  | cons e g ih =>
    intro hg hsub
    obtain ⟨a, b⟩ := e
    obtain ⟨ne, ha, hb, gg⟩ := good_cons hg
    obtain ⟨us, hlen, hspec, hind⟩ := ih gg (fun f hf => hsub f (List.mem_cons_of_mem _ hf))
    have hcl1 := (closedOn_pair_of_mem h1 (hsub (a, b) List.mem_cons_self)).2
    obtain ⟨u0, hpz0, hin0, hpos0, hw6⟩ := bell_factor_has_wt_le_6 (s := s) h2 h3 ne hcl1
    have hdisj : ∀ x, (x = a ∨ x = b) → ¬(x ∈ ends g) := by
      rintro x (rfl | rfl) hm
      · exact ha hm
      · exact hb hm
    have hcomb_ind : PauliLinIndep ([u0] ++ us) :=
      inside_disjoint_linIndep hdisj
        (fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact hin0)
        (fun u hu => (hspec u hu).2.1)
        (linIndep_singleton hpos0) hind
    refine ⟨[u0] ++ us, by simp [hlen], ?_, hcomb_ind⟩
    intro u hu
    rcases List.mem_append.mp hu with h1m | h2m
    · simp only [List.mem_singleton] at h1m; subst h1m
      refine ⟨hpz0, fun x hx => hin0 x (fun h => hx ?_), hw6⟩
      change x ∈ a :: b :: ends g
      rcases h with rfl | rfl <;> simp
    · obtain ⟨hpz, hin, hw⟩ := hspec u h2m
      refine ⟨hpz, fun x hx => hin x (fun h => hx ?_), hw⟩
      change x ∈ a :: b :: ends g
      simp [h]

private theorem pairs_wt4_basis {s : List Local} {l1 l2 l3 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) :
    ∀ g : List Pair, Good g → (∀ e ∈ g, e ∈ l1.gates) →
      ∃ us : List Pa,
        us.length = (g.map (idleCountInPair l2)).sum ∧
        (∀ u ∈ us, PureZ u ∧ Inside (fun x => x ∈ ends g) u ∧ wt (threeP s l1 l2 l3 u) ≤ 4) ∧
        PauliLinIndep us := by
  intro g
  induction g with
  | nil =>
    intro _ _
    refine ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
    intro cs hlen hne
    cases cs with
    | nil => obtain ⟨_, h, _⟩ := hne; simp at h
    | cons _ _ => simp at hlen
  | cons e g ih =>
    intro hg hsub
    obtain ⟨a, b⟩ := e
    obtain ⟨ne, ha, hb, gg⟩ := good_cons hg
    obtain ⟨us, hlen, hspec, hind⟩ := ih gg (fun f hf => hsub f (List.mem_cons_of_mem _ hf))
    have hcl1 := (closedOn_pair_of_mem h1 (hsub (a, b) List.mem_cons_self)).2
    have hdisj : ∀ x, (x = a ∨ x = b) → ¬(x ∈ ends g) := by
      rintro x (rfl | rfl) hm
      · exact ha hm
      · exact hb hm
    have hblock : ∃ vs : List Pa,
        vs.length = idleCountInPair l2 (a, b) ∧
        (∀ v ∈ vs, PureZ v ∧ Inside (fun x => x = a ∨ x = b) v ∧ wt (threeP s l1 l2 l3 v) ≤ 4) ∧
        PauliLinIndep vs := by
      by_cases ha2 : a ∈ ends l2.gates <;> by_cases hb2 : b ∈ ends l2.gates
      · refine ⟨[], by simp [idleCountInPair, ha2, hb2], fun _ h => False.elim (List.not_mem_nil h), ?_⟩
        intro cs hlen hne
        cases cs with
        | nil => obtain ⟨_, h, _⟩ := hne; simp at h
        | cons _ _ => simp at hlen
      · obtain ⟨u0, hpz0, hin0, hpos0, hw4⟩ :=
          bell_factor_one_idle_has_wt_le_4 (s := s) h2 h3 ne hcl1 (.inr hb2)
        refine ⟨[u0], by simp [idleCountInPair, ha2, hb2], ?_, linIndep_singleton hpos0⟩
        intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ⟨hpz0, hin0, hw4⟩
      · obtain ⟨u0, hpz0, hin0, hpos0, hw4⟩ :=
          bell_factor_one_idle_has_wt_le_4 (s := s) h2 h3 ne hcl1 (.inl ha2)
        refine ⟨[u0], by simp [idleCountInPair, ha2, hb2], ?_, linIndep_singleton hpos0⟩
        intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ⟨hpz0, hin0, hw4⟩
      · obtain ⟨hwa, hwb⟩ := bell_factor_both_idle_wt_le_4 (s := s) h3 ne hcl1 ha2 hb2
        refine ⟨[zAt a, zAt b], by simp [idleCountInPair, ha2, hb2], ?_, linIndep_pair_zAt ne⟩
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨pureZ_zAt a, fun x hx => by have : x ≠ a := fun eq => hx (.inl eq); simp [zAt, this, off], hwa⟩
        · exact ⟨pureZ_zAt b, fun x hx => by have : x ≠ b := fun eq => hx (.inr eq); simp [zAt, this, off], hwb⟩
    obtain ⟨vs, hvlen, hvspec, hvind⟩ := hblock
    have hcomb_ind : PauliLinIndep (vs ++ us) :=
      inside_disjoint_linIndep hdisj
        (fun v hv => (hvspec v hv).2.1)
        (fun u hu => (hspec u hu).2.1)
        hvind hind
    refine ⟨vs ++ us, by simp [hvlen, hlen], ?_, hcomb_ind⟩
    intro u hu
    rcases List.mem_append.mp hu with h1m | h2m
    · obtain ⟨hpz, hin, hw⟩ := hvspec u h1m
      refine ⟨hpz, fun x hx => hin x (fun h => hx ?_), hw⟩
      change x ∈ a :: b :: ends g
      rcases h with rfl | rfl <;> simp
    · obtain ⟨hpz, hin, hw⟩ := hspec u h2m
      refine ⟨hpz, fun x hx => hin x (fun h => hx ?_), hw⟩
      change x ∈ a :: b :: ends g
      simp [h]

/-! ### Exact Counting Identities on `Fin 23` -/

private theorem ends_len (g : List Pair) : (ends g).length = 2 * g.length := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    change (e.1 :: e.2 :: ends g).length = 2 * (g.length + 1)
    rw [List.length_cons, List.length_cons, ih]; omega

private theorem filter_compl_len (p : Wire → Bool) :
    ∀ l : List Wire, (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := filter_compl_len p l
    rw [List.filter_cons, List.filter_cons]
    cases p a <;> simp [List.length_cons] <;> omega

private theorem active_filter_len {l : Layer} (hl : l.valid) :
    (wires.filter (fun i => decide (i ∈ ends l.gates))).length = 2 * l.gates.length := by
  have hsub1 : wires.filter (fun i => decide (i ∈ ends l.gates)) ⊆ ends l.gates :=
    fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hsub2 : ends l.gates ⊆ wires.filter (fun i => decide (i ∈ ends l.gates)) :=
    fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
  have hnd1 : (wires.filter (fun i => decide (i ∈ ends l.gates))).Nodup :=
    (List.nodup_finRange 23).filter _
  have ha := hnd1.length_le_of_subset hsub1
  have hb := (show (ends l.gates).Nodup from hl).length_le_of_subset hsub2
  have hlen := ends_len l.gates
  omega

private theorem idle_filter_len {l : Layer} (hl : l.valid) :
    (wires.filter (fun i => decide (i ∉ ends l.gates))).length = 23 - 2 * l.gates.length := by
  have h1 := active_filter_len hl
  have h2 := filter_compl_len (fun i => decide (i ∈ ends l.gates)) wires
  have hneg : wires.filter (fun x => !decide (x ∈ ends l.gates)) =
      wires.filter (fun x => decide (x ∉ ends l.gates)) := rfl
  rw [hneg] at h2
  have h23 : wires.length = 23 := List.length_finRange
  omega

private theorem idle_in_ends_sum (l2 : Layer) :
    ∀ g : List Pair,
      (g.map (idleCountInPair l2)).sum =
        ((ends g).filter (fun i => decide (i ∉ ends l2.gates))).length
  | [] => rfl
  | (a, b) :: g => by
    have ih := idle_in_ends_sum l2 g
    change idleCountInPair l2 (a, b) + (g.map (idleCountInPair l2)).sum =
      ((a :: b :: ends g).filter (fun i => decide (i ∉ ends l2.gates))).length
    rw [ih, List.filter_cons, List.filter_cons]
    unfold idleCountInPair
    by_cases ha : a ∈ ends l2.gates <;> by_cases hb : b ∈ ends l2.gates <;>
      (simp [ha, hb, List.length_cons]; try omega)

private theorem idle_l2_partition {l1 l2 : Layer} (_h1 : l1.valid) (h2 : l2.valid) :
    23 - 2 * l2.gates.length ≤
      (wires.filter (fun i => decide (i ∉ ends l1.gates))).length +
      (l1.gates.map (idleCountInPair l2)).sum := by
  rw [idle_in_ends_sum l2 l1.gates]
  let I2 := wires.filter (fun i => decide (i ∉ ends l2.gates))
  let I1 := wires.filter (fun i => decide (i ∉ ends l1.gates))
  let E1I2 := (ends l1.gates).filter (fun i => decide (i ∉ ends l2.gates))
  have hsub : I2 ⊆ I1 ++ E1I2 := by
    intro x hx
    have hx2 : x ∉ ends l2.gates := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [List.mem_append]
    by_cases hx1 : x ∈ ends l1.gates
    · exact .inr (List.mem_filter.mpr ⟨hx1, decide_eq_true hx2⟩)
    · exact .inl (List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx1⟩)
  have hndI2 : I2.Nodup := (List.nodup_finRange 23).filter _
  have hle := hndI2.length_le_of_subset hsub
  rw [List.length_append] at hle
  have hI2len : I2.length = 23 - 2 * l2.gates.length := idle_filter_len h2
  dsimp only [I1, E1I2] at hle
  omega

/-! ### Main Exported Theorems (EXP-029) -/

/-- Theorem 1 (`EXP-029`, `r4` Lower Bound):
    For ANY valid 3-layer Clifford prefix `(s, l1, l2, l3)`, there exists an F_2-linearly
    independent list `B4` of stabilizers of the 3-layer state, every element having Pauli
    weight `≤ 4`, with:
    `B4.length ≥ 23 - 2 * w1` AND `B4.length ≥ 23 - 2 * w2` (hence `B4.length ≥ 1`). -/
theorem prefix3_r4_lower_bound (s : List Local) (l1 l2 l3 : Layer)
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) :
    ∃ B4 : List Pa,
      (∀ p ∈ B4, InPrefixStab s l1 l2 l3 p ∧ wt p ≤ 4) ∧
      PauliLinIndep B4 ∧
      23 - 2 * l1.gates.length ≤ B4.length ∧
      23 - 2 * l2.gates.length ≤ B4.length ∧
      1 ≤ B4.length := by
  let I1 := wires.filter (fun i => decide (i ∉ ends l1.gates))
  have hndI1 : I1.Nodup := (List.nodup_finRange 23).filter _
  have hidleI1 : ∀ i ∈ I1, i ∉ ends l1.gates :=
    fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
  obtain ⟨us1, hlen1, hspec1, hind1⟩ := singles_basis (s := s) (l1 := l1) h2 h3 I1 hndI1 hidleI1
  obtain ⟨us2, hlen2, hspec2, hind2⟩ :=
    pairs_wt4_basis (s := s) h1 h2 h3 l1.gates h1 (fun _ he => he)
  have hdisj : ∀ x, x ∈ I1 → ¬(x ∈ ends l1.gates) := hidleI1
  have hind_u : PauliLinIndep (us1 ++ us2) :=
    inside_disjoint_linIndep hdisj
      (fun u hu => (hspec1 u hu).2.1)
      (fun u hu => (hspec2 u hu).2.1)
      hind1 hind2
  let B4 := (us1 ++ us2).map (threeP s l1 l2 l3)
  have hI1len : I1.length = 23 - 2 * l1.gates.length := idle_filter_len h1
  have hpart := idle_l2_partition h1 h2
  have hw1_le : 2 * l1.gates.length ≤ 22 := by
    have hact := active_filter_len h1
    have hle : (wires.filter (fun i => decide (i ∈ ends l1.gates))).length ≤ wires.length :=
      List.length_filter_le _ _
    have h23 : wires.length = 23 := List.length_finRange
    omega
  refine ⟨B4, ?_, linIndep_map_threeP h1 h2 h3 hind_u, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp hu with h1m | h2m
    · exact ⟨⟨u, (hspec1 u h1m).1, rfl⟩, (hspec1 u h1m).2.2⟩
    · exact ⟨⟨u, (hspec2 u h2m).1, rfl⟩, (hspec2 u h2m).2.2⟩
  · simp only [B4, List.length_map, List.length_append, hlen1, hlen2, hI1len]; omega
  · simp only [B4, List.length_map, List.length_append, hlen1, hlen2]; exact hpart
  · simp only [B4, List.length_map, List.length_append, hlen1, hlen2, hI1len]; omega

/-- Theorem 2 (`EXP-029`, `r6` Lower Bound):
    For ANY valid 3-layer Clifford prefix `(s, l1, l2, l3)`, there exists an F_2-linearly
    independent list `B6` of stabilizers of the 3-layer state, every element having Pauli
    weight `≤ 6`, with `B6.length = 23 - w1` (hence `B6.length ≥ 12`). -/
theorem prefix3_r6_lower_bound (s : List Local) (l1 l2 l3 : Layer)
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) :
    ∃ B6 : List Pa,
      (∀ p ∈ B6, InPrefixStab s l1 l2 l3 p ∧ wt p ≤ 6) ∧
      PauliLinIndep B6 ∧
      B6.length = 23 - l1.gates.length ∧
      12 ≤ B6.length := by
  let I1 := wires.filter (fun i => decide (i ∉ ends l1.gates))
  have hndI1 : I1.Nodup := (List.nodup_finRange 23).filter _
  have hidleI1 : ∀ i ∈ I1, i ∉ ends l1.gates :=
    fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
  obtain ⟨us1, hlen1, hspec1, hind1⟩ := singles_basis (s := s) (l1 := l1) h2 h3 I1 hndI1 hidleI1
  obtain ⟨us2, hlen2, hspec2, hind2⟩ :=
    pairs_wt6_basis (s := s) h1 h2 h3 l1.gates h1 (fun _ he => he)
  have hdisj : ∀ x, x ∈ I1 → ¬(x ∈ ends l1.gates) := hidleI1
  have hind_u : PauliLinIndep (us1 ++ us2) :=
    inside_disjoint_linIndep hdisj
      (fun u hu => (hspec1 u hu).2.1)
      (fun u hu => (hspec2 u hu).2.1)
      hind1 hind2
  let B6 := (us1 ++ us2).map (threeP s l1 l2 l3)
  have hI1len : I1.length = 23 - 2 * l1.gates.length := idle_filter_len h1
  have hw1_le : 2 * l1.gates.length ≤ 22 := by
    have hact := active_filter_len h1
    have hle : (wires.filter (fun i => decide (i ∈ ends l1.gates))).length ≤ wires.length :=
      List.length_filter_le _ _
    have h23 : wires.length = 23 := List.length_finRange
    omega
  refine ⟨B6, ?_, linIndep_map_threeP h1 h2 h3 hind_u, ?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp hu with h1m | h2m
    · have hw4 := (hspec1 u h1m).2.2
      exact ⟨⟨u, (hspec1 u h1m).1, rfl⟩, by omega⟩
    · exact ⟨⟨u, (hspec2 u h2m).1, rfl⟩, (hspec2 u h2m).2.2⟩
  · simp only [B6, List.length_map, List.length_append, hlen1, hlen2, hI1len]; omega
  · simp only [B6, List.length_map, List.length_append, hlen1, hlen2, hI1len]; omega

/-- Theorem 3 (`EXP-029`, Master Necessary R3 Rank & Width Coupling Theorem):
    Combines `r4` and `r6` lower bounds into the exact width-bounding form used in `EXP-030`:
    If `r4` upper-bounds the size of every linearly independent set of weight-`≤ 4` stabilizers
    of the 3-layer state, and `r6` upper-bounds the size of every linearly independent set of
    weight-`≤ 6` stabilizers, then:
    - `1 ≤ r4`, `12 ≤ r6`,
    - `(23 - r4 + 1) / 2 ≤ w1`, `23 - r6 ≤ w1`,
    - `(23 - r4 + 1) / 2 ≤ w2`. -/
theorem prefix3_width_bounds_from_ranks (s : List Local) (l1 l2 l3 : Layer)
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid)
    (r4 r6 : Nat)
    (hr4 : ∀ B : List Pa, (∀ p ∈ B, InPrefixStab s l1 l2 l3 p ∧ wt p ≤ 4) →
      PauliLinIndep B → B.length ≤ r4)
    (hr6 : ∀ B : List Pa, (∀ p ∈ B, InPrefixStab s l1 l2 l3 p ∧ wt p ≤ 6) →
      PauliLinIndep B → B.length ≤ r6) :
    1 ≤ r4 ∧ 12 ≤ r6 ∧
    (23 - r4 + 1) / 2 ≤ l1.gates.length ∧
    23 - r6 ≤ l1.gates.length ∧
    (23 - r4 + 1) / 2 ≤ l2.gates.length := by
  obtain ⟨B4, hB4s, hB4i, hB4w1, hB4w2, hB4pos⟩ := prefix3_r4_lower_bound s l1 l2 l3 h1 h2 h3
  obtain ⟨B6, hB6s, hB6i, hB6w1, hB6ge12⟩ := prefix3_r6_lower_bound s l1 l2 l3 h1 h2 h3
  have h4le := hr4 B4 hB4s hB4i
  have h6le := hr6 B6 hB6s hB6i
  omega

end Golay
