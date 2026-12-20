import Proof.GolayDepth5Bounds

/-!
# EXP-027: Stronger Full-Clifford Analytical Lower Bounds for Golay |0_L>

Extends `Proof.GolayDepth5Bounds` (EXP-023) and Anson Ye's canonical A50 model (`Proof.Core`,
`Proof.Lemmas.Lower`) under the FULL ancilla-free Clifford model (arbitrary `H`, `S` anywhere;
NO CSS restriction) with machine-checked theorems targeting connectivity, late layers (`L3, L4, L5`),
and near-optimal depth-5 profiles:

1. `golay_triple_weight_ge_22`:
     Every 2D non-identity Golay stabilizer subgroup `{I, p, q, pq}` satisfies
     `22 ≤ wt p + wt q + wt (joinP p q) = 2 * mass p q + clash p q` (sharpening `21`).
2. `roundP_linear_flow_caps`:
     For every valid Clifford layer `l` of width `w = l.gates.length` and every `p, q : Pa`:
     - `wt (roundP p l) ≤ wt p + w`
     - `mass (roundP p l) (roundP q l) ≤ mass p q + w`
     - `mass' + clash' ≤ mass + clash + 2 * w`
     - `2 * mass' + clash' ≤ 2 * mass + clash + 2 * w`
3. `no_closed_proper_subset`:
     No valid Clifford circuit (of ANY depth) preparing `Golay.exactRay` can leave a non-empty
     proper subset `A ⊂ Fin 23` closed under all CNOT gates (finest tensor factorization `r = 1`).
4. `golay_connectivity_lower_bound`:
     Every valid Clifford circuit `c` (of ANY depth) preparing `Golay.exactRay` has total
     CNOT count `22 ≤ totalCNOTs c` (exact `G ≥ n - r` connectivity bound for `n = 23, r = 1`).
5. `no_l1_pair_idle_l2_and_l3` & `no_l2_idle_triple_untouched_by_l3`:
     In any valid depth-5 full-Clifford circuit preparing `Golay.exactRay`, if wire `i` is idle
     in `L2` and paired with `j` in `L1`, its post-`L2` support `T(i)` cannot be completely
     idle in `L3`.
6. `depth5_w2_add_2w3_ge_12`:
     Every valid depth-5 full-Clifford circuit preparing `Golay.exactRay` satisfies
     `12 ≤ w2 + 2 * w3` (eliminating additional sum-42 and sum-43 profiles beyond EXP-023).
7. `depth5_extended_bounds`:
     Master conjunction combining `22 ≤ w1 + w2 + w3 + w4 + w5`, `12 ≤ w2 + 2 * w3`,
     `6 ≤ w3 + w4 + w5`, and `(w1 + w2 ≤ 11 → 3 ≤ w5 ∧ 5 ≤ w4 + w5)`.
-/

namespace Golay

private theorem pos_round_loc {l : Layer} (hl : l.valid) {p : Pa} (hp : 0 < wt p) :
    0 < wt (roundP p l) := by
  have h := (step_wt l hl p).2
  omega

private theorem ends_len_loc (g : List Pair) : (ends g).length = 2 * g.length := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    change (e.1 :: e.2 :: ends g).length = 2 * (g.length + 1)
    rw [List.length_cons, List.length_cons, ih]
    omega

/-! ### Part 1: Golay 2-Generator Triple-Weight Invariant (`22 ≤ 2*mass + clash`) -/

private theorem z_join_even (p q : Pa) (hp : Xs p = emptyW) (hq : Xs q = emptyW) :
    (wt p + wt q + wt (joinP p q)) % 2 = 0 := by
  have eq_wt (r : Pa) (hr : Xs r = emptyW) : wt r = bw (Zs r) := by
    unfold wt bw
    apply total_eq
    intro i
    have hx : (r i).1 = false := congrFun hr i
    cases h : r i with
    | mk a b =>
      rw [h] at hx
      dsimp at hx
      subst hx
      unfold Zs
      rw [h]
      cases b <;> rfl
  have hr : Xs (joinP p q) = emptyW := by
    funext i
    change ((Xs p i) ^^ (Xs q i)) = false
    rw [hp, hq]; rfl
  rw [eq_wt p hp, eq_wt q hq, eq_wt (joinP p q) hr]
  have aux : ∀ l : List Wire,
      (over l (fun i => (Zs p i).toNat) + over l (fun i => (Zs q i).toNat) +
       over l (fun i => (Zs (joinP p q) i).toNat)) % 2 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [over_cons]
      have loc : ((Zs p a).toNat + (Zs q a).toNat + ((Zs p a) ^^ (Zs q a)).toNat) % 2 = 0 := by
        cases Zs p a <;> cases Zs q a <;> decide
      change ((Zs p a).toNat + over l (fun i => (Zs p i).toNat) +
              ((Zs q a).toNat + over l (fun i => (Zs q i).toNat)) +
              (((Zs p a) ^^ (Zs q a)).toNat + over l (fun i => (Zs (joinP p q) i).toNat))) % 2 = 0
      omega
  exact aux wires

theorem golay_triple_weight_ge_22 (p q : Pa)
    (tp : TargetPa p) (tq : TargetPa q) (tr : TargetPa (joinP p q))
    (wp : 0 < wt p) (wq : 0 < wt q) (wr : 0 < wt (joinP p q)) :
    22 ≤ 2 * mass p q + clash p q := by
  have d1 := target_distance p tp wp
  have d2 := target_distance q tq wq
  have d3 := target_distance (joinP p q) tr wr
  have trip := weight_triple p q
  by_cases h7 : wt p = 7 ∧ wt q = 7 ∧ wt (joinP p q) = 7
  · obtain ⟨h1, h2, h3⟩ := h7
    have xp : Xs p = emptyW := by
      rcases minimal_zero _ tp.1 with h | h
      · exact h
      · have := X_le p; omega
    have xq : Xs q = emptyW := by
      rcases minimal_zero _ tq.1 with h | h
      · exact h
      · have := X_le q; omega
    have hev := z_join_even p q xp xq
    omega
  · omega

/-! ### Part 2: Exact Per-Gate Linear Flow Caps for Arbitrary Clifford Layers -/

def LinCap (u m d v n e k : Nat) : Prop :=
  v ≤ u + k ∧ n ≤ m + k ∧ n + e ≤ m + d + 2 * k ∧ 2 * n + e ≤ 2 * m + d + 2 * k

instance linCapDec (u m d v n e k : Nat) : Decidable (LinCap u m d v n e k) := by
  unfold LinCap; infer_instance

private theorem linCap_add {u m d v n e k a b c x y z j : Nat}
    (h1 : LinCap u m d v n e k) (h2 : LinCap a b c x y z j) :
    LinCap (u + a) (m + b) (d + c) (v + x) (n + y) (e + z) (k + j) := by
  unfold LinCap at *; omega

private theorem linCap_stay (u m d : Nat) : LinCap u m d u m d 0 := by
  unfold LinCap; omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem linCap_gate : ∀ a b c d : Axis,
    LinCap (active a + active b) (occupied a c + occupied b d) (cross a c + cross b d)
      (active (ctrl a b) + active (targ a b))
      (occupied (ctrl a b) (ctrl c d) + occupied (targ a b) (targ c d))
      (cross (ctrl a b) (ctrl c d) + cross (targ a b) (targ c d)) 1 := by decide

private def LinCapOn (l : List Wire) (p q r s : Pa) (k : Nat) : Prop :=
  LinCap (over l (fun i => active (p i))) (over l (fun i => occupied (p i) (q i)))
    (over l (fun i => cross (p i) (q i))) (over l (fun i => active (r i)))
    (over l (fun i => occupied (r i) (s i))) (over l (fun i => cross (r i) (s i))) k

private theorem linCap_perm {l k : List Wire} {p q r s : Pa} {c : Nat}
    (e : l.Perm k) (h : LinCapOn k p q r s c) : LinCapOn l p q r s c := by
  unfold LinCapOn at *; simp only [over_perm e]; exact h

private theorem linCap_change {l : List Wire} {p q r s x y : Pa} {c : Nat}
    (a : ∀ i ∈ l, p i = x i) (b : ∀ i ∈ l, q i = y i)
    (h : LinCapOn l x y r s c) : LinCapOn l p q r s c := by
  unfold LinCapOn
  rw [over_congr (f := fun i => active (p i)) (g := fun i => active (x i))
        (fun i hi => by rw [a i hi]),
      over_congr (f := fun i => occupied (p i) (q i)) (g := fun i => occupied (x i) (y i))
        (fun i hi => by rw [a i hi, b i hi]),
      over_congr (f := fun i => cross (p i) (q i)) (g := fun i => cross (x i) (y i))
        (fun i hi => by rw [a i hi, b i hi])]
  exact h

private theorem gates_linCap (g : List Pair) (hg : Good g) (l : List Wire) (nl : l.Nodup)
    (sub : ends g ⊆ l) (p q : Pa) : LinCapOn l p q (gatesP p g) (gatesP q g) g.length := by
  induction g generalizing l p q with
  | nil => exact linCap_stay _ _ _
  | cons e g ih =>
    obtain ⟨a, b⟩ := e
    obtain ⟨ne, na, nb, gg⟩ := good_cons hg
    have al : a ∈ l := sub (by simp [ends])
    have bl : b ∈ l.erase a := (List.mem_erase_of_ne ne.symm).mpr (sub (by simp [ends]))
    let k := (l.erase a).erase b
    have sk : ends g ⊆ k := by
      intro i hi
      have ia : i ≠ a := by intro eq; subst i; contradiction
      have ib : i ≠ b := by intro eq; subst i; contradiction
      exact (List.mem_erase_of_ne ib).mpr ((List.mem_erase_of_ne ia).mpr
        (sub (by change i ∈ a :: b :: ends g; simp [hi])))
    have pk : l.Perm (a :: b :: k) := (List.perm_cons_erase al).trans (.cons _ (List.perm_cons_erase bl))
    have same (z : Pa) : ∀ i ∈ k, z i = cxP z (a, b) i := by
      intro i hi
      have ia : i ≠ a := by
        intro eq; subst i
        exact nl.not_mem_erase (List.mem_of_mem_erase hi : a ∈ l.erase a)
      have ib : i ≠ b := by
        intro eq; subst i
        exact (nl.erase a).not_mem_erase hi
      simp [cxP, ia, ib]
    apply linCap_perm pk
    have rest := ih gg k ((nl.erase a).erase b) sk (cxP p (a, b)) (cxP q (a, b))
    have rest' := linCap_change (same p) (same q) rest
    have hr : gatesP p ((a, b) :: g) a = ctrl (p a) (p b) := by
      change gatesP (cxP p (a, b)) g a = ctrl (p a) (p b)
      rw [gatesP_out _ _ _ na]; simp [cxP]
    have hs : gatesP q ((a, b) :: g) a = ctrl (q a) (q b) := by
      change gatesP (cxP q (a, b)) g a = ctrl (q a) (q b)
      rw [gatesP_out _ _ _ na]; simp [cxP]
    have ht : gatesP p ((a, b) :: g) b = targ (p a) (p b) := by
      change gatesP (cxP p (a, b)) g b = targ (p a) (p b)
      rw [gatesP_out _ _ _ nb]; simp [cxP, Ne.symm ne]
    have hu : gatesP q ((a, b) :: g) b = targ (q a) (q b) := by
      change gatesP (cxP q (a, b)) g b = targ (q a) (q b)
      rw [gatesP_out _ _ _ nb]; simp [cxP, Ne.symm ne]
    unfold LinCapOn at rest' ⊢
    change LinCap _ _ _ _ _ _ (g.length + 1)
    rw [Nat.add_comm g.length 1]
    simp only [over_cons, hr, hs, ht, hu, ← Nat.add_assoc]
    exact linCap_add (linCap_gate (p a) (p b) (q a) (q b)) rest'

theorem roundP_linear_flow_caps (l : Layer) (hl : l.valid) (p q : Pa) :
    wt (roundP p l) ≤ wt p + l.gates.length ∧
    mass (roundP p l) (roundP q l) ≤ mass p q + l.gates.length ∧
    mass (roundP p l) (roundP q l) + clash (roundP p l) (roundP q l)
      ≤ mass p q + clash p q + 2 * l.gates.length ∧
    2 * mass (roundP p l) (roundP q l) + clash (roundP p l) (roundP q l)
      ≤ 2 * mass p q + clash p q + 2 * l.gates.length := by
  have h := gates_linCap l.gates hl wires (List.nodup_finRange _) (fun {_} _ => List.mem_finRange _) p q
  unfold LinCapOn LinCap at h
  simp only [roundP, locals_wt, locals_mass, locals_clash]
  exact h

/-! ### Part 3: Arbitrary-Depth Connectivity & Tensor-Product Lower Bound (`G ≥ n - r = 22`) -/

def layersP (ls : List Layer) (p : Pa) : Pa :=
  ls.foldl roundP p

def circuitP (c : Circuit) (p : Pa) : Pa :=
  layersP c.layers (localsP p c.before)

def totalCNOTs (c : Circuit) : Nat :=
  (c.layers.map (fun l => l.gates.length)).sum

private theorem eigen_layers (ls : List Layer) (hls : ∀ l ∈ ls, l.valid)
    (ψ : Wave) (p : Pa) (h : Eigen ψ p) : Eigen (ls.foldl applyLayer ψ) (layersP ls p) := by
  induction ls generalizing ψ p with
  | nil => exact h
  | cons l ls ih =>
    exact ih (fun x hx => hls x (List.mem_cons_of_mem _ hx)) (applyLayer ψ l) (roundP p l)
      (eigen_round h (hls l List.mem_cons_self))

private theorem circuitP_target (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (p : Pa) (hp : ∀ i, (p i).1 = false) :
    TargetPa (circuitP c p) :=
  eigen_target (eigen_layers c.layers hc _ _ (eigen_locals (eigen_initial p hp) c.before)) v

private theorem layersP_join (ls : List Layer) (p q : Pa) :
    layersP ls (joinP p q) = joinP (layersP ls p) (layersP ls q) := by
  induction ls generalizing p q with
  | nil => rfl
  | cons l ls ih =>
    simp only [layersP, List.foldl_cons, roundP_join]
    exact ih _ _

private theorem circuitP_join (c : Circuit) (p q : Pa) :
    circuitP c (joinP p q) = joinP (circuitP c p) (circuitP c q) := by
  unfold circuitP
  rw [localsP_join, layersP_join]

private theorem layersP_pos (ls : List Layer) (hls : ∀ l ∈ ls, l.valid) (p : Pa) (hp : 0 < wt p) :
    0 < wt (layersP ls p) := by
  induction ls generalizing p with
  | nil => exact hp
  | cons l ls ih =>
    have hstep := (step_wt l (hls l List.mem_cons_self) p).2
    exact ih (fun x hx => hls x (List.mem_cons_of_mem _ hx)) (roundP p l) (by omega)

private theorem circuitP_pos (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid) (p : Pa) (hp : 0 < wt p) :
    0 < wt (circuitP c p) := by
  unfold circuitP
  apply layersP_pos c.layers hc
  rw [locals_wt]
  exact hp

private theorem layersP_in (ls : List Layer) {A : Wire → Prop}
    (hcl : ∀ l ∈ ls, ClosedOn l.gates A) {p : Pa} (hp : Inside A p) :
    Inside A (layersP ls p) := by
  induction ls generalizing p with
  | nil => exact hp
  | cons l ls ih =>
    exact ih (fun x hx => hcl x (List.mem_cons_of_mem _ hx))
      (locals_in (gates_in hp (hcl l List.mem_cons_self)) _)

private theorem circuitP_in (c : Circuit) {A : Wire → Prop}
    (hcl : ∀ l ∈ c.layers, ClosedOn l.gates A) {p : Pa} (hp : Inside A p) :
    Inside A (circuitP c p) :=
  layersP_in c.layers hcl (locals_in hp c.before)

private theorem wt_le_filter_inside (A : Wire → Bool) {p : Pa}
    (hp : Inside (fun x => A x = true) p) :
    wt p ≤ (wires.filter A).length := by
  have aux : ∀ l : List Wire, over l (fun i => active (p i)) ≤ (l.filter A).length := by
    intro l
    induction l with
    | nil => simp [over]
    | cons a l ih =>
      simp only [over_cons]
      cases ha : A a with
      | true =>
        have hcap : ∀ x : Axis, active x ≤ 1 := by decide
        have := hcap (p a)
        simp [List.filter, ha]; omega
      | false =>
        have hz : p a = off := hp a (by simp [ha])
        simp [List.filter, ha, hz, active, off]; exact ih
  exact aux wires

/-- Binary Plotkin bound on `C^perp_A` (`min_wt = 8`): no two distinct nonzero words of `C^perp`
    can both be supported inside a subset `A` of size `≤ 11`. -/
private theorem cperp_dim_le_one (A : Wire → Bool) (hA : (wires.filter A).length ≤ 11)
    (u v : Bits) (hu : dual u) (hv : dual v)
    (hsu : ∀ x, A x = false → u x = false) (hsv : ∀ x, A x = false → v x = false)
    (hne0u : u ≠ emptyW) (hne0v : v ≠ emptyW) (huv : u ≠ v) : False := by
  have hdu : 8 ≤ bw u := by
    rcases minimal_zero u hu with h | h
    · exact False.elim (hne0u h)
    · exact h
  have hdv : 8 ≤ bw v := by
    rcases minimal_zero v hv with h | h
    · exact False.elim (hne0v h)
    · exact h
  have huv_dual : dual (bx u v) := fun j => by rw [parity_add, hu j, hv j]; rfl
  have huv_ne0 : bx u v ≠ emptyW := by
    intro h
    apply huv
    funext i
    have hi := congrFun h i
    change (u i ^^ v i) = false at hi
    cases hu_i : u i <;> cases hv_i : v i <;> simp [hu_i, hv_i] at hi ⊢
  have hduv : 8 ≤ bw (bx u v) := by
    rcases minimal_zero (bx u v) huv_dual with h | h
    · exact False.elim (huv_ne0 h)
    · exact h
  have hsum : bw u + bw v + bw (bx u v) ≤ 2 * (wires.filter A).length := by
    have aux : ∀ l : List Wire,
        over l (fun i => (u i).toNat) + over l (fun i => (v i).toNat) +
        over l (fun i => (bx u v i).toNat) ≤ 2 * (l.filter A).length := by
      intro l
      induction l with
      | nil => simp [over]
      | cons a l ih =>
        simp only [over_cons]
        have hbx : bx u v a = (u a ^^ v a) := rfl
        rw [hbx]
        cases ha : A a with
        | true =>
          have loc : (u a).toNat + (v a).toNat + (u a ^^ v a).toNat ≤ 2 := by
            cases u a <;> cases v a <;> decide
          simp only [List.filter, ha, List.length_cons]
          omega
        | false =>
          have h1 := hsu a ha
          have h2 := hsv a ha
          simp only [List.filter, ha, h1, h2, Bool.false_xor, Bool.toNat_false]
          omega
    exact aux wires
  omega

/-- Binary Plotkin bound on `C_A` (`min_wt = 7`): no three linearly independent codewords of `C`
    (yielding 7 nonzero words) can all be supported inside a subset `A` of size `≤ 11`. -/
private theorem c_dim_le_two (A : Wire → Bool) (hA : (wires.filter A).length ≤ 11)
    (u v w : Bits)
    (hu : Orth u) (hv : Orth v) (hw : Orth w)
    (hsu : ∀ x, A x = false → u x = false)
    (hsv : ∀ x, A x = false → v x = false)
    (hsw : ∀ x, A x = false → w x = false)
    (h1 : u ≠ emptyW) (h2 : v ≠ emptyW) (h3 : w ≠ emptyW)
    (h4 : bx u v ≠ emptyW) (h5 : bx u w ≠ emptyW) (h6 : bx v w ≠ emptyW)
    (h7 : bx (bx u v) w ≠ emptyW) : False := by
  have orth_bx {x y : Bits} (hx : Orth x) (hy : Orth y) : Orth (bx x y) :=
    fun z hz => by rw [dot_comm (bx x y), dot_second, dot_comm z x, dot_comm z y, hx z hz, hy z hz]; rfl
  have ge7 {x : Bits} (hx : Orth x) (hne : x ≠ emptyW) : 7 ≤ bw x := by
    rcases minimal_word x (parity x 0) (orth_constant hx) with h | h
    · exact False.elim (hne h)
    · exact h
  have d1 := ge7 hu h1
  have d2 := ge7 hv h2
  have d3 := ge7 hw h3
  have d4 := ge7 (orth_bx hu hv) h4
  have d5 := ge7 (orth_bx hu hw) h5
  have d6 := ge7 (orth_bx hv hw) h6
  have d7 := ge7 (orth_bx (orth_bx hu hv) hw) h7
  have hsum :
      bw u + bw v + bw w + bw (bx u v) + bw (bx u w) + bw (bx v w) + bw (bx (bx u v) w)
        ≤ 4 * (wires.filter A).length := by
    have aux : ∀ l : List Wire,
        over l (fun i => (u i).toNat) + over l (fun i => (v i).toNat) +
        over l (fun i => (w i).toNat) + over l (fun i => (bx u v i).toNat) +
        over l (fun i => (bx u w i).toNat) + over l (fun i => (bx v w i).toNat) +
        over l (fun i => (bx (bx u v) w i).toNat) ≤ 4 * (l.filter A).length := by
      intro l
      induction l with
      | nil => simp [over]
      | cons a l ih =>
        simp only [over_cons]
        have e1 : bx u v a = (u a ^^ v a) := rfl
        have e2 : bx u w a = (u a ^^ w a) := rfl
        have e3 : bx v w a = (v a ^^ w a) := rfl
        have e4 : bx (bx u v) w a = ((u a ^^ v a) ^^ w a) := rfl
        rw [e1, e2, e3, e4]
        cases ha : A a with
        | true =>
          have loc :
              (u a).toNat + (v a).toNat + (w a).toNat + (u a ^^ v a).toNat +
              (u a ^^ w a).toNat + (v a ^^ w a).toNat + ((u a ^^ v a) ^^ w a).toNat ≤ 4 := by
            cases u a <;> cases v a <;> cases w a <;> decide
          simp only [List.filter, ha, List.length_cons]
          omega
        | false =>
          have s1 := hsu a ha; have s2 := hsv a ha; have s3 := hsw a ha
          simp only [List.filter, ha, s1, s2, s3, Bool.false_xor, Bool.toNat_false]
          omega
    exact aux wires
  omega

/-- Extract 4 distinct wires from any nodup list of length ≥ 4. -/
private theorem take4_nodup {xs : List Wire} (hn : xs.Nodup) (hl : 4 ≤ xs.length) :
    ∃ a b c d : Wire, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  match xs with
  | a :: b :: c :: d :: _ =>
    rw [List.nodup_cons] at hn
    obtain ⟨ha, hn1⟩ := hn
    rw [List.nodup_cons] at hn1
    obtain ⟨hb, hn2⟩ := hn1
    rw [List.nodup_cons] at hn2
    obtain ⟨hc, _⟩ := hn2
    refine ⟨a, b, c, d, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro eq; subst eq; simp at ha hb hc
  | [] | [_] | [_, _] | [_, _, _] => simp at hl

/-- Helper: given 4 distinct wires in `A` (`|A| ≤ 11`), their `circuitP` images cannot all be
    supported in `A` when `c` prepares `Golay.exactRay`. -/
private theorem no_four_in_closed_small (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (A : Wire → Bool) (hA : (wires.filter A).length ≤ 11)
    (hcl : ∀ l ∈ c.layers, ClosedOn l.gates (fun x => A x = true))
    (a b d e : Wire) (ha : A a = true) (hb : A b = true) (hd : A d = true) (he : A e = true)
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e) :
    False := by
  have g_join : ∀ (p q : Pa), circuitP c (joinP p q) = joinP (circuitP c p) (circuitP c q) :=
    circuitP_join c
  let p0 := circuitP c (zAt a)
  let p1 := circuitP c (zAt b)
  let p2 := circuitP c (zAt d)
  let p3 := circuitP c (zAt e)
  have tp0 : TargetPa p0 := circuitP_target c hc v (zAt a) (fun _ => rfl)
  have tp1 : TargetPa p1 := circuitP_target c hc v (zAt b) (fun _ => rfl)
  have tp2 : TargetPa p2 := circuitP_target c hc v (zAt d) (fun _ => rfl)
  have tp3 : TargetPa p3 := circuitP_target c hc v (zAt e) (fun _ => rfl)
  have in_z (w : Wire) (hw : A w = true) : Inside (fun x => A x = true) (circuitP c (zAt w)) :=
    circuitP_in c hcl (fun z hz => by
      have ne : z ≠ w := by intro eq; subst z; exact hz hw
      simp [zAt, ne, off])
  have in0 := in_z a ha
  have in1 := in_z b hb
  have in2 := in_z d hd
  have in3 := in_z e he
  have xs_out {p : Pa} (hin : Inside (fun x => A x = true) p) : ∀ x, A x = false → Xs p x = false :=
    fun x hx => by change (p x).1 = false; rw [hin x (by simp [hx])]; rfl
  have zs_out {p : Pa} (hin : Inside (fun x => A x = true) p) : ∀ x, A x = false → Zs p x = false :=
    fun x hx => by change (p x).2 = false; rw [hin x (by simp [hx])]; rfl
  have one_x (p q : Pa) (tp : TargetPa p) (tq : TargetPa q)
      (hp : Inside (fun x => A x = true) p) (hq : Inside (fun x => A x = true) q) :
      Xs p = emptyW ∨ Xs q = emptyW ∨ Xs p = Xs q := by
    by_cases h1 : Xs p = emptyW
    · exact .inl h1
    by_cases h2 : Xs q = emptyW
    · exact .inr (.inl h2)
    by_cases h3 : Xs p = Xs q
    · exact .inr (.inr h3)
    exact False.elim (cperp_dim_le_one A hA (Xs p) (Xs q) tp.1 tq.1 (xs_out hp) (xs_out hq) h1 h2 h3)
  have kill3 (u1 u2 u3 : Pa)
      (tu1 : TargetPa u1) (tu2 : TargetPa u2) (tu3 : TargetPa u3)
      (iu1 : Inside (fun x => A x = true) u1)
      (iu2 : Inside (fun x => A x = true) u2)
      (iu3 : Inside (fun x => A x = true) u3)
      (xu1 : Xs u1 = emptyW) (xu2 : Xs u2 = emptyW) (xu3 : Xs u3 = emptyW)
      (w1 : 0 < wt u1) (w2 : 0 < wt u2) (w3 : 0 < wt u3)
      (w12 : 0 < wt (joinP u1 u2)) (w13 : 0 < wt (joinP u1 u3)) (w23 : 0 < wt (joinP u2 u3))
      (w123 : 0 < wt (joinP (joinP u1 u2) u3)) : False := by
    have z_ne {p : Pa} (hx : Xs p = emptyW) (hw : 0 < wt p) : Zs p ≠ emptyW := by
      intro hz
      have h0 : wt p = 0 := total_zero _ (fun i => by
        change ((Xs p i) || (Zs p i)).toNat = 0
        rw [hx, hz]; rfl)
      omega
    have x_join {p q : Pa} (hp : Xs p = emptyW) (hq : Xs q = emptyW) : Xs (joinP p q) = emptyW := by
      funext i; change (Xs p i ^^ Xs q i) = false; rw [hp, hq]; rfl
    exact c_dim_le_two A hA (Zs u1) (Zs u2) (Zs u3) tu1.2 tu2.2 tu3.2
      (zs_out iu1) (zs_out iu2) (zs_out iu3)
      (z_ne xu1 w1) (z_ne xu2 w2) (z_ne xu3 w3)
      (z_ne (x_join xu1 xu2) w12) (z_ne (x_join xu1 xu3) w13) (z_ne (x_join xu2 xu3) w23)
      (z_ne (x_join (x_join xu1 xu2) xu3) w123)
  let comb (s0 s1 s2 s3 : Bool) : Pa :=
    circuitP c (fun x =>
      if x = a then (if s0 then (false, true) else off)
      else if x = b then (if s1 then (false, true) else off)
      else if x = d then (if s2 then (false, true) else off)
      else if x = e then (if s3 then (false, true) else off)
      else off)
  have combo_pos (s0 s1 s2 s3 : Bool) (hne : (s0 || s1 || s2 || s3) = true) :
      0 < wt (comb s0 s1 s2 s3) := by
    apply circuitP_pos c hc
    have pick : ∃ w : Wire, active ((fun x =>
        if x = a then (if s0 then (false, true) else off)
        else if x = b then (if s1 then (false, true) else off)
        else if x = d then (if s2 then (false, true) else off)
        else if x = e then (if s3 then (false, true) else off)
        else off) w) = 1 := by
      cases hs0 : s0
      · cases hs1 : s1
        · cases hs2 : s2
          · cases hs3 : s3
            · simp [hs0, hs1, hs2, hs3] at hne
            · exact ⟨e, by simp [Ne.symm hae, Ne.symm hbe, Ne.symm hde, active]⟩
          · exact ⟨d, by simp [Ne.symm had, Ne.symm hbd, active]⟩
        · exact ⟨b, by simp [Ne.symm hab, active]⟩
      · exact ⟨a, by simp [active]⟩
    obtain ⟨w, hw⟩ := pick
    unfold wt; rw [total_erase w]; omega
  have comb_join (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
      joinP (comb a0 a1 a2 a3) (comb b0 b1 b2 b3) =
      comb (a0 ^^ b0) (a1 ^^ b1) (a2 ^^ b2) (a3 ^^ b3) := by
    unfold comb
    rw [← g_join]
    congr 1
    funext x
    by_cases hxa : x = a
    · subst hxa; simp only [↓reduceIte, joinP, mix, off]; cases a0 <;> cases b0 <;> rfl
    by_cases hxb : x = b
    · subst hxb; simp only [hxa, ↓reduceIte, joinP, mix, off]; cases a1 <;> cases b1 <;> rfl
    by_cases hxd : x = d
    · subst hxd; simp only [hxa, hxb, ↓reduceIte, joinP, mix, off]; cases a2 <;> cases b2 <;> rfl
    by_cases hxe : x = e
    · subst hxe; simp only [hxa, hxb, hxd, ↓reduceIte, joinP, mix, off]; cases a3 <;> cases b3 <;> rfl
    simp only [hxa, hxb, hxd, hxe, ↓reduceIte, joinP, mix, off]; rfl
  have comb_target (s0 s1 s2 s3 : Bool) : TargetPa (comb s0 s1 s2 s3) := by
    apply circuitP_target c hc v
    intro i
    by_cases h1 : i = a; · subst h1; simp only [↓reduceIte]; cases s0 <;> rfl
    by_cases h2 : i = b; · subst h2; simp only [h1, ↓reduceIte]; cases s1 <;> rfl
    by_cases h3 : i = d; · subst h3; simp only [h1, h2, ↓reduceIte]; cases s2 <;> rfl
    by_cases h4 : i = e; · subst h4; simp only [h1, h2, h3, ↓reduceIte]; cases s3 <;> rfl
    simp only [h1, h2, h3, h4, ↓reduceIte, off]
  have comb_in (s0 s1 s2 s3 : Bool) : Inside (fun x => A x = true) (comb s0 s1 s2 s3) := by
    apply circuitP_in c hcl
    intro i hi
    have h1 : i ≠ a := fun eq => hi (eq ▸ ha)
    have h2 : i ≠ b := fun eq => hi (eq ▸ hb)
    have h3 : i ≠ d := fun eq => hi (eq ▸ hd)
    have h4 : i ≠ e := fun eq => hi (eq ▸ he)
    simp only [h1, h2, h3, h4, ↓reduceIte]
  have eq_p0 : p0 = comb true false false false := by
    unfold p0 comb; congr 1; funext x
    by_cases h1 : x = a
    · subst h1; simp [zAt]
    · simp only [zAt, h1, ↓reduceIte]
      by_cases h2 : x = b <;> by_cases h3 : x = d <;> by_cases h4 : x = e <;> simp [h2, h3, h4, off]
  have eq_p1 : p1 = comb false true false false := by
    unfold p1 comb; congr 1; funext x
    by_cases h2 : x = b
    · subst h2; simp [zAt, Ne.symm hab]
    · simp only [zAt, h2, ↓reduceIte]
      by_cases h1 : x = a <;> by_cases h3 : x = d <;> by_cases h4 : x = e <;> simp [h1, h3, h4, off]
  have eq_p2 : p2 = comb false false true false := by
    unfold p2 comb; congr 1; funext x
    by_cases h3 : x = d
    · subst h3; simp [zAt, Ne.symm had, Ne.symm hbd]
    · simp only [zAt, h3, ↓reduceIte]
      by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h4 : x = e <;> simp [h1, h2, h4, off]
  have eq_p3 : p3 = comb false false false true := by
    unfold p3 comb; congr 1; funext x
    by_cases h4 : x = e
    · subst h4; simp [zAt, Ne.symm hae, Ne.symm hbe, Ne.symm hde]
    · simp only [zAt, h4, ↓reduceIte]
      by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : x = d <;> simp [h1, h2, h3, off]
  have xs_comb_eq {u w : Pa} (h : Xs u = Xs w) : Xs (joinP u w) = emptyW := by
    funext i; change (Xs u i ^^ Xs w i) = false; rw [h, Bool.xor_self]
  by_cases hx0 : Xs p0 = emptyW
  · by_cases hx1 : Xs p1 = emptyW
    · by_cases hx2 : Xs p2 = emptyW
      · rw [eq_p0] at hx0; rw [eq_p1] at hx1; rw [eq_p2] at hx2
        exact kill3 (comb true false false false) (comb false true false false) (comb false false true false)
          (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
          (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) hx0 hx1 hx2
          (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
      · rcases one_x p2 p3 tp2 tp3 in2 in3 with h2 | hx3 | h23
        · exact False.elim (hx2 h2)
        · rw [eq_p0] at hx0; rw [eq_p1] at hx1; rw [eq_p3] at hx3
          exact kill3 (comb true false false false) (comb false true false false) (comb false false false true)
            (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
            (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) hx0 hx1 hx3
            (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
            (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
            (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
            (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
            (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
        · have hx23 : Xs (comb false false true true) = emptyW := by
            have := xs_comb_eq h23; rw [eq_p2, eq_p3, comb_join] at this; exact this
          rw [eq_p0] at hx0; rw [eq_p1] at hx1
          exact kill3 (comb true false false false) (comb false true false false) (comb false false true true)
            (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
            (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) hx0 hx1 hx23
            (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
            (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
            (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
            (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
            (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
    · have red (q : Pa) (tq : TargetPa q) (iq : Inside (fun x => A x = true) q) :
          Xs q = emptyW ∨ Xs (joinP p1 q) = emptyW := by
        rcases one_x p1 q tp1 tq in1 iq with h1 | hq | h1q
        · exact False.elim (hx1 h1)
        · exact .inl hq
        · exact .inr (xs_comb_eq h1q)
      rcases red p2 tp2 in2 with h2 | h2 <;> rcases red p3 tp3 in3 with h3 | h3
      · rw [eq_p0] at hx0; rw [eq_p2] at h2; rw [eq_p3] at h3
        exact kill3 (comb true false false false) (comb false false true false) (comb false false false true)
          (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
          (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) hx0 h2 h3
          (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
      · rw [eq_p0] at hx0; rw [eq_p2] at h2; rw [eq_p1, eq_p3, comb_join] at h3
        exact kill3 (comb true false false false) (comb false false true false) (comb false true false true)
          (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
          (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) hx0 h2 h3
          (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
      · rw [eq_p0] at hx0; rw [eq_p1, eq_p2, comb_join] at h2; rw [eq_p3] at h3
        exact kill3 (comb true false false false) (comb false true true false) (comb false false false true)
          (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
          (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) hx0 h2 h3
          (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
      · rw [eq_p0] at hx0; rw [eq_p1, eq_p2, comb_join] at h2; rw [eq_p1, eq_p3, comb_join] at h3
        exact kill3 (comb true false false false) (comb false true true false) (comb false true false true)
          (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
          (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) hx0 h2 h3
          (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
          (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
  · have red (q : Pa) (tq : TargetPa q) (iq : Inside (fun x => A x = true) q) :
        Xs q = emptyW ∨ Xs (joinP p0 q) = emptyW := by
      rcases one_x p0 q tp0 tq in0 iq with h0 | hq | h0q
      · exact False.elim (hx0 h0)
      · exact .inl hq
      · exact .inr (xs_comb_eq h0q)
    rcases red p1 tp1 in1 with h1 | h1 <;> rcases red p2 tp2 in2 with h2 | h2 <;> rcases red p3 tp3 in3 with h3 | h3
    · rw [eq_p1] at h1; rw [eq_p2] at h2; rw [eq_p3] at h3
      exact kill3 (comb false true false false) (comb false false true false) (comb false false false true)
        (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
        (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) h1 h2 h3
        (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
    · rw [eq_p1] at h1; rw [eq_p2] at h2; rw [eq_p0, eq_p3, comb_join] at h3
      exact kill3 (comb false true false false) (comb false false true false) (comb true false false true)
        (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
        (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) h1 h2 h3
        (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
    · rw [eq_p1] at h1; rw [eq_p0, eq_p2, comb_join] at h2; rw [eq_p3] at h3
      exact kill3 (comb false true false false) (comb true false true false) (comb false false false true)
        (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
        (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) h1 h2 h3
        (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
    · rw [eq_p1] at h1; rw [eq_p0, eq_p2, comb_join] at h2; rw [eq_p0, eq_p3, comb_join] at h3
      exact kill3 (comb false true false false) (comb true false true false) (comb true false false true)
        (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
        (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) h1 h2 h3
        (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
    · rw [eq_p0, eq_p1, comb_join] at h1; rw [eq_p2] at h2; rw [eq_p3] at h3
      exact kill3 (comb true true false false) (comb false false true false) (comb false false false true)
        (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
        (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) h1 h2 h3
        (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
    · rw [eq_p0, eq_p1, comb_join] at h1; rw [eq_p2] at h2; rw [eq_p0, eq_p3, comb_join] at h3
      exact kill3 (comb true true false false) (comb false false true false) (comb true false false true)
        (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
        (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) h1 h2 h3
        (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
    · rw [eq_p0, eq_p1, comb_join] at h1; rw [eq_p0, eq_p2, comb_join] at h2; rw [eq_p3] at h3
      exact kill3 (comb true true false false) (comb true false true false) (comb false false false true)
        (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
        (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) h1 h2 h3
        (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)
    · rw [eq_p0, eq_p1, comb_join] at h1; rw [eq_p0, eq_p2, comb_join] at h2; rw [eq_p0, eq_p3, comb_join] at h3
      exact kill3 (comb true true false false) (comb true false true false) (comb true false false true)
        (comb_target _ _ _ _) (comb_target _ _ _ _) (comb_target _ _ _ _)
        (comb_in _ _ _ _) (comb_in _ _ _ _) (comb_in _ _ _ _) h1 h2 h3
        (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl) (combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join]; exact combo_pos _ _ _ _ rfl)
        (by rw [comb_join, comb_join]; exact combo_pos _ _ _ _ rfl)

private theorem no_closed_small (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (A : Wire → Bool)
    (hne : 0 < (wires.filter A).length) (hA : (wires.filter A).length ≤ 11)
    (hcl : ∀ l ∈ c.layers, ClosedOn l.gates (fun x => A x = true)) : False := by
  by_cases hle6 : (wires.filter A).length ≤ 6
  · have ⟨a, ha_mem⟩ : ∃ a, a ∈ wires.filter A := by
      cases hf : wires.filter A with
      | nil => rw [hf] at hne; simp at hne
      | cons a _ => exact ⟨a, by simp⟩
    have ha : A a = true := (List.mem_filter.mp ha_mem).2
    have hin : Inside (fun x => A x = true) (circuitP c (zAt a)) :=
      circuitP_in c hcl (fun z hz => by
        have ne : z ≠ a := fun eq => hz (eq ▸ ha)
        simp [zAt, ne, off])
    have hw_le := wt_le_filter_inside A hin
    have ht := circuitP_target c hc v (zAt a) (fun _ => rfl)
    have hpos := circuitP_pos c hc (zAt a) (by rw [zAt_wt]; omega)
    have hd := target_distance _ ht hpos
    omega
  · have hge4 : 4 ≤ (wires.filter A).length := by omega
    obtain ⟨a, b, d, e, ma, mb, md, me, hab, had, hae, hbd, hbe, hde⟩ :=
      take4_nodup ((List.nodup_finRange 23).filter A) hge4
    exact no_four_in_closed_small c hc v A hA hcl a b d e
      (List.mem_filter.mp ma).2 (List.mem_filter.mp mb).2
      (List.mem_filter.mp md).2 (List.mem_filter.mp me).2
      hab had hae hbd hbe hde

/-- Theorem 3: Golay |0_L> admits NO non-trivial tensor-product factorization across any
    valid Clifford circuit of arbitrary depth (`r = 1`). -/
theorem no_closed_proper_subset (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (A : Wire → Bool)
    (hne : ∃ x, A x = true) (hpr : ∃ y, A y = false)
    (hcl : ∀ l ∈ c.layers, ClosedOn l.gates (fun x => A x = true)) : False := by
  have hsum : (wires.filter A).length + (wires.filter (fun x => !A x)).length = 23 := by
    have aux : ∀ l : List Wire, (l.filter A).length + (l.filter (fun x => !A x)).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => cases ha : A a <;> simp [List.filter, ha] <;> omega
    simpa [wires, List.length_finRange] using aux wires
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hpr
  have hposA : 0 < (wires.filter A).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange x, hx⟩)
  have hposB : 0 < (wires.filter (fun z => !A z)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange y, by simp [hy]⟩)
  by_cases hle : (wires.filter A).length ≤ 11
  · exact no_closed_small c hc v A hposA hle hcl
  · have hleB : (wires.filter (fun z => !A z)).length ≤ 11 := by omega
    have hclB : ∀ l ∈ c.layers, ClosedOn l.gates (fun z => (!A z) = true) := by
      intro l hl e he
      have h := hcl l hl e he
      cases ha1 : A e.1 <;> cases ha2 : A e.2 <;> simp [ha1, ha2] at h ⊢
    exact no_closed_small c hc v (fun z => !A z) hposB hleB hclB

private def mergeColor (col : Wire → Wire) (e : Pair) : Wire → Wire :=
  fun x => if col x = col e.2 then col e.1 else col x

private def runColors (es : List Pair) (col : Wire → Wire) : Wire → Wire :=
  es.foldl mergeColor col

private def numColors (col : Wire → Wire) : Nat :=
  (wires.filter (fun c => wires.any (fun x => decide (col x = c)))).length

private theorem mergeColor_preserves_eq (col : Wire → Wire) (e : Pair) {x y : Wire}
    (h : col x = col y) : mergeColor col e x = mergeColor col e y := by
  unfold mergeColor; rw [h]

private theorem mergeColor_merges (col : Wire → Wire) (e : Pair) :
    mergeColor col e e.1 = mergeColor col e e.2 := by
  unfold mergeColor; split <;> simp_all

private theorem runColors_preserves_eq (es : List Pair) (col : Wire → Wire) {x y : Wire}
    (h : col x = col y) : runColors es col x = runColors es col y := by
  induction es generalizing col with
  | nil => exact h
  | cons e es ih => exact ih (mergeColor col e) (mergeColor_preserves_eq col e h)

private theorem runColors_merges_mem (es : List Pair) (col : Wire → Wire) {e : Pair} (he : e ∈ es) :
    runColors es col e.1 = runColors es col e.2 := by
  induction es generalizing col with
  | nil => contradiction
  | cons e' es ih =>
    rcases List.mem_cons.mp he with rfl | he'
    · exact runColors_preserves_eq es (mergeColor col e) (mergeColor_merges col e)
    · exact ih (mergeColor col e') he'

private theorem numColors_merge_ge (col : Wire → Wire) (e : Pair) :
    numColors col ≤ numColors (mergeColor col e) + 1 := by
  unfold numColors
  have aux : ∀ l : List Wire, l.Nodup →
      (l.filter (fun c => wires.any (fun x => decide (col x = c)))).length ≤
      (l.filter (fun c => wires.any (fun x => decide (mergeColor col e x = c)))).length +
      (if col e.2 ∈ l then 1 else 0) := by
    intro l hn
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hn
      have hrec := ih hn.2
      by_cases ha : a = col e.2
      · subst ha
        have hnot : col e.2 ∉ l := hn.1
        simp only [hnot, ↓reduceIte] at hrec
        simp only [List.mem_cons, true_or, ↓reduceIte, List.filter_cons]
        cases h1 : wires.any (fun x => decide (col x = col e.2)) <;>
          cases h2 : wires.any (fun x => decide (mergeColor col e x = col e.2)) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      · have hmem : (col e.2 ∈ a :: l) ↔ (col e.2 ∈ l) := by simp [Ne.symm ha]
        have hkeep : wires.any (fun x => decide (col x = a)) = true →
            wires.any (fun x => decide (mergeColor col e x = a)) = true := by
          intro h
          rw [List.any_eq_true] at h ⊢
          obtain ⟨x, hx, hcx⟩ := h
          have hcx' : col x = a := of_decide_eq_true hcx
          refine ⟨x, hx, decide_eq_true ?_⟩
          unfold mergeColor
          have hne : col x ≠ col e.2 := by rw [hcx']; exact ha
          simp only [hne, ↓reduceIte]
          exact hcx'
        simp only [List.filter_cons, hmem]
        cases h1 : wires.any (fun x => decide (col x = a)) <;>
          cases h2 : wires.any (fun x => decide (mergeColor col e x = a))
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · exact False.elim (by have := hkeep h1; rw [h2] at this; contradiction)
        · simp only [↓reduceIte, List.length_cons]; omega
  have h := aux wires (List.nodup_finRange 23)
  have hm : col e.2 ∈ wires := List.mem_finRange _
  simp only [hm, ↓reduceIte] at h
  exact h

private theorem numColors_run_ge (es : List Pair) (col : Wire → Wire) :
    numColors col ≤ numColors (runColors es col) + es.length := by
  induction es generalizing col with
  | nil => simp [runColors]
  | cons e es ih =>
    have h1 := numColors_merge_ge col e
    have h2 := ih (mergeColor col e)
    change numColors col ≤ numColors (runColors es (mergeColor col e)) + (es.length + 1)
    omega

private theorem numColors_id : numColors id = 23 := by
  unfold numColors
  have hall : ∀ c ∈ wires, wires.any (fun x => decide (id x = c)) = true := by
    intro c _
    exact List.any_eq_true.mpr ⟨c, List.mem_finRange c, decide_eq_true rfl⟩
  have hfilt : wires.filter (fun c => wires.any (fun x => decide (id x = c))) = wires := by
    rw [List.filter_eq_self]
    exact hall
  rw [hfilt]; exact List.length_finRange

private theorem numColors_const (c0 : Wire) : numColors (fun _ => c0) = 1 := by
  unfold numColors
  have haux : ∀ l : List Wire, l.Nodup →
      (l.filter (fun c => wires.any (fun _ => decide (c0 = c)))).length =
      if c0 ∈ l then 1 else 0 := by
    intro l hn
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hn
      have hrec := ih hn.2
      by_cases ha : a = c0
      · subst ha
        have h0 : (⟨0, by omega⟩ : Wire) ∈ wires := List.mem_finRange _
        have hany : wires.any (fun _ => decide (a = a)) = true :=
          List.any_eq_true.mpr ⟨⟨0, by omega⟩, h0, decide_eq_true rfl⟩
        have hnot : a ∉ l := hn.1
        rw [List.filter_cons, hany]
        simp only [↓reduceIte, List.length_cons, List.mem_cons, true_or]
        rw [hrec]
        simp only [hnot, ↓reduceIte]
      · have hany : wires.any (fun _ => decide (c0 = a)) = false := by
          rw [List.any_eq_false]
          intro _ _; simp [Ne.symm ha]
        rw [List.filter_cons, hany]
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, Ne.symm ha, false_or]
        exact hrec
  rw [haux wires (List.nodup_finRange 23)]
  have hm : c0 ∈ wires := List.mem_finRange c0
  simp only [hm, ↓reduceIte]

/-- Theorem 4 (Exact Tensor-Product Connectivity Lower Bound `G ≥ n - r` for Golay `n = 23, r = 1`):
    Every valid ancilla-free full-Clifford circuit (of ANY depth) preparing `Golay.exactRay`
    must use at least 22 CNOT gates. -/
theorem golay_connectivity_lower_bound (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) : 22 ≤ totalCNOTs c := by
  let es : List Pair := c.layers.flatMap (fun l => l.gates)
  have hlen : es.length = totalCNOTs c := by
    unfold es totalCNOTs
    induction c.layers with
    | nil => rfl
    | cons l ls ih => simp [List.flatMap_cons, List.length_append, ih]
  let col : Wire → Wire := runColors es id
  have hge := numColors_run_ge es id
  rw [numColors_id, hlen] at hge
  let w0 : Wire := ⟨0, by omega⟩
  have hall_eq : ∀ x : Wire, col x = col w0 := by
    intro x
    apply Classical.byContradiction
    intro hne
    let A : Wire → Bool := fun z => decide (col z = col w0)
    have hcl : ∀ l ∈ c.layers, ClosedOn l.gates (fun z => A z = true) := by
      intro l hl e he
      have hm : e ∈ es := List.mem_flatMap.mpr ⟨l, hl, he⟩
      have heq : col e.1 = col e.2 := runColors_merges_mem es id hm
      simp [A, heq]
    exact no_closed_proper_subset c hc v A ⟨w0, by simp [A]⟩ ⟨x, by simp [A, hne]⟩ hcl
  have hconst : numColors col = 1 := by
    have heq : col = fun _ => col w0 := funext hall_eq
    rw [heq]
    exact numColors_const (col w0)
  change 23 ≤ numColors col + totalCNOTs c at hge
  omega

/-! ### Part 4: New Depth-5 Early-Late Coupling Bounds (`12 ≤ w2 + 2*w3` & Late-Layer Caps) -/

private theorem closed_union {g : List Pair} {A B : Wire → Prop}
    (ha : ClosedOn g A) (hb : ClosedOn g B) : ClosedOn g (fun x => A x ∨ B x) := by
  intro e he
  have h1 := ha e he
  have h2 := hb e he
  exact ⟨fun h => h.elim (fun x => .inl (h1.mp x)) (fun x => .inr (h2.mp x)),
         fun h => h.elim (fun x => .inl (h1.mpr x)) (fun x => .inr (h2.mpr x))⟩

/-- Theorem 5a: If `i` is paired with `j` in `L1` and BOTH `i, j` are idle in `L2`, then NOT both
    `i, j` may be idle in `L3`. -/
theorem no_l1_pair_idle_l2_and_l3 {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    (v : exactRay (output ⟨s, [l1, l2, l3, l4, l5]⟩))
    {i j : Wire} (ne : j ≠ i)
    (cl1 : ClosedOn l1.gates (fun x => x = j ∨ x = i))
    (hi2 : i ∉ ends l2.gates) (hj2 : j ∉ ends l2.gates)
    (hi3 : i ∉ ends l3.gates) (_hj3 : j ∉ ends l3.gates) : False := by
  let p1 := firstRow s l1 i
  let q1 := firstRow s l1 j
  have hp1 : Inside (fun x => x = j ∨ x = i) p1 := first_in s (.inr rfl) cl1
  have hq1 : Inside (fun x => x = j ∨ x = i) q1 := first_in s (.inl rfl) cl1
  have cl2 : ClosedOn l2.gates (fun x => x = j ∨ x = i) :=
    closed_union (closed_idle hj2) (closed_idle hi2)
  let p2 := roundP p1 l2
  let q2 := roundP q1 l2
  have hp2 : Inside (fun x => x = j ∨ x = i) p2 := locals_in (gates_in hp1 cl2) _
  have hq2 : Inside (fun x => x = j ∨ x = i) q2 := locals_in (gates_in hq1 cl2) _
  have tp : TargetPa (lastThree l3 l4 l5 p2) := five_rows h1 h2 h3 h4 h5 v (zAt i) (fun _ => rfl)
  have tq : TargetPa (lastThree l3 l4 l5 q2) := five_rows h1 h2 h3 h4 h5 v (zAt j) (fun _ => rfl)
  have tr : TargetPa (lastThree l3 l4 l5 (joinP p2 q2)) := by
    have f := five_rows h1 h2 h3 h4 h5 v (joinP (zAt i) (zAt j)) (fun _ => rfl)
    unfold fiveP at f; rw [localsP_join, roundP_join, roundP_join] at f; exact f
  have p2_pos : 0 < wt p2 := pos_round_loc h2 (first_pos s l1 h1 i)
  have q2_pos : 0 < wt q2 := pos_round_loc h2 (first_pos s l1 h1 j)
  have r2_pos : 0 < wt (joinP p2 q2) := by
    have h0 : 0 < wt (localsP (joinP (zAt i) (zAt j)) s) := by
      rw [locals_wt, (zAt_pair i j (Ne.symm ne)).1]; omega
    have h1p := pos_round_loc h1 h0
    have h2p := pos_round_loc h2 h1p
    rw [localsP_join, roundP_join, roundP_join] at h2p; exact h2p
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

private theorem triple_wt2 {a b c d : Nat}
    (h1 : a = b) (h2 : c ≤ 2 * a) (h3 : d ≤ 2 * c) (h4 : 7 ≤ d) : 2 ≤ b := by
  omega

private theorem triple_flow_arith {m1 d1 u m2 d2 m3 d3 m4 d4 m5 d5 : Nat}
    (hm1 : m1 = 2) (hd1 : d1 = 2) (hu : u = 1)
    (h2a : m2 + u ≤ 2 * m1)
    (h2b : m2 + d2 + u ≤ 2 * m1 + d1)
    (h2c : m2 + d1 + u ≤ 2 * m1 + d2)
    (h3m : m3 = m2) (h3d : d3 = d2)
    (h4b : m4 + d4 ≤ 2 * m3 + d3) (h4c : m4 + d3 ≤ 2 * m3 + d4)
    (h5b : m5 + d5 ≤ 2 * m4 + d4) (h5c : m5 + d4 ≤ 2 * m4 + d5) :
    m5 + d5 ≤ 14 ∧ m5 ≤ 10 + d5 := by
  omega

private theorem idle_l3_contradiction {l2 l3 l4 l5 : Layer}
    (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    {i j : Wire} (ne_ji : j ≠ i) (hi2 : i ∉ ends l2.gates)
    (p1 q1 : Pa)
    (hp1 : Inside (fun x => x = j ∨ x = i) p1)
    (hq1 : Inside (fun x => x = j ∨ x = i) q1)
    (even : clash p1 q1 % 2 = 0)
    (hcl3p : gatesP (roundP p1 l2) l3.gates = roundP p1 l2)
    (hcl3q : gatesP (roundP q1 l2) l3.gates = roundP q1 l2)
    (hcl3r : gatesP (roundP (joinP p1 q1) l2) l3.gates = roundP (joinP p1 q1) l2)
    (tp5 : TargetPa (roundP (roundP (roundP (roundP p1 l2) l3) l4) l5))
    (tq5 : TargetPa (roundP (roundP (roundP (roundP q1 l2) l3) l4) l5))
    (tr5 : TargetPa (joinP (roundP (roundP (roundP (roundP p1 l2) l3) l4) l5)
                           (roundP (roundP (roundP (roundP q1 l2) l3) l4) l5)))
    (p1_pos : 0 < wt p1) (q1_pos : 0 < wt q1) (r1_pos : 0 < wt (joinP p1 q1)) : False := by
  have m3_eq : mass (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3) =
      mass (roundP p1 l2) (roundP q1 l2) := by
    change mass (localsP (gatesP (roundP p1 l2) l3.gates) l3.afterGates)
                (localsP (gatesP (roundP q1 l2) l3.gates) l3.afterGates) = _
    rw [locals_mass, hcl3p, hcl3q]
  have d3_eq : clash (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3) =
      clash (roundP p1 l2) (roundP q1 l2) := by
    change clash (localsP (gatesP (roundP p1 l2) l3.gates) l3.afterGates)
                 (localsP (gatesP (roundP q1 l2) l3.gates) l3.afterGates) = _
    rw [locals_clash, hcl3p, hcl3q]
  have wp3_eq : wt (roundP (roundP p1 l2) l3) = wt (roundP p1 l2) := by
    change wt (localsP (gatesP (roundP p1 l2) l3.gates) l3.afterGates) = _
    rw [locals_wt, hcl3p]
  have wq3_eq : wt (roundP (roundP q1 l2) l3) = wt (roundP q1 l2) := by
    change wt (localsP (gatesP (roundP q1 l2) l3.gates) l3.afterGates) = _
    rw [locals_wt, hcl3q]
  have wr3_eq : wt (joinP (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3)) =
      wt (joinP (roundP p1 l2) (roundP q1 l2)) := by
    rw [← roundP_join, ← roundP_join]
    change wt (localsP (gatesP (roundP (joinP p1 q1) l2) l3.gates) l3.afterGates) = _
    rw [locals_wt, hcl3r]
  have p5_pos : 0 < wt (roundP (roundP (roundP (roundP p1 l2) l3) l4) l5) :=
    pos_round_loc h5 (pos_round_loc h4 (pos_round_loc h3 (pos_round_loc h2 p1_pos)))
  have q5_pos : 0 < wt (roundP (roundP (roundP (roundP q1 l2) l3) l4) l5) :=
    pos_round_loc h5 (pos_round_loc h4 (pos_round_loc h3 (pos_round_loc h2 q1_pos)))
  have r5_pos : 0 < wt (joinP (roundP (roundP (roundP (roundP p1 l2) l3) l4) l5)
                              (roundP (roundP (roundP (roundP q1 l2) l3) l4) l5)) := by
    rw [← roundP_join, ← roundP_join, ← roundP_join, ← roundP_join]
    exact pos_round_loc h5 (pos_round_loc h4 (pos_round_loc h3 (pos_round_loc h2 r1_pos)))
  have dp5 := target_distance _ tp5 p5_pos
  have dq5 := target_distance _ tq5 q5_pos
  have dr5 := target_distance _ tr5 r5_pos
  have s4p := (step_wt l4 h4 (roundP (roundP p1 l2) l3)).1
  have s5p := (step_wt l5 h5 (roundP (roundP (roundP p1 l2) l3) l4)).1
  have s4q := (step_wt l4 h4 (roundP (roundP q1 l2) l3)).1
  have s5q := (step_wt l5 h5 (roundP (roundP (roundP q1 l2) l3) l4)).1
  have s4r := (step_wt l4 h4 (joinP (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3))).1
  have s5r := (step_wt l5 h5 (roundP (joinP (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3)) l4)).1
  rw [roundP_join] at s4r
  rw [roundP_join, roundP_join] at s5r
  have wp2 : 2 ≤ wt (roundP p1 l2) := triple_wt2 wp3_eq s4p s5p dp5
  have wq2 : 2 ≤ wt (roundP q1 l2) := triple_wt2 wq3_eq s4q s5q dq5
  have wr2 : 2 ≤ wt (roundP (joinP p1 q1) l2) := by
    rw [roundP_join]; exact triple_wt2 wr3_eq s4r s5r dr5
  have init := bell_start h2 ne_ji hi2 p1 q1 hp1 hq1 even wp2 wq2 wr2
  have i2 := (idle_flow l2 h2 i hi2 p1 q1).2
  have i4 := (round_flow l4 h4 (roundP (roundP p1 l2) l3) (roundP (roundP q1 l2) l3)).2.2
  have i5 := (round_flow l5 h5 (roundP (roundP (roundP p1 l2) l3) l4)
                               (roundP (roundP (roundP q1 l2) l3) l4)).2.2
  have hbound := triple_flow_arith
    init.1 init.2.1 init.2.2
    i2.1 i2.2.1 i2.2.2
    m3_eq d3_eq
    i4.2.1 i4.2.2.1
    i5.2.1 i5.2.2.1
  exact impossible_stats golay_obstruction _ _ tp5 tq5 tr5 dp5 dq5 dr5 hbound.1 hbound.2

/-- Theorem 5b: If `i` is idle in `L2`, paired with `j` in `L1`, and `j` is paired with `k` in `L2`,
    then NOT all three of `{i, j, k}` may be idle in `L3`. -/
theorem no_l2_idle_triple_untouched_by_l3 {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    (v : exactRay (output ⟨s, [l1, l2, l3, l4, l5]⟩))
    {i j k : Wire} (ne_ji : j ≠ i) (_ne_kj : k ≠ j)
    (cl1 : ClosedOn l1.gates (fun x => x = j ∨ x = i))
    (hi2 : i ∉ ends l2.gates)
    (cl2 : ClosedOn l2.gates (fun x => x = k ∨ x = j))
    (hi3 : i ∉ ends l3.gates) (hj3 : j ∉ ends l3.gates) (hk3 : k ∉ ends l3.gates) : False := by
  have hp1 : Inside (fun x => x = j ∨ x = i) (firstRow s l1 i) := first_in s (.inr rfl) cl1
  have hq1 : Inside (fun x => x = j ∨ x = i) (firstRow s l1 j) := first_in s (.inl rfl) cl1
  have clT2 : ClosedOn l2.gates (fun x => x = k ∨ x = j ∨ x = i) := by
    have h := closed_union cl2 (closed_idle hi2)
    intro e he
    have he' := h e he
    exact ⟨fun a => by rcases a with h1 | h2 | h3; exact (he'.mp (.inl (.inl h1))).elim (fun z => z.elim .inl (fun w => .inr (.inl w))) (fun w => .inr (.inr w)); exact (he'.mp (.inl (.inr h2))).elim (fun z => z.elim .inl (fun w => .inr (.inl w))) (fun w => .inr (.inr w)); exact (he'.mp (.inr h3)).elim (fun z => z.elim .inl (fun w => .inr (.inl w))) (fun w => .inr (.inr w)),
           fun a => by rcases a with h1 | h2 | h3; exact (he'.mpr (.inl (.inl h1))).elim (fun z => z.elim .inl (fun w => .inr (.inl w))) (fun w => .inr (.inr w)); exact (he'.mpr (.inl (.inr h2))).elim (fun z => z.elim .inl (fun w => .inr (.inl w))) (fun w => .inr (.inr w)); exact (he'.mpr (.inr h3)).elim (fun z => z.elim .inl (fun w => .inr (.inl w))) (fun w => .inr (.inr w))⟩
  have hp2T : Inside (fun x => x = k ∨ x = j ∨ x = i) (roundP (firstRow s l1 i) l2) :=
    locals_in (gates_in (fun x hx => hp1 x (fun h => hx (.inr h))) clT2) _
  have hq2T : Inside (fun x => x = k ∨ x = j ∨ x = i) (roundP (firstRow s l1 j) l2) :=
    locals_in (gates_in (fun x hx => hq1 x (fun h => hx (.inr h))) clT2) _
  have hr2T : Inside (fun x => x = k ∨ x = j ∨ x = i) (roundP (joinP (firstRow s l1 i) (firstRow s l1 j)) l2) := by
    rw [roundP_join]; exact in_join hp2T hq2T
  have hclT3 : ClosedOn l3.gates (fun z => z = k ∨ z = j ∨ z = i) :=
    closed_union (closed_idle hk3) (closed_union (closed_idle hj3) (closed_idle hi3))
  have clT3_eq : ∀ p : Pa, Inside (fun x => x = k ∨ x = j ∨ x = i) p →
      gatesP p l3.gates = p := by
    intro p hp
    funext x
    by_cases hT : x = k ∨ x = j ∨ x = i
    · have hx3 : x ∉ ends l3.gates := by
        rcases hT with rfl | rfl | rfl <;> assumption
      exact gatesP_out p l3.gates x hx3
    · rw [gates_in hp hclT3 x hT, hp x hT]
  have tp5 : TargetPa (roundP (roundP (roundP (roundP (firstRow s l1 i) l2) l3) l4) l5) :=
    five_rows h1 h2 h3 h4 h5 v (zAt i) (fun _ => rfl)
  have tq5 : TargetPa (roundP (roundP (roundP (roundP (firstRow s l1 j) l2) l3) l4) l5) :=
    five_rows h1 h2 h3 h4 h5 v (zAt j) (fun _ => rfl)
  have tr5 : TargetPa (joinP (roundP (roundP (roundP (roundP (firstRow s l1 i) l2) l3) l4) l5)
                             (roundP (roundP (roundP (roundP (firstRow s l1 j) l2) l3) l4) l5)) := by
    have f := five_rows h1 h2 h3 h4 h5 v (joinP (zAt i) (zAt j)) (fun _ => rfl)
    unfold fiveP lastThree lastTwo at f
    rw [localsP_join, roundP_join, roundP_join, roundP_join, roundP_join, roundP_join] at f
    exact f
  have r1_pos : 0 < wt (joinP (firstRow s l1 i) (firstRow s l1 j)) := by
    have h0 : 0 < wt (localsP (joinP (zAt i) (zAt j)) s) := by
      rw [locals_wt, (zAt_pair i j (Ne.symm ne_ji)).1]
      exact Nat.zero_lt_two
    have h1p := pos_round_loc h1 h0
    rw [localsP_join, roundP_join] at h1p; exact h1p
  have even : clash (firstRow s l1 i) (firstRow s l1 j) % 2 = 0 := by
    have e1 := (round_flow l1 h1 (localsP (zAt i) s) (localsP (zAt j) s)).2.2.2.2.2
    rw [locals_clash, (zAt_pair i j (Ne.symm ne_ji)).2] at e1
    exact e1
  exact idle_l3_contradiction h2 h3 h4 h5 ne_ji hi2
    (firstRow s l1 i) (firstRow s l1 j) hp1 hq1 even
    (clT3_eq _ hp2T) (clT3_eq _ hq2T) (clT3_eq _ hr2T)
    tp5 tq5 tr5 (first_pos s l1 h1 i) (first_pos s l1 h1 j) r1_pos

private def partnerOf (g : List Pair) (i : Wire) : Option Wire :=
  match g with
  | [] => none
  | (a, b) :: rest => if i = a then some b else if i = b then some a else partnerOf rest i

private theorem partnerOf_none_iff (g : List Pair) (i : Wire) :
    partnerOf g i = none ↔ i ∉ ends g := by
  induction g with
  | nil => simp [partnerOf, ends]
  | cons e g ih =>
    obtain ⟨a, b⟩ := e
    change (if i = a then some b else if i = b then some a else partnerOf g i) = none ↔
      i ∉ a :: b :: ends g
    by_cases h1 : i = a
    · subst h1; simp
    by_cases h2 : i = b
    · subst h2; simp [h1]
    simp [h1, h2, ih]

private theorem partnerOf_some_spec {g : List Pair} (hg : Good g) {i j : Wire}
    (h : partnerOf g i = some j) :
    j ≠ i ∧ j ∈ ends g ∧ ClosedOn g (fun x => x = j ∨ x = i) ∧ partnerOf g j = some i := by
  induction g with
  | nil => simp [partnerOf] at h
  | cons e g ih =>
    obtain ⟨a, b⟩ := e
    obtain ⟨ne, ha, hb, gg⟩ := good_cons hg
    simp only [partnerOf] at h
    by_cases h1 : i = a
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨Ne.symm ne, by simp [ends], ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · simp
        · obtain ⟨hu1, hu2⟩ := mem_ends hu'
          exact iff_of_false (by rintro (e | e); exact hb (e ▸ hu1); exact ha (e ▸ hu1))
            (by rintro (e | e); exact hb (e ▸ hu2); exact ha (e ▸ hu2))
      · simp [partnerOf, Ne.symm ne]
    · by_cases h2 : i = b
      · subst h2
        simp only [h1, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨ne, by simp [ends], ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · simp
          · obtain ⟨hu1, hu2⟩ := mem_ends hu'
            exact iff_of_false (by rintro (e | e); exact ha (e ▸ hu1); exact hb (e ▸ hu1))
              (by rintro (e | e); exact ha (e ▸ hu2); exact hb (e ▸ hu2))
        · simp [partnerOf]
      · simp only [h1, h2, ↓reduceIte] at h
        obtain ⟨jne, jmem, jcl, jback⟩ := ih gg h
        have jna : j ≠ a := fun eq => ha (eq ▸ jmem)
        have jnb : j ≠ b := fun eq => hb (eq ▸ jmem)
        refine ⟨jne, by change j ∈ a :: b :: ends g; simp [jmem], ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact iff_of_false (by rintro (e | e); exact jna e.symm; exact h1 e.symm)
              (by rintro (e | e); exact jnb e.symm; exact h2 e.symm)
          · exact jcl u hu'
        · simp [partnerOf, jna, jnb, jback]

private theorem double_count_le_two {xs ys : List Wire} (R : Wire → Wire → Bool)
    (hleft : ∀ x ∈ xs, ∃ y ∈ ys, R x y = true)
    (hright : ∀ y ∈ ys, (xs.filter (fun x => R x y)).length ≤ 2) :
    xs.length ≤ 2 * ys.length := by
  have hsum : xs.length ≤ (ys.map (fun y => (xs.filter (fun x => R x y)).length)).sum := by
    have aux : ∀ l : List Wire, (∀ x ∈ l, ∃ y ∈ ys, R x y = true) →
        l.length ≤ (ys.map (fun y => (l.filter (fun x => R x y)).length)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        have hrec := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        obtain ⟨y0, hy0, hRy0⟩ := hl a List.mem_cons_self
        have hinc : ∀ ks : List Wire,
            (ks.map (fun y => (l.filter (fun x => R x y)).length)).sum +
            (if y0 ∈ ks then 1 else 0) ≤
            (ks.map (fun y => ((a :: l).filter (fun x => R x y)).length)).sum := by
          have hstep : ∀ y : Wire,
              (l.filter (fun x => R x y)).length ≤ ((a :: l).filter (fun x => R x y)).length := by
            intro y
            rw [List.filter_cons]
            cases R a y <;> simp
          have hstep1 : (l.filter (fun x => R x y0)).length + 1 =
              ((a :: l).filter (fun x => R x y0)).length := by
            rw [List.filter_cons, hRy0]
            simp
          have hmono : ∀ ms : List Wire,
              (ms.map (fun y => (l.filter (fun x => R x y)).length)).sum ≤
              (ms.map (fun y => ((a :: l).filter (fun x => R x y)).length)).sum := by
            intro ms; induction ms with
            | nil => simp
            | cons m ms ihm =>
              rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
              have hm := hstep m
              omega
          intro ks
          induction ks with
          | nil => simp
          | cons k ks ihk =>
            rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
            by_cases hky : k = y0
            · subst hky
              simp only [List.mem_cons, true_or, ↓reduceIte]
              have htail := hmono ks
              omega
            · simp only [List.mem_cons, Ne.symm hky, false_or]
              have hk := hstep k
              omega
        have hi := hinc ys
        simp only [hy0, ↓reduceIte] at hi
        rw [List.length_cons]
        omega
    exact aux xs hleft
  have hup : ∀ ks : List Wire, (∀ y ∈ ks, (xs.filter (fun x => R x y)).length ≤ 2) →
      (ks.map (fun y => (xs.filter (fun x => R x y)).length)).sum ≤ 2 * ks.length := by
    intro ks hks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have hk := hks k List.mem_cons_self
      have hrest := ih (fun y hy => hks y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hu := hup ys hright
  omega

/-- Theorem 6 (New Depth-5 Early-Late Coupling Inequality):
    Every valid 5-layer full-Clifford circuit preparing `Golay.exactRay` satisfies
    `12 ≤ w2 + 2 * w3` (i.e., `23 ≤ 2 * w2 + 4 * w3`). -/
theorem depth5_w2_add_2w3_ge_12 {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    (v : exactRay (output ⟨s, [l1, l2, l3, l4, l5]⟩)) :
    12 ≤ l2.gates.length + 2 * l3.gates.length := by
  let I2 : List Wire := wires.filter (fun x => decide (x ∉ ends l2.gates))
  let A3 : List Wire := wires.filter (fun x => decide (x ∈ ends l3.gates))
  let R (i y : Wire) : Bool :=
    decide (y = i) ||
    match partnerOf l1.gates i with
    | none => false
    | some j =>
      decide (y = j) ||
      match partnerOf l2.gates j with
      | none => false
      | some k => decide (y = k)
  have hleft : ∀ i ∈ I2, ∃ y ∈ A3, R i y = true := by
    intro i hi
    have hi2 : i ∉ ends l2.gates := of_decide_eq_true (List.mem_filter.mp hi).2
    cases hp1 : partnerOf l1.gates i with
    | none =>
      have hi1 : i ∉ ends l1.gates := (partnerOf_none_iff l1.gates i).mp hp1
      have hi3 : i ∈ ends l3.gates :=
        Classical.byContradiction (fun h => no_triple_idle_123 h1 h2 h3 h4 h5 v hi1 hi2 h)
      exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi3⟩, by simp [R]⟩
    | some j =>
      obtain ⟨ne_ji, _, cl1, _⟩ := partnerOf_some_spec h1 hp1
      cases hp2 : partnerOf l2.gates j with
      | none =>
        have hj2 : j ∉ ends l2.gates := (partnerOf_none_iff l2.gates j).mp hp2
        by_cases hi3 : i ∈ ends l3.gates
        · exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi3⟩, by simp [R]⟩
        · have hj3 : j ∈ ends l3.gates := Classical.byContradiction (fun h =>
            no_l1_pair_idle_l2_and_l3 h1 h2 h3 h4 h5 v ne_ji cl1 hi2 hj2 hi3 h)
          exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj3⟩, by simp [R, hp1]⟩
      | some k =>
        obtain ⟨ne_kj, _, cl2, _⟩ := partnerOf_some_spec h2 hp2
        by_cases hi3 : i ∈ ends l3.gates
        · exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi3⟩, by simp [R]⟩
        by_cases hj3 : j ∈ ends l3.gates
        · exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj3⟩, by simp [R, hp1]⟩
        have hk3 : k ∈ ends l3.gates := Classical.byContradiction (fun h =>
          no_l2_idle_triple_untouched_by_l3 h1 h2 h3 h4 h5 v ne_ji ne_kj cl1 hi2 cl2 hi3 hj3 h)
        exact ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hk3⟩, by simp [R, hp1, hp2]⟩
  have hright : ∀ y ∈ A3, (I2.filter (fun i => R i y)).length ≤ 2 := by
    intro y _
    let cands : List Wire :=
      if y ∈ ends l2.gates then
        (match partnerOf l1.gates y with | some a => [a] | none => []) ++
        (match partnerOf l2.gates y with
         | some j => match partnerOf l1.gates j with | some b => [b] | none => []
         | none => [])
      else
        [y] ++ (match partnerOf l1.gates y with | some a => [a] | none => [])
    have hc_le : cands.length ≤ 2 := by
      have hopt : ∀ o : Option Wire, (match o with | some a => [a] | none => []).length ≤ 1 := by
        intro o; cases o <;> simp
      unfold cands
      split
      · rw [List.length_append]
        have h1o := hopt (partnerOf l1.gates y)
        have h2o : (match partnerOf l2.gates y with
            | some j => match partnerOf l1.gates j with | some b => [b] | none => []
            | none => []).length ≤ 1 := by
          cases partnerOf l2.gates y with
          | none => simp
          | some j => exact hopt (partnerOf l1.gates j)
        omega
      · rw [List.length_append]
        have h1o := hopt (partnerOf l1.gates y)
        simp only [List.length_cons, List.length_nil]
        omega
    have hsub : I2.filter (fun i => R i y) ⊆ cands := by
      intro i hi
      obtain ⟨hiI2, hR⟩ := List.mem_filter.mp hi
      have hi2 : i ∉ ends l2.gates := of_decide_eq_true (List.mem_filter.mp hiI2).2
      unfold cands
      split
      · next hy2 =>
        have hyi : y ≠ i := fun eq => hi2 (eq ▸ hy2)
        simp only [R, decide_eq_false hyi, Bool.false_or] at hR
        cases hp1 : partnerOf l1.gates i with
        | none => simp [hp1] at hR
        | some j =>
          simp only [hp1] at hR
          obtain ⟨_, _, _, hback1⟩ := partnerOf_some_spec h1 hp1
          by_cases hyj : y = j
          · subst hyj
            simp [hback1]
          · simp only [decide_eq_false hyj, Bool.false_or] at hR
            cases hp2 : partnerOf l2.gates j with
            | none => simp [hp2] at hR
            | some k =>
              simp only [hp2] at hR
              have hyk : y = k := of_decide_eq_true hR
              subst hyk
              obtain ⟨_, _, _, hback2⟩ := partnerOf_some_spec h2 hp2
              simp [hback2, hback1]
      · next hy2 =>
        by_cases hyi : y = i
        · subst hyi; simp
        · simp only [R, decide_eq_false hyi, Bool.false_or] at hR
          cases hp1 : partnerOf l1.gates i with
          | none => simp [hp1] at hR
          | some j =>
            simp only [hp1] at hR
            obtain ⟨_, _, _, hback1⟩ := partnerOf_some_spec h1 hp1
            by_cases hyj : y = j
            · subst hyj; simp [hback1]
            · simp only [decide_eq_false hyj, Bool.false_or] at hR
              cases hp2 : partnerOf l2.gates j with
              | none => simp [hp2] at hR
              | some k =>
                simp only [hp2] at hR
                have hyk : y = k := of_decide_eq_true hR
                subst hyk
                obtain ⟨_, hkmem, _, _⟩ := partnerOf_some_spec h2 hp2
                exact False.elim (hy2 hkmem)
    have hnd : (I2.filter (fun i => R i y)).Nodup := ((List.nodup_finRange 23).filter _).filter _
    have := hnd.length_le_of_subset hsub
    omega
  have hdc := double_count_le_two R hleft hright
  have hI2 : I2.length = 23 - 2 * l2.gates.length := by
    have hsum : (wires.filter (fun i => decide (i ∈ ends l2.gates))).length + I2.length = 23 := by
      have aux : ∀ l : List Wire, (l.filter (fun i => decide (i ∈ ends l2.gates))).length +
          (l.filter (fun i => decide (i ∉ ends l2.gates))).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons a l ih =>
          by_cases h : a ∈ ends l2.gates
          · have hnn : ¬(a ∉ ends l2.gates) := fun hn => hn h
            simp only [List.filter_cons, decide_eq_true h, decide_eq_false hnn, Bool.false_eq_true,
              ↓reduceIte, List.length_cons]
            omega
          · simp only [List.filter_cons, decide_eq_false h, decide_eq_true h, Bool.false_eq_true,
              ↓reduceIte, List.length_cons]
            omega
      have h23 : wires.length = 23 := List.length_finRange
      have haux := aux wires
      change (wires.filter (fun i => decide (i ∈ ends l2.gates))).length + I2.length = wires.length at haux
      omega
    have hact : (wires.filter (fun i => decide (i ∈ ends l2.gates))).length = 2 * l2.gates.length := by
      have hsub1 : wires.filter (fun i => decide (i ∈ ends l2.gates)) ⊆ ends l2.gates :=
        fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
      have hsub2 : ends l2.gates ⊆ wires.filter (fun i => decide (i ∈ ends l2.gates)) :=
        fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
      have hnd1 : (wires.filter (fun i => decide (i ∈ ends l2.gates))).Nodup := (List.nodup_finRange 23).filter _
      have ha := hnd1.length_le_of_subset hsub1
      have hb := (show (ends l2.gates).Nodup from h2).length_le_of_subset hsub2
      have hlen := ends_len_loc l2.gates
      omega
    omega
  have hA3 : A3.length = 2 * l3.gates.length := by
    have hsub1 : A3 ⊆ ends l3.gates := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have hsub2 : ends l3.gates ⊆ A3 := fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
    have hndA : A3.Nodup := (List.nodup_finRange 23).filter _
    have ha := hndA.length_le_of_subset hsub1
    have hb := (show (ends l3.gates).Nodup from h3).length_le_of_subset hsub2
    have hlen := ends_len_loc l3.gates
    omega
  omega

/-- Theorem 7 (Master Extended Depth-5 Full-Clifford Bounds, EXP-027):
    Combines exact connectivity (`22 ≤ G`), early-late coupling (`12 ≤ w2 + 2*w3`),
    late-layer total lower bound (`6 ≤ w3 + w4 + w5`), and conditional late-layer bounds
    when `w1 + w2 ≤ 11` (`3 ≤ w5 ∧ 5 ≤ w4 + w5`). -/
theorem depth5_extended_bounds {s : List Local} {l1 l2 l3 l4 l5 : Layer}
    (h1 : l1.valid) (h2 : l2.valid) (h3 : l3.valid) (h4 : l4.valid) (h5 : l5.valid)
    (v : exactRay (output ⟨s, [l1, l2, l3, l4, l5]⟩)) :
    let w1 := l1.gates.length
    let w2 := l2.gates.length
    let w3 := l3.gates.length
    let w4 := l4.gates.length
    let w5 := l5.gates.length
    22 ≤ w1 + w2 + w3 + w4 + w5 ∧
    12 ≤ w2 + 2 * w3 ∧
    6 ≤ w3 + w4 + w5 ∧
    (w1 + w2 ≤ 11 → 3 ≤ w5 ∧ 5 ≤ w4 + w5) := by
  intro w1 w2 w3 w4 w5
  have hconn : 22 ≤ w1 + w2 + w3 + w4 + w5 := by
    have hvalid : ∀ l ∈ ([l1, l2, l3, l4, l5] : List Layer), l.valid := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl; exact h1
      rcases List.mem_cons.mp hl with rfl | hl; exact h2
      rcases List.mem_cons.mp hl with rfl | hl; exact h3
      rcases List.mem_cons.mp hl with rfl | hl; exact h4
      rcases List.mem_cons.mp hl with rfl | hl; exact h5
      contradiction
    have h := golay_connectivity_lower_bound ⟨s, [l1, l2, l3, l4, l5]⟩ hvalid v
    unfold totalCNOTs at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    omega
  have hw23 : 12 ≤ w2 + 2 * w3 := depth5_w2_add_2w3_ge_12 h1 h2 h3 h4 h5 v
  have from_idle12 : ∀ i : Wire, i ∉ ends l1.gates → i ∉ ends l2.gates →
      3 ≤ w5 ∧ 5 ≤ w4 + w5 ∧ 6 ≤ w3 + w4 + w5 := by
    intro i hi1 hi2
    let p1 := firstRow s l1 i
    let p2 := roundP p1 l2
    let p3 := roundP p2 l3
    let p4 := roundP p3 l4
    let p5 := roundP p4 l5
    have in1 : Inside (fun x => x = i) p1 := first_in s rfl (closed_idle hi1)
    have in2 : Inside (fun x => x = i) p2 := locals_in (gates_in in1 (closed_idle hi2)) _
    have cap : ∀ a : Axis, active a ≤ 1 := by decide
    have wp2 : wt p2 ≤ 1 := by
      have eq : wt p2 = active (p2 i) := total_single i (fun x => active (p2 x)) (fun j hj => by rw [in2 j hj]; rfl)
      have := cap (p2 i); omega
    have wp3_doub : wt p3 ≤ 2 * wt p2 := (step_wt l3 h3 p2).1
    have wp3_lin : wt p3 ≤ wt p2 + w3 := (roundP_linear_flow_caps l3 h3 p2 p2).1
    have wp4_doub : wt p4 ≤ 2 * wt p3 := (step_wt l4 h4 p3).1
    have wp4_lin : wt p4 ≤ wt p3 + w4 := (roundP_linear_flow_caps l4 h4 p3 p3).1
    have wp5_lin : wt p5 ≤ wt p4 + w5 := (roundP_linear_flow_caps l5 h5 p4 p4).1
    have tp5 : TargetPa p5 := five_rows h1 h2 h3 h4 h5 v (zAt i) (fun _ => rfl)
    have dp5 : 7 ≤ wt p5 := target_distance _ tp5
      (pos_round_loc h5 (pos_round_loc h4 (pos_round_loc h3 (pos_round_loc h2 (first_pos s l1 h1 i)))))
    omega
  have hlate : 6 ≤ w3 + w4 + w5 := by
    obtain ⟨i, hi2⟩ := spare_wire l2 h2
    by_cases hi1 : i ∈ ends l1.gates
    · obtain ⟨j, ne, _, cl1⟩ := closed_pair h1 hi1
      let p1 := firstRow s l1 i
      let q1 := firstRow s l1 j
      let p2 := roundP p1 l2
      let q2 := roundP q1 l2
      let p3 := roundP p2 l3
      let q3 := roundP q2 l3
      let p4 := roundP p3 l4
      let q4 := roundP q3 l4
      let p5 := roundP p4 l5
      let q5 := roundP q4 l5
      have hp1 : Inside (fun x => x = j ∨ x = i) p1 := first_in s (.inr rfl) cl1
      have hq1 : Inside (fun x => x = j ∨ x = i) q1 := first_in s (.inl rfl) cl1
      have cap_occ : ∀ a b : Axis, occupied a b ≤ 1 := by decide
      have cap_crs : ∀ a b : Axis, cross a b ≤ 1 := by decide
      have m1_eq : mass p1 q1 = occupied (p1 j) (q1 j) + occupied (p1 i) (q1 i) :=
        total_pair j i ne _ (fun x hxj hxi => by rw [hp1 x (not_or_intro hxj hxi), hq1 x (not_or_intro hxj hxi)]; rfl)
      have d1_eq : clash p1 q1 = cross (p1 j) (q1 j) + cross (p1 i) (q1 i) :=
        total_pair j i ne _ (fun x hxj hxi => by rw [hp1 x (not_or_intro hxj hxi), hq1 x (not_or_intro hxj hxi)]; rfl)
      have hocc_j := cap_occ (p1 j) (q1 j); have hocc_i := cap_occ (p1 i) (q1 i)
      have hcrs_j := cap_crs (p1 j) (q1 j); have hcrs_i := cap_crs (p1 i) (q1 i)
      have i2 := (idle_flow l2 h2 i hi2 p1 q1).2
      have i2_m : mass p2 q2 + occupied (p1 i) (q1 i) ≤ 2 * mass p1 q1 := i2.1
      have i2_md : mass p2 q2 + clash p2 q2 + occupied (p1 i) (q1 i) ≤ 2 * mass p1 q1 + clash p1 q1 := i2.2.1
      have c3 : 2 * mass p3 q3 + clash p3 q3 ≤ 2 * mass p2 q2 + clash p2 q2 + 2 * w3 :=
        (roundP_linear_flow_caps l3 h3 p2 q2).2.2.2
      have c4 : 2 * mass p4 q4 + clash p4 q4 ≤ 2 * mass p3 q3 + clash p3 q3 + 2 * w4 :=
        (roundP_linear_flow_caps l4 h4 p3 q3).2.2.2
      have c5 : 2 * mass p5 q5 + clash p5 q5 ≤ 2 * mass p4 q4 + clash p4 q4 + 2 * w5 :=
        (roundP_linear_flow_caps l5 h5 p4 q4).2.2.2
      have tp5 : TargetPa p5 := five_rows h1 h2 h3 h4 h5 v (zAt i) (fun _ => rfl)
      have tq5 : TargetPa q5 := five_rows h1 h2 h3 h4 h5 v (zAt j) (fun _ => rfl)
      have tr5 : TargetPa (joinP p5 q5) := by
        have f := five_rows h1 h2 h3 h4 h5 v (joinP (zAt i) (zAt j)) (fun _ => rfl)
        unfold fiveP lastThree lastTwo at f
        rw [localsP_join, roundP_join, roundP_join, roundP_join, roundP_join, roundP_join] at f
        exact f
      have p5_pos : 0 < wt p5 := pos_round_loc h5 (pos_round_loc h4 (pos_round_loc h3 (pos_round_loc h2 (first_pos s l1 h1 i))))
      have q5_pos : 0 < wt q5 := pos_round_loc h5 (pos_round_loc h4 (pos_round_loc h3 (pos_round_loc h2 (first_pos s l1 h1 j))))
      have r5_pos : 0 < wt (joinP p5 q5) := by
        have h0 : 0 < wt (localsP (joinP (zAt i) (zAt j)) s) := by
          rw [locals_wt, (zAt_pair i j (Ne.symm ne)).1]; omega
        have h := pos_round_loc h5 (pos_round_loc h4 (pos_round_loc h3 (pos_round_loc h2 (pos_round_loc h1 h0))))
        rw [localsP_join, roundP_join, roundP_join, roundP_join, roundP_join, roundP_join] at h
        exact h
      have htrip := golay_triple_weight_ge_22 p5 q5 tp5 tq5 tr5 p5_pos q5_pos r5_pos
      have hmd2 : 2 * mass p2 q2 + clash p2 q2 ≤ 8 := by
        by_cases h0i : occupied (p1 i) (q1 i) = 0
        · have hc0i : cross (p1 i) (q1 i) = 0 := by
            have aux : ∀ a b : Axis, occupied a b = 0 → cross a b = 0 := by decide
            exact aux (p1 i) (q1 i) h0i
          omega
        · omega
      omega
    · exact (from_idle12 i hi1 hi2).2.2
  have hcond : w1 + w2 ≤ 11 → 3 ≤ w5 ∧ 5 ≤ w4 + w5 := by
    intro hle11
    have hex : ∃ i : Wire, i ∉ ends l1.gates ∧ i ∉ ends l2.gates := by
      apply Classical.byContradiction
      intro hno
      have hsub : wires ⊆ ends l1.gates ++ ends l2.gates := by
        intro x _
        by_cases hx1 : x ∈ ends l1.gates
        · exact List.mem_append_left _ hx1
        · have hx2 : x ∈ ends l2.gates := Classical.byContradiction (fun hx2 => hno ⟨x, hx1, hx2⟩)
          exact List.mem_append_right _ hx2
      have hlen_w : wires.length ≤ (ends l1.gates ++ ends l2.gates).length :=
        (List.nodup_finRange 23).length_le_of_subset hsub
      have he1 : (ends l1.gates).length = 2 * w1 := ends_len_loc l1.gates
      have he2 : (ends l2.gates).length = 2 * w2 := ends_len_loc l2.gates
      have h23 : wires.length = 23 := List.length_finRange
      rw [List.length_append, he1, he2, h23] at hlen_w
      omega
    obtain ⟨i, hi1, hi2⟩ := hex
    have h := from_idle12 i hi1 hi2
    exact ⟨h.1, h.2.1⟩
  exact ⟨hconn, hw23, hlate, hcond⟩

end Golay
