import Proof.GolayOmission

/-! EXP-088. A distance-only proof of the lower half of the rank table.
The two lists are the two shortened spaces, translated by their elements.
Their sizes are the two rank-nullity identities for one column rank. -/
namespace Phase2M.Omission
open Golay Bound Bound.Short

structure Shortening (s : Bits) (K : List Bits) : Prop where
  supported : ∀ x ∈ K, ∀ i, s i = false → x i = false
  translate : ∀ x ∈ K, (K.map (bx x)).Perm K

theorem Shortening.column {s K} (h : Shortening s K) (i : Wire) :
    2 * sum K (fun x => (x i).toNat) ≤ K.length * (s i).toNat := by
  by_cases active : ∃ x ∈ K, x i = true
  · obtain ⟨x,hx,xi⟩ := active
    have si : s i = true := by
      cases e : s i
      · have := h.supported x hx i e
        simp [xi] at this
      · rfl
    have perm : sum K (fun y => ((bx x) y i).toNat) = sum K (fun y => (y i).toNat) := by
      simpa only [sum,List.map_map,Function.comp_def] using
        sum_perm (h.translate x hx) (fun y => (y i).toNat)
    have count : sum K (fun y => ((bx x) y i).toNat + (y i).toNat) =
        sum K (fun _ => 1) := by
      apply sum_eq
      intro y _
      unfold bx
      rw [xi]
      cases y i <;> rfl
    rw [linear,perm,constant_sum] at count
    simp [si]
    omega
  · have z : sum K (fun x => (x i).toNat) = 0 := by
      rw [← sum0 K]
      apply sum_eq
      intro x hx
      cases e : x i
      · rfl
      · exact False.elim (active ⟨x,hx,e⟩)
    simp [z]

private theorem interchange (K : List Bits) :
    sum wires (fun i => sum K (fun x => (x i).toNat)) = sum K bw := by
  induction K with
  | nil => exact sum0 wires
  | cons x t ih =>
    simp only [sum_cons,linear,ih]
    rfl

theorem short_bound {s t d} (h : Shortening s (emptyW::t))
    (dist : ∀ x ∈ t, d ≤ bw x) :
    2 * (d * t.length) ≤ (t.length+1) * bw s := by
  have upper := sum_le (l:=wires) (fun i _ => h.column i)
  rw [factor,interchange,sum_cons,empty_count,factor,List.length_cons] at upper
  have lower := sum_le (l:=t) (f:=fun _ => d) dist
  rw [constant_sum] at lower
  change 2 * (0 + sum t bw) ≤ (t.length+1) * bw s at upper
  omega

def rankFloor (n : Nat) : Nat :=
  if n ≤ 6 then n else if n ≤ 10 then n-1 else if n ≤ 11 then 9
  else if n ≤ 15 then 10 else 11

theorem rank_floor (s : Bits) (r : Nat) (a b : List Bits)
    (c : Shortening s (emptyW::a)) (d : Shortening (fun i => !(s i)) (emptyW::b))
    (wc : ∀ x ∈ a, x ≠ emptyW ∧ ∃ z, ConstCheck x z)
    (wd : ∀ x ∈ b, x ≠ emptyW ∧ dual x)
    (rc : a.length+1 = 2^(bw s - r)) (rd : b.length+1 = 2^(11-r)) :
    rankFloor (bw s) ≤ r := by
  have hc := short_bound (d:=7) c (by
    intro x hx
    obtain ⟨ne,z,hz⟩ := wc x hx
    exact (minimal_word x z hz).resolve_left ne)
  have hd := short_bound (d:=8) d (by
    intro x hx
    obtain ⟨ne,hz⟩ := wd x hx
    exact (minimal_zero x hz).resolve_left ne)
  have len : bw s + bw (fun i => !(s i)) = 23 := by
    change sum wires (fun i => (s i).toNat) + sum wires (fun i => (!s i).toNat) = 23
    rw [← linear,← show sum wires (fun _ => 1) = 23 by rw [constant_sum,wires,List.length_finRange]]
    apply sum_eq
    intro i _
    cases s i <;> rfl
  have bound (k m : Nat) (h : k ≤ m) := Nat.pow_le_pow_right (n:=2) (by decide) h
  apply Nat.le_of_not_gt
  intro bad
  unfold rankFloor at bad
  split at bad
  · have := bound 1 (bw s-r) (by omega)
    have := Nat.mul_le_mul_left (a.length+1) (show bw s ≤ 6 by omega)
    omega
  split at bad
  · have := bound 2 (bw s-r) (by omega)
    have := Nat.mul_le_mul_left (a.length+1) (show bw s ≤ 10 by omega)
    omega
  split at bad
  · have := bound 3 (11-r) (by omega)
    have := Nat.mul_le_mul_left (b.length+1) (show bw (fun i => !(s i)) ≤ 12 by omega)
    omega
  split at bad
  · have := bound 2 (11-r) (by omega)
    have := Nat.mul_le_mul_left (b.length+1) (show bw (fun i => !(s i)) ≤ 11 by omega)
    omega
  · have := bound 1 (11-r) (by omega)
    have := Nat.mul_le_mul_left (b.length+1) (show bw (fun i => !(s i)) ≤ 7 by omega)
    omega

/-- The exact inequality used by the circuit replay. Its hypotheses
spell out the rank and cut interface still to be linked to Routes. -/
theorem interval_cap {α : Type} {D C : Space α} {d c : List α → Nat}
    (hd : Projection D d) (hc : Projection C c) (nested : ∀ x, D x → C x)
    (u i outside : List α) (z : Nat) (dualRank : c i + 11 = i.length + d outside)
    (size : outside.length + i.length = 23)
    (floor : ∀ j, rankFloor j.length ≤ d j)
    (allCuts : ∀ s : List α, s.Sublist u →
        d (s ++ i) + c (s ++ i) ≤ (s ++ i).length + (u.length + z)) :
    rankFloor (i.length + u.length) + rankFloor (23-i.length) ≤ 11 + u.length + z := by
  have q := (capacity_iff hd hc nested u i outside (u.length+z) dualRank).mp allCuts
  have a := floor (u ++ i)
  rw [List.length_append,Nat.add_comm] at a
  have b := floor outside
  rw [show 23-i.length = outside.length by omega]
  omega

end Phase2M.Omission
