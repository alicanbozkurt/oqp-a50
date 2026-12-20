import Proof.GolayEndPaint
namespace Phase2M.Coverage
variable {goal credit : Nat}
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission
variable {g : Net} {l : Block} {s m : List Nat} {k : Nat}

/-! The numerical test has no reference to vertices, routes or a circuit. -/
def paired := (List.range 23).map (edgeAt id)
def Allowed (x : Paint) (z : Nat) := admissible (inside paired x) (touch paired x) (z + cut paired x)
instance (x : Paint) (z : Nat) : Decidable (Allowed x z) := by
  unfold Allowed admissible
  infer_instance

theorem sum_weight (d : Board goal credit g l) : sum g Edge.w = 23 := by
  rw [← sum_perm (zero_perm g),app]
  have a : sum (zeros g) Edge.w = 0 := by
    refine Eq.trans ?_ (sum0 (zeros g))
    exact sum_eq fun e he => by simpa using (List.mem_filter.mp he).2
  have b : sum (ones g) Edge.w = sum (ones g) (fun _ => 1) := by
    apply sum_eq
    intro e he
    obtain ⟨h,k⟩ := List.mem_filter.mp he
    have := d.unit _ h
    simp at k
    omega
  rw [a,b,constant_sum,d.units]

def inv (f : Paint) : Paint := fun i => !f i

theorem inv_sum (d : Board goal credit g l) (f : Paint) :
    inside g (inv f) + touch g f = 23 ∧ inside g f + touch g (inv f) = 23 ∧
    cut g (inv f) = cut g f := by
  rw [← sum_weight d]
  unfold inside touch cut inv
  rw [← linear,← linear]
  refine ⟨sum_eq ?_,sum_eq ?_,sum_eq ?_⟩ <;>
    intro e _ <;> cases f e.u <;> cases f e.v <;> simp [diff]

theorem all_paints (d : Board goal credit g l) (f : Paint) :
    admissible (inside g f) (touch g f) (cut g f) := by
  by_cases h : inside g f ≤ 11
  · exact d.interval f h
  have le : inside g f ≤ touch g f := by
    apply sum_le
    intro e _
    cases f e.u <;> cases f e.v <;> simp
  obtain ⟨u,v,w⟩ := inv_sum d f
  have good := d.interval (inv f) (by omega)
  unfold admissible at *
  rw [show touch g (inv f) = 23 - inside g f by omega,
    show 23 - inside g (inv f) = touch g f by omega,w,Nat.add_comm] at good
  exact good

theorem remove_zero (g : Net) (c : Edge → Nat) (h : ∀ e, e.w = 0 → c e = 0) :
    sum g c = sum (ones g) c := by
  have z : sum (zeros g) c = 0 := by
    refine Eq.trans ?_ (sum0 (zeros g))
    exact sum_eq fun e he => h e (by simpa using (List.mem_filter.mp he).2)
  rw [← sum_perm (zero_perm g),app,z,Nat.zero_add]

theorem translate (d : Board goal credit g l) (f x : Paint) (h : ∀ i ∈ tags, x i = f (source (ones g) i))
    (c : Edge → Paint → Nat)
    (locality : ∀ a b u v, a.w = b.w → u a.u = v b.u → u a.v = v b.v → c a u = c b v) :
    sum (ones g) (fun e => c e f) = sum paired (fun e => c e x) := by
  have t := unit_list d
  refine Eq.trans (congrArg (fun net => sum net (fun e => c e f)) t.symm) ?_
  unfold paired sum
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact locality _ _ _ _ rfl (h i (List.mem_range.mpr (by omega))).symm
    (h (23+i) (List.mem_range.mpr (by omega))).symm

theorem passed (d : Board goal credit g l) {x} (p : Painted g k x) : Allowed x k := by
  obtain ⟨f,b,h⟩ := p
  have a := translate d f x h (fun e u => if u e.u && u e.v then e.w else 0)
    (fun _ _ _ _ w r t => by rw [w,r,t])
  have c := translate d f x h (fun e u => if u e.u || u e.v then e.w else 0)
    (fun _ _ _ _ w r t => by rw [w,r,t])
  have t := translate d f x h (fun e u => diff (u e.u) (u e.v))
    (fun _ _ _ _ _ r t => by rw [r,t])
  have eq1 : inside g f = inside paired x := (remove_zero g _ (fun e w => by simp [w])).trans a
  have eq2 : touch g f = touch paired x := (remove_zero g _ (fun e w => by simp [w])).trans c
  have eq3 : cut g f = cut (zeros g) f + cut paired x := by
    unfold cut
    rw [← sum_perm (zero_perm g),app]
    exact congrArg _ t
  have q := all_paints d f
  rw [eq1,eq2,eq3] at q
  exact Nat.le_trans q (by omega : 11 + (cut (zeros g) f + cut paired x) ≤ 11 + (k + cut paired x))

end Phase2M.Coverage
