import Proof.GolayNetworkCapacity
import lower37.Model
import lower37.Certificate

/-! EXP-088. Order 26 is impossible in the minimum network, irrespective
of the cost or depth of the original circuit. We use the graph, route and
finite model theorems of Brett Kuprel (oqm-a50, f20f6764). All uses of
the encoding come from the diagram's own commutator law. -/

namespace Golay.NetworkCapacity
open Bound Bound.Short

variable {F : Family} {ψ : Wave}

/-- A code on 11 outputs with cost at most five would give one on ten
outputs with cost at most six by exposing one coordinate. -/
theorem medium_cut (h : Strong ψ F) (r : exactRay ψ) {s : Bits} {b : Nat}
    (e : Enc F s b) (lo : 8 ≤ bw s) (hi : bw s ≤ 11) : 6 ≤ b := by
  by_cases n : bw s ≤ 10
  · have := capacity h r e n
    omega
  obtain ⟨i,one⟩ : ∃ i, s i = true := by
    apply Classical.byContradiction
    intro none
    have eq : s = emptyW := by
      funext i
      cases v : s i with
      | false => rfl
      | true => exact False.elim (none ⟨i,v⟩)
    rw [eq,empty_count] at lo
    omega
  let t : Bits := fun j => if j = i then false else s j
  have offi : t i = false := by simp [t]
  have agree (j) (ne : j ≠ i) : s j = t j := by simp [t,ne]
  have size : bw s + (t i).toNat = bw t + (s i).toNat :=
    adjust (fun j => (s j).toNat) (fun j => (t j).toNat) i
      (fun j ne => congrArg Bool.toNat (agree j ne))
  rw [offi,one] at size
  have tg := capacity h r (e.shift i agree) (by simp at size; omega)
  simp [diff,offi,one] at tg size
  omega

/-- The unit-cut conditions depend only on the common family F. -/
theorem unit_graph (h : Strong ψ F) (r : exactRay ψ) {g : Net} {l : List V}
    (G : Field F g l) (one : ∀ e ∈ g, e.w ≤ 1) : UnitGraph g l := by
  refine ⟨G.nd,G.ends,G.wt,G.count,G.degrees,by have := G.cheap; omega,one,?_⟩
  intro f
  have le : inside g f ≤ touch g f := by
    apply sum_le
    intro a _
    cases f a.u <;> cases f a.v <;> simp
  have pick := Bound.Short.restrict h r G.rt G.le 1 one f
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a
    obtain ⟨s,w,e⟩ := (pick (min (touch g f) 6) (by omega) (by omega)).1
    rw [← w]
    exact terminal_cut h r e (by omega)
  · intro a z
    obtain ⟨s,w,e⟩ := (pick 7 a z).1
    by_cases k : Bound.cut g f ≤ 6
    · exact (seven_cut h r e w k).2
    omega
  · intro a z
    apply Nat.le_of_not_gt
    intro bad
    let u := max (inside g f) (Bound.cut g f + 2)
    have := (pick u (by unfold u; omega) (by unfold u; omega)).2
      (by unfold u; omega) (by unfold u; omega)
    omega
  · intro a z
    obtain ⟨s,w,e⟩ := (pick _ (Nat.le_refl _) le).1
    exact medium_cut h r e (by omega) (by omega)
  · intro a z
    obtain ⟨s,w,e⟩ := (pick 10 a z).1
    have := capacity h r e (by omega)
    omega

/-- The budget argument of Realized is purely combinatorial. In particular
a 49-site trivalent network has 85 bonds and hence has budget 36. -/
theorem impossible36 (h : Strong ψ F) (r : exactRay ψ) (v : Realized F 36) : False := by
  obtain ⟨g,q,w,frame,rigid,edgeCount⟩ := prepare_frame v h r
  have rt := Bound.Short.start q w.plain w.cutBound
  obtain ⟨core,C,R,T,m,edges⟩ := Bound.Short.reduce frame rigid rt
  obtain ⟨l,G⟩ := graph C R h r T
  have n : (wires.map q).length = 23 := by simp [wires]
  have wt : Bound.mass core = 23 := by
    rw [m,(no_marks w.plain (fun _ => false) 0).2.2.2,n]
  have sz : core.length = 39 := by omega
  have H : Field F core l :=
    ⟨G.nd,G.ends,T,C.maxW,wt,by have := sizes G; omega,
     fun x hx => .inl (G.deg3 x hx),density G wt sz⟩
  obtain ⟨_,_,expanded,unit⟩ := expand H
  obtain ⟨_,_,_,board⟩ := create (unit_graph h r expanded unit)
  exact Bound.Check.impossible _ (model board (coordinates board))

end Golay.NetworkCapacity

namespace Golay.Tensor
open NetworkCapacity

theorem Minimum.order26_impossible {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) {V D} (m : Minimum (finalRows c) V D) :
    V.length ≠ 26 + 23 := by
  intro eq
  exact impossible36 (strong c hc) v (realized hc v m (n := 36) (by omega))

theorem minimum_size {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) {V D} (m : Minimum (finalRows c) V D) :
    51 ≤ V.length := by
  obtain ⟨B,_,_,_,sz,ev,lo⟩ := minimum_core hc v m
  have := m.order26_impossible hc v
  omega

theorem obtained_ge28 {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) {B} {L : LabeledCore B} (o : Obtained (finalRows c) L) :
    28 ≤ B := by
  obtain ⟨_,_,m,sz,_⟩ := o
  have := minimum_size hc v m
  omega

end Golay.Tensor

namespace Golay
open Tensor

theorem circuit_minimum_ge37 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) : 37 ≤ totalCNOTs c := by
  obtain ⟨_,_,_,o,_,_,hi⟩ := circuit_to_minimum_core c hc v
  have := obtained_ge28 hc v o
  omega

theorem remaining_orders_42 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (hg : totalCNOTs c ≤ 42) :
    ∃ B, ∃ L : LabeledCore B, Reduced L ∧ Obtained (finalRows c) L ∧
      B ∈ [28,30,32,34,36,38] := by
  obtain ⟨B,L,h,p,l⟩ := reduced_orders_42 c hc v hg
  have := obtained_ge28 hc v p
  exact ⟨B,L,h,p,(List.mem_cons.mp l).resolve_left (by omega)⟩

theorem order28_of_budget37 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (hg : totalCNOTs c ≤ 37) :
    ∃ L : LabeledCore 28, Reduced L ∧ Obtained (finalRows c) L := by
  obtain ⟨B,L,h,p,_,_,hi⟩ := circuit_to_minimum_core c hc v
  have := obtained_ge28 hc v p
  have he : B = 28 := by omega
  subst B
  exact ⟨L,h,p⟩

end Golay
