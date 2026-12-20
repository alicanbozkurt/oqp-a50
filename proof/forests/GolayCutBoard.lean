import Proof.GolayRouteColors
import Proof.GolaySaturation

/-! EXP-088. From the original circuit and signed diagrams to a graph
with a numerical inequality on every paint. No rank hypotheses remain. -/
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission Phase2M.Ports

def admissible (i m c : Nat) := rankFloor m + rankFloor (23-i) ≤ 11+c

structure Board (goal credit : Nat) (g : Net) (l : Block) : Prop where
  nd : l.Nodup
  ep : ∀ e ∈ g, e.u ∈ l ∧ e.v ∈ l
  degs : ∀ x ∈ l, deg g x = 3 ∨ (deg g x = 2 ∧ plainEnds g x = 0)
  unit : ∀ e ∈ g, e.w ≤ 1
  units : (ones g).length = 23
  balance : (zeros g).length + goal = l.length
  price : sum l (smallWeight g) ≤ credit
  interval : ∀ f, inside g f ≤ 11 → admissible (inside g f) (touch g f) (cut g f)

abbrev Diagram := Board 9 17

variable {g : Net} {l : Block} {F : Family} {ψ : Wave}

theorem route_to_rank (h : Strong ψ F) (r : exactRay ψ) (rt : Routes F g [])
    (w : ∀ e ∈ g, e.w ≤ 1) (f : Paint) (small : inside g f ≤ 11) :
    admissible (inside g f) (touch g f) (cut g f) := by
  obtain ⟨s,t,a,b,on,all⟩ := Colors.route_interval rt w f
  have le := on_bw on
  rw [a,b] at le
  have few := (Bound.Short.restrict h r rt (fun e m => Nat.le_trans (w e m) (by decide))
    1 w f _ le (Nat.le_refl _)).2
  unfold admissible
  rw [← a,← b]
  apply joint_floor h r on (by omega) _ all
  intro sz gap
  have := few (by omega) (by omega)
  omega

theorem of_routed (h : Strong ψ F) (r : exactRay ψ) (p : At28 F) :
    ∃ g l, Diagram g l := by
  obtain ⟨u,v,t,G,w,n,k,a,_,b⟩ := p
  exact ⟨u,v,G.distinct,G.endpoints,G.arity,w,a,by omega,b,route_to_rank h r G.allCuts w⟩

theorem of_circuit (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (r : exactRay (output c)) (cost : totalCNOTs c ≤ 37) : ∃ g l, Diagram g l := by
  obtain ⟨_,h,p⟩ := physical37 hc r cost
  exact of_routed h r p

theorem of_minimum {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid)
    (r : exactRay (output c)) {L : LabeledCore 28} (o : Tensor.Obtained (Tensor.finalRows c) L) :
    ∃ g l, Diagram g l :=
  of_routed (NetworkCapacity.strong c hc) r (minimum28 hc r o)

theorem of_signed {v D} (a : Tensor.SignedMinimum v D) (k : v.length = 51) :
    ∃ g l, Diagram g l := by
  have hc := A50.Five.matching
  have r := A50.Five.correct
  obtain ⟨E,h,same⟩ := Tensor.label_network hc r a.diagram
  have counts (L : Tensor.Diagram) (f) : Tensor.load L f = Cut.weight (Tensor.trace L) f := by
    simp [Tensor.load,Cut.weight,Tensor.trace,Function.comp_def]
  have fits (f) : Tensor.load E f ≤ Cut.slots v wires f := by
    rw [counts,same,← counts,a.fits]
    exact Nat.le_refl _
  have vE : Tensor.Realizes (Tensor.finalRows A50.Five.circuit) v E := ⟨a.nodes_distinct,fits,h⟩
  have strong := NetworkCapacity.strong A50.Five.circuit hc
  exact of_routed strong r (budget37_routed strong r
    (NetworkCapacity.realized hc r (vE.saturated hc r (by omega)) (by omega)))

end Phase2M.Coverage
