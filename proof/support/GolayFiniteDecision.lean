import Proof.GolayOrder26
import A50

/-! EXP-088. Signed, topology-independent form of the obstruction and
finite decision problems. Kuprel's five-layer preparation supplies the
exact target rows for a diagram without a circuit as input. -/
namespace Golay.Tensor
open Cut Cut.Site

private def incidences (D : Diagram) : List Site := D.map Bond.a ++ D.map Bond.b
private def places (V : List Nat) : List Site :=
  let xs := V.map Site.node
  xs ++ xs ++ xs ++ wires.map Site.leaf

private theorem count_sum (D : Diagram) (a : Site → Nat) :
    ((incidences D).map a).sum = load D a := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    simp only [incidences,List.map_cons,List.map_append,List.sum_append,List.sum_cons,
      load] at ih ⊢
    omega

private theorem place_sum (V : List Nat) (a : Site → Nat) :
    ((places V).map a).sum = slots V wires a := by
  simp only [places,slots,List.map_append,List.map_map,List.sum_append,Function.comp_def]
  omega

theorem SignedMinimum.fits {V D} (h : SignedMinimum V D) (a : Site → Nat) :
    load D a = slots V wires a := by
  have perm : (incidences D).Perm (places V) := by
    apply List.perm_iff_count.mpr
    intro z
    rw [← sum_hit,← sum_hit,count_sum,place_sum]
    cases z with
    | node v => rw [h.trivalent,slot_node]
    | leaf i =>
      rw [h.outputs,slot_leaf,wires,count_one (List.nodup_finRange 23) (List.mem_finRange i)]
  rw [← count_sum,← place_sum]
  exact Bound.sum_perm perm a

/-- An exact signed diagram with at most three slots per internal site
and at most one per output requires at least 51 internal sites. -/
theorem signed_network_size {V : List Nat} {D : Diagram} (nd : V.Nodup)
    (fit : ∀ a, load D a ≤ slots V wires a) (sig : ExactNetwork D) :
    51 ≤ V.length := by
  obtain ⟨E,h,same⟩ := label_network A50.Five.matching A50.Five.correct sig
  have counts (L : Diagram) (a) : load L a = weight (trace L) a := by
    simp [load,weight,trace,Function.comp_def]
  have fits (a) : load E a ≤ slots V wires a := by
    rw [counts,same,← counts]
    exact fit a
  have r : Realizes (finalRows A50.Five.circuit) V E := ⟨nd, fits, h⟩
  obtain ⟨_,_,m⟩ := minimize r
  exact Nat.le_trans (minimum_size A50.Five.matching A50.Five.correct m) (m.least _ _ r)

theorem SignedMinimum.at_least_51 {V D} (s : SignedMinimum V D) : 51 ≤ V.length :=
  signed_network_size s.nodes_distinct (fun a => Nat.le_of_eq (s.fits a)) s.diagram

end Golay.Tensor

namespace Phase2M
open Golay A50

theorem finite_any (b : Nat) :
    (∃ d, Achievable d b) ↔ Search b b := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨x,t,sz,r⟩ := (finite_search d b).mp h
    exact ⟨x,t,by omega,r⟩
  · exact fun h => ⟨b,(finite_search b b).mpr h⟩

theorem global_exclusion (b : Nat) :
    (¬ Search b b) ↔ ∀ c : Circuit, (∀ l ∈ c.layers, l.valid) → exactRay (output c) →
      b + 1 ≤ totalCNOTs c := by
  rw [← finite_any]
  constructor
  · intro no c hc v
    apply Nat.le_of_not_gt
    intro bad
    exact no ⟨c.layers.length,c, Nat.le_refl _, Nat.le_of_lt_succ bad, hc, v⟩
  · rintro lower ⟨_,c,_,cost,hc,v⟩
    exact Nat.not_le_of_lt (lower c hc v) cost

theorem direct_38 :
    (¬ Search 37 37) ↔ ∀ c : Circuit, (∀ l ∈ c.layers, l.valid) → exactRay (output c) →
      38 ≤ (c.layers.map fun l => l.gates.length).sum := global_exclusion 37

theorem closed_36 : ¬ Search 36 36 :=
  (global_exclusion 36).mpr circuit_minimum_ge37

theorem order28_necessary (h : Search 37 37) :
    ∃ (c : Circuit) (L : LabeledCore 28), c.layers.length ≤ 37 ∧
    (∀ l ∈ c.layers, l.valid) ∧ exactRay (output c) ∧ totalCNOTs c = 37 ∧
    Tensor.Reduced L ∧ Tensor.Obtained (Tensor.finalRows c) L := by
  obtain ⟨c,d,b,hc,v⟩ := (finite_search 37 37).mpr h
  obtain ⟨L,r,o⟩ := order28_of_budget37 c hc v b
  exact ⟨c,L,d,hc,v,Nat.le_antisymm b (circuit_minimum_ge37 c hc v),r,o⟩

theorem stabilized_any {d : Nat} (h : 42 ≤ d) (b : Nat) :
    (∃ j, Achievable j b) ↔ Achievable d b := by
  constructor
  · rintro ⟨j,c,l,k,p⟩
    apply (stabilizes (d:=d) h).mpr
    apply (stabilizes (d:=max j 42) (by omega)).mp
    exact ⟨c,by omega,k,p⟩
  · exact fun a => ⟨d,a⟩

end Phase2M
