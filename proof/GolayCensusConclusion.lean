import Proof.GolayTraceIndex
import Proof.GolayCensusReduction
import Proof.GolayFiniteDecision

/-! EXP-088. The second list contains a proof of exclusion for every entry.
Check the complete ordered lists, including repetitions, before using it. -/

namespace Phase2M.Coverage

set_option maxRecDepth 200000 in
set_option maxHeartbeats 300000000 in
theorem Packed.discharge_order : Packed.remaining = Packed.discharged := by
  apply eq_of_beq
  decide +kernel

theorem Packed.remaining_excluded : Packed.Excluded Packed.remaining := by
  rw [Packed.discharge_order]
  exact Packed.discharged_ok

theorem search9_17_eq_false : searchAt 9 17 = false :=
  Packed.final_step Packed.remaining_excluded

end Phase2M.Coverage

namespace Golay
open Phase2M.Coverage

/-- Direct physical route. No assumption about a minimum tensor diagram. -/
theorem circuit_ge38 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) : 38 ≤ totalCNOTs c :=
  ge38_of_check search9_17_eq_false c hc v

namespace Tensor
open NetworkCapacity

theorem order28_excluded {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) {L : LabeledCore 28} : ¬ Obtained (finalRows c) L :=
  order28_of_check search9_17_eq_false hc v

theorem Minimum.order28_impossible {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) {V D} (m : Minimum (finalRows c) V D) :
    V.length ≠ 28 + 23 := by
  intro eq
  have h := general_branch (n := 37) (by decide) (strong c hc) v
    (realized hc v m (by omega))
  exact Bool.noConfusion (search9_17_eq_false.symm.trans h)

theorem minimum_size53 {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) {V D} (m : Minimum (finalRows c) V D) :
    53 ≤ V.length := by
  obtain ⟨B,_,_,_,sz,ev,_⟩ := minimum_core hc v m
  have := minimum_size hc v m
  have := m.order28_impossible hc v
  omega

theorem obtained_ge30 {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) {B} {L : LabeledCore B} (o : Obtained (finalRows c) L) :
    30 ≤ B := by
  obtain ⟨_,_,m,sz,_⟩ := o
  have := minimum_size53 hc v m
  omega

open Cut Cut.Site

/-- An arbitrary exact signed network, subject to the same slot limits. -/
theorem signed_network_size53 {V : List Nat} {D : Diagram} (nd : V.Nodup)
    (fit : ∀ a, load D a ≤ slots V wires a) (sig : ExactNetwork D) :
    53 ≤ V.length := by
  obtain ⟨E,h,same⟩ := label_network A50.Five.matching A50.Five.correct sig
  have counts (L : Diagram) (a) : load L a = weight (trace L) a := by
    simp [load,weight,trace,Function.comp_def]
  have fits (a) : load E a ≤ slots V wires a := by
    rw [counts,same,← counts]
    exact fit a
  have r : Realizes (finalRows A50.Five.circuit) V E := ⟨nd, fits, h⟩
  obtain ⟨_,_,m⟩ := minimize r
  exact Nat.le_trans (minimum_size53 A50.Five.matching A50.Five.correct m) (m.least _ _ r)

theorem SignedMinimum.at_least_53 {V D} (s : SignedMinimum V D) : 53 ≤ V.length :=
  signed_network_size53 s.nodes_distinct (fun a => Nat.le_of_eq (s.fits a)) s.diagram

end Tensor

open Tensor

/-- Second route via the minimum network, using the same finite obstruction. -/
theorem circuit_minimum_ge38 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) : 38 ≤ totalCNOTs c := by
  obtain ⟨_,_,_,o,_,_,hi⟩ := circuit_to_minimum_core c hc v
  have := obtained_ge30 hc v o
  omega

theorem remaining_orders_after28 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (hg : totalCNOTs c ≤ 42) :
    ∃ B, ∃ L : LabeledCore B, Reduced L ∧ Obtained (finalRows c) L ∧
      B ∈ [30,32,34,36,38] := by
  obtain ⟨B,L,h,p,l⟩ := remaining_orders_42 c hc v hg
  have := obtained_ge30 hc v p
  exact ⟨B,L,h,p,(List.mem_cons.mp l).resolve_left (by omega)⟩

theorem order30_of_budget38 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (hg : totalCNOTs c ≤ 38) :
    ∃ L : LabeledCore 30, Reduced L ∧ Obtained (finalRows c) L := by
  obtain ⟨B,L,h,p,_,_,hi⟩ := circuit_to_minimum_core c hc v
  have := obtained_ge30 hc v p
  have he : B = 30 := by omega
  subst B
  exact ⟨L,h,p⟩

end Golay

namespace Phase2M
open Golay Coverage

theorem closed_37 : ¬ A50.Search 37 37 := direct_38.mpr circuit_ge38

theorem both_routes38 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (hg : totalCNOTs c ≤ 38) :
    totalCNOTs c = 38 ∧ searchAt 8 27 = true ∧
    ∃ L : LabeledCore 30, Tensor.Reduced L ∧ Tensor.Obtained (Tensor.finalRows c) L := by
  have h := Nat.le_antisymm hg (circuit_ge38 c hc v)
  exact ⟨h, direct_case38 hc v h, order30_of_budget38 c hc v hg⟩

theorem record_range {d b} (up : b ≤ 46) (h : A50.Search d b) :
    ∃ n, 38 ≤ n ∧ n ≤ b ∧ possible n = true := by
  obtain ⟨c,_,cost,hc,v⟩ := (A50.finite_search d b).mpr h
  exact ⟨_,circuit_ge38 c hc v,cost,circuit_branch hc v (Nat.le_trans cost up)⟩

end Phase2M
