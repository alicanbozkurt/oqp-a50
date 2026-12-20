import Proof.GolayCutCube
namespace Phase2M.Coverage
variable {goal credit : Nat}
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! Finite acceptance conditions. A zero-length residual is harmless. -/
abbrev Grove := List (List Limb)
def shape (s : List Limb) :=
  (s.length = 3 ∨ (s.length = 2 ∧ leaves s = 2)) ∧ Centered s

instance (s : List Limb) : Decidable (shape s) := by
  unfold shape Centered
  infer_instance

def acceptAt (goal credit : Nat) (rs : Grove) (m : Block) : Bool :=
  decide (rs.length = goal) && decide ((parade rs ++ m).Perm tags) &&
  decide (sum rs costOf ≤ credit) && rs.all (fun a => decide (shape a)) &&
  cube (flips (blocks rs m)) (moves rs)

abbrev accept := acceptAt 9 17

theorem rename_size (r : Nat → Nat) (a : Limb) : (a.rename r).size = a.size := by
  induction a <;> simp_all [Limb.size,Limb.rename]

theorem rename_leaves (r : Nat → Nat) (a : List Limb) :
    leaves (a.map (Limb.rename r)) = leaves a := by
  simp [leaves,sum,Function.comp_def,rename_size]

theorem rename_cost (r : Nat → Nat) (a : Grove) :
    sum (a.map (List.map (Limb.rename r))) costOf = sum a costOf := by
  simp [sum,Function.comp_def,costOf,rename_leaves]
  rfl

theorem diagram_model {g : Net} {l : Block} (d : Board goal credit g l) :
    ∃ rs m, acceptAt goal credit rs m = true := by
  obtain ⟨u,rem,h⟩ := extract d
  obtain ⟨t,m,p,rfl,c⟩ := label_all d h
  have k := h.charge
  rw [rename_cost] at k
  refine ⟨t,m,?_⟩
  simp only [acceptAt,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨by simpa using h.count,p⟩,k⟩,?_⟩,cube_of_forest d p h c⟩
  intro a ha
  obtain ⟨q,b⟩ := h.rooted _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  constructor
  · simpa only [List.length_map,rename_leaves] using q.count
  intro x hx
  simpa only [rename_size,rename_leaves] using b _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem physical_model (c : Circuit) (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) (b : totalCNOTs c ≤ 37) : ∃ rs m, accept rs m = true := by
  obtain ⟨_,_,h⟩ := of_circuit c hc v b
  exact diagram_model h

theorem minimum_model {c : Circuit} (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) {L : LabeledCore 28} (o : Tensor.Obtained (Tensor.finalRows c) L) :
    ∃ rs m, accept rs m = true := by
  obtain ⟨_,_,h⟩ := of_minimum hc v o
  exact diagram_model h

theorem signed_model {V D} (a : Tensor.SignedMinimum V D) (k : V.length = 51) :
    ∃ rs m, accept rs m = true := by
  obtain ⟨_,_,h⟩ := of_signed a k
  exact diagram_model h

end Phase2M.Coverage
