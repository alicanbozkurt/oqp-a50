import Proof.GolayComponents

/-! EXP-088. Saturation at the old frontier and a necessary condition
on every bond of the physical commutator network. -/
namespace Golay.Tensor
open Cut Cut.Site

variable {c : Circuit} {V : List Nat} {D : Diagram}

theorem Realizes.size_bound (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    (r : Realizes (finalRows c) V D) : 51 ≤ V.length := by
  obtain ⟨_,_,m⟩ := minimize r
  exact Nat.le_trans (minimum_size hc v m) (m.least _ _ r)

theorem Realizes.saturated (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    (r : Realizes (finalRows c) V D) (sz : V.length ≤ 51) :
    Minimum (finalRows c) V D :=
  ⟨r,fun _ _ e => Nat.le_trans sz (e.size_bound hc v)⟩

theorem Minimum.no_silent_bond (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    (m : Minimum (finalRows c) V D) (e : Bond) (he : e ∈ D) :
    ∃ p q, form e.leg p q = true := by
  obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp he
  rcases e with ⟨a,b,k⟩
  apply Classical.byContradiction
  intro bad
  have silent (p q) : form k p q = false :=
    Bool.eq_false_iff.mpr (fun h => bad ⟨p,q,h⟩)
  have reduced : Minimum (finalRows c) V (L ++ R) := by
    refine ⟨⟨m.nd,?_,?_⟩,m.least⟩
    · intro t
      have h := m.budget t
      rw [load_append,load_cons] at h
      rw [load_append]
      omega
    · intro f p q
      rw [← m.law,flux_append,flux_append,flux_cons,silent]
      simp
  have eq : load (L ++ (⟨a,b,k⟩::R)) (fun z => hit z a) =
      load (L ++ R) (fun z => hit z a) := by
    cases a with
    | node u => rw [m.cubic,reduced.cubic]
    | leaf i => rw [m.terminals hc v,reduced.terminals hc v]
  rw [load_append,load_cons,load_append] at eq
  simp [hit] at eq

theorem physical37_no_silent_bond (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    (b : totalCNOTs c ≤ 37) :
    ∃ W E, Realizes (finalRows c) W E ∧ W.length + 23 = 2 * totalCNOTs c ∧
      W.length = 51 ∧ ∀ e ∈ E, ∃ p q, form e.leg p q = true := by
  obtain ⟨W,E,r,sz⟩ := circuit_network c hc v
  have n := r.size_bound hc v
  exact ⟨W,E,r,sz,by omega,(r.saturated hc v (by omega)).no_silent_bond hc v⟩

end Golay.Tensor
