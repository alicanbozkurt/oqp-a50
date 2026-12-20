import Proof.GolayPairRelabel
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! Contracting the canonical pairs of tags. Each edge has two directed
incidences, even when the two ends are in the same block. -/
theorem all_unit : ones paired = paired := by
  apply List.filter_eq_self.mpr
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem ends_tags : ends paired = tags := by decide +kernel

theorem pop_selected {w : Block} (nd : w.Nodup) (sub : w ⊆ tags) :
    pop (sel w) = w.length := by
  have p : (tags.filter (sel w)).Perm w := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) nd).mpr
    intro x
    simp only [List.mem_filter,sel,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [← p.length_eq]
  suffices ∀ s : Block, (sum s fun i => (sel w i).toNat) = (s.filter (sel w)).length from this tags
  intro s
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [sum_cons,ih,List.filter_cons]
    cases sel w i <;> simp [Nat.add_comm]

theorem paired_internal {w : Block} (nd : w.Nodup) :
    link paired w w = 2 * pairs (sel w) := by
  rw [link,all_unit,← (statistics (sel w)).1,inside,← factor]
  apply sum_eq
  intro e he
  have a : e.w = 1 := by obtain ⟨i,_,rfl⟩ := List.mem_map.mp he; rfl
  simp only [hits,select_sum w nd,a]
  cases sel w e.u <;> cases sel w e.v <;> rfl

theorem paired_degree {w : Block} (sub : w ⊆ tags) : link paired w tags = w.length := by
  have hd : sum w (deg paired) = w.length := by
    rw [← Nat.one_mul w.length,← constant_sum]
    apply sum_eq
    intro i hi
    rw [← ends_count,ends_tags,(show tags.Nodup from List.nodup_range).count,ite_eq_left (sub hi)]
  rw [← hd,link,all_unit]
  have z (v) (h : v ∈ tags) : hits tags v = 1 := by
    simp [hits,select_sum tags List.nodup_range,sel,h]
  suffices ∀ a : Net, a ⊆ paired →
      sum a (fun e => hits w e.u * hits tags e.v + hits w e.v * hits tags e.u) = sum w (deg a)
    from this _ (fun _ h => h)
  intro a ha
  induction a with
  | nil => exact (sum0 w).symm
  | cons e a ih =>
    have t := ha List.mem_cons_self
    have u : e.u ∈ tags := by rw [← ends_tags]; exact List.mem_append_left _ (List.mem_map_of_mem t)
    have v : e.v ∈ tags := by rw [← ends_tags]; exact List.mem_append_right _ (List.mem_map_of_mem t)
    have step : deg (e::a) = fun i => hit i e.u + hit i e.v + deg a i := funext (deg_cons _ _)
    rw [sum_cons,z _ v,z _ u,step,linear w,linear w,ih
      (fun _ h => ha (List.mem_cons_of_mem _ h)),Nat.mul_one,Nat.mul_one]; rfl

theorem flip_join (bs t : List Block) (h : bs.flatten.Nodup) :
    sel bs.flatten ∈ flips (bs ++ t) := by
  induction bs with
  | nil =>
    have f : sel [] = off := by funext x; simp [sel,off]
    rw [List.flatten_nil,List.nil_append,f]
    clear h
    induction t with
    | nil => simp [flips]
    | cons a t ih => exact (flip_step _ _ _).mpr (.inl ih)
  | cons a s ih =>
    rw [List.flatten_cons] at h ⊢
    obtain ⟨_,nd,ds⟩ := List.nodup_append.mp h
    refine (flip_step _ _ _).mpr (.inr ⟨_,ih nd,?_⟩)
    funext i
    by_cases x : i ∈ a
    · have no : i ∉ s.flatten := fun k => ds i x i k rfl
      simp only [add,sel,List.mem_append,x,no]; decide
    simp [add,sel,x]

end Phase2M.Coverage
