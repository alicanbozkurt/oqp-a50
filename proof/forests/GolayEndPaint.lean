import Proof.GolayLimbLabels
namespace Phase2M.Coverage
variable {goal credit : Nat}
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission
variable {g : Net} {l : Block} {s m : List Nat} {k : Nat}

/-! A painted bag in a zero-edge cut lifts to exactly its tagged ends. -/
def Painted (g : Net) (k : Nat) (x : Paint) :=
  ∃ f, cut (zeros g) f ≤ k ∧ ∀ i ∈ tags, x i = f (source (ones g) i)

theorem lift_paint (d : Board goal credit g l) (nd : s.Nodup) (sub : s ⊆ tags)
    (p : Shown g k fun j => (s.map (source (ones g))).count j) : Painted g k (sel s) := by
  obtain ⟨f,b,h⟩ := p
  let r := source (ones g)
  let q := tags.filter (f ∘ r)
  have eq : (s.map r).Perm (q.map r) := by
    apply List.perm_iff_count.mpr
    intro i
    unfold q
    rw [← List.filter_map]
    change (s.map (source (ones g))).count i =
      ((tags.map (source (ones g))).filter f).count i
    dsimp only at h
    rw [h,tags_map d]
    by_cases x : f i = true
    · rw [List.count_filter x,ends_count,ite_eq_left x]
    rw [ite_eq_right x,eq_comm,List.count_eq_zero]
    simp [x]
  have subset : s ⊆ q := by
    intro i hi
    have m := eq.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩ : r i ∈ s.map r)
    obtain ⟨j,hj,e⟩ := List.mem_map.mp m
    exact List.mem_filter.mpr ⟨sub hi,by
      change f (r i) = true
      rw [← e]
      exact (List.mem_filter.mp hj).2⟩
  have len : s.length = q.length := by simpa using eq.length_eq
  refine ⟨f,b,fun i hi => ?_⟩
  by_cases x : i ∈ s
  · have hq := (List.mem_filter.mp (subset x)).2
    unfold sel
    rw [decide_eq_true x]
    exact hq.symm
  have z : f (r i) ≠ true := by
    intro a
    have dn := List.nodup_cons.mpr ⟨x,nd⟩
    have c : i::s ⊆ q := List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨hi,a⟩,subset⟩
    have := dn.length_le_of_subset c
    rw [List.length_cons,len] at this
    omega
  change sel s i = f (r i)
  simp [sel,x,Bool.eq_false_iff.mpr z]

theorem slice {α : Type} (f : α → List Nat) {u : α} {us : List α} (h : u ∈ us) :
    (f u).Sublist (us.flatMap f) := by
  induction us with
  | nil => simp at h
  | cons a t ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl|k
    · exact List.sublist_append_left _ _
    exact (ih k).trans (List.sublist_append_right _ _)

def Limb.forks : Limb → List (List Nat)
  | .tip _ => []
  | .fork a b => (a.tips ++ b.tips) :: (a.forks ++ b.forks)

theorem rename_tips (r : Nat → Nat) (a : Limb) :
    (a.tips.map r) = (a.rename r).tips := by
  induction a <;> simp_all [Limb.tips,Limb.rename]

theorem rename_army (r : Nat → Nat) (a : List Limb) :
    (army a).map r = army (a.map (Limb.rename r)) := by
  simp [army,List.map_flatMap,List.flatMap_map,rename_tips]

theorem fork_paint (d : Board goal credit g l) {a : Limb} (h : LegalArm g (a.rename (source (ones g))))
    (nd : a.tips.Nodup) (sub : a.tips ⊆ tags) (m : s ∈ a.forks) : Painted g 1 (sel s) := by
  induction a with
  | tip i => simp [Limb.forks] at m
  | fork a b ha hb =>
    rw [Limb.rename] at h
    cases h with
    | fork x y e =>
      rw [Limb.forks,List.mem_cons,List.mem_append] at m
      rcases m with rfl|u|v
      · apply lift_paint d nd sub
        change Shown g 1 fun j => ((Limb.fork a b).tips.map _).count j
        simp only [rename_tips,counts,Limb.rename]
        exact e
      · exact ha x (List.nodup_append.mp nd).1 (fun _ hi => sub (List.mem_append_left _ hi)) u
      exact hb y (List.nodup_append.mp nd).2.1 (fun _ hi => sub (List.mem_append_right _ hi)) v

theorem root_paint (d : Board goal credit g l) {a : List Limb}
    (h : Root g (a.map (Limb.rename (source (ones g)))))
    (nd : (army a).Nodup) (sub : army a ⊆ tags) :
    Painted g 0 (sel (army a)) ∧ ∀ t ∈ a.flatMap Limb.forks, Painted g 1 (sel t) := by
  constructor
  · apply lift_paint d nd sub
    simp only [rename_army,army_count]
    exact h.whole
  intro t ht
  obtain ⟨u,e,m⟩ := List.mem_flatMap.mp ht
  have sub' := slice Limb.tips e
  exact fork_paint d (h.arms _ (List.mem_map.mpr ⟨u,e,rfl⟩)) (sub'.nodup nd)
    (fun _ hi => sub (sub'.subset hi)) m

end Phase2M.Coverage
