import Proof.GolayPairedCounts
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! The residual always occupies one slot, even in the nine-group case.
The vertex order is chosen once, before any test of a descendant cut. -/

abbrev slots10 := Bound.Check.ten
abbrev Entries := Nat → Nat → Nat
def mult (u : Short.Slots) (i j : Nat) := link paired (u i) (u j)
def sizes (u : Short.Slots) (i : Nat) := (u i).length
def volume (d : Nat → Nat) (s : List Nat) := sum s d
def edges2 (a : Entries) (s : List Nat) := sum s (fun i => sum s (a i))
def InBoard (s : List Nat) := s.Nodup ∧ ∀ i ∈ s, i < 10

structure Census (d : Nat → Nat) (a : Entries) : Prop where
  sorted : ∀ i j, i ≤ j → j < 10 → d i ≤ d j
  ties : ∀ i j k, i < j → j < k → k < 10 → d j = d k →
    (∀ l, l < i → a l j = a l k) → a i k ≤ a i j
  symm : ∀ i j, a i j = a j i
  even : ∀ i, i < 10 → ∃ l, a i i = 2*l
  row : ∀ i, i < 10 → sum slots10 (a i) = d i
  cut : ∀ s, InBoard s → edges2 a s ≤ 2 * limit 0 (volume d s)

structure Layout (rs : Grove) (m : Block) (u : Short.Slots) : Prop where
  perm : (slots10.map u).Perm (blocks rs m)
  cover : (collect u slots10).Perm tags
  ok : Census (sizes u) (mult u)

theorem gather_flip {u : Short.Slots} {s : List Nat} (h : (collect u slots10).Nodup)
    (v : InBoard s) : sel (collect u s) ∈ flips (slots10.map u) := by
  let f := fun i => decide (i ∈ s)
  have p : (slots10.filter f).Perm s := by
    apply (List.perm_ext_iff_of_nodup ((show slots10.Nodup by decide).filter _) v.1).mpr
    intro i
    simp only [List.mem_filter,f,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨inTen (v.2 _ h),h⟩⟩
  have q := (p.symm.append_right _).trans (List.filter_append_perm f slots10)
  have r := q.map u
  rw [List.map_append] at r
  exact flip_transport _ _ (r.map sel) _ (flip_join _ _ (nodup_collect h v.1 v.2))

theorem mass_collect (u : Short.Slots) (s : List Nat) : (collect u s).length = volume (sizes u) s := by
  simp [collect,List.length_flatten,volume,sum,Function.comp_def]
  rfl

theorem mult_collect (u : Short.Slots) (s : List Nat) :
    link paired (collect u s) (collect u s) = edges2 (mult u) s := by
  rw [link_collect]
  exact sum_eq fun _ _ => collect_link _ _ _ _

theorem ordered_layout {rs : Grove} {m : Block} (a : accept rs m = true) :
    ∃ u, Layout rs m u := by
  simp only [accept,acceptAt,Bool.and_eq_true_iff,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨n,p⟩,_⟩,_⟩,test⟩ := a
  obtain ⟨t,pt,ord⟩ := arrange paired List.length (blocks rs m)
  have k : t.length = 10 := by simp [pt.length_eq,blocks,n]
  let u := atB t
  have e : slots10.map u = t := by
    have eq := at_range t
    rw [k] at eq
    exact eq
  have group : (slots10.map u).Perm (blocks rs m) := by rw [e]; exact pt
  have all : (collect u slots10).Perm tags := by
    refine group.flatten.trans ?_
    rw [blocks,List.flatten_cons,← List.flatMap_def]
    exact List.perm_append_comm.trans p
  have nd := all.nodup_iff.mpr (show tags.Nodup from List.nodup_range)
  have one (i) (hi : i < 10) : (u i).Nodup := by
    simpa [collect] using nodup_collect (s:=[i]) nd (by simp) (by simp [hi])
  refine ⟨u,group,all,fun i j h hj => ord.sorted i j h (by omega),
    fun i j l h f g => ord.ties i j l h f (by omega),fun i j => links _ _ _,?_,?_,?_⟩
  · intro i hi
    exact ⟨_,paired_internal (one i hi)⟩
  · intro i hi
    have sub : u i ⊆ tags := fun _ hx => all.subset (in_collect (inTen hi) hx)
    change sum slots10 (fun j => link paired (u i) (u j)) = (u i).length
    rw [← collect_link paired (u i) u slots10,links,link_perm _ _ all,links,paired_degree sub]
  intro s v
  have z := flip_transport _ _ (group.map sel) _ (gather_flip nd v)
  have j := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp test _ z)).1
  have ns := nodup_collect nd v.1 v.2
  have sub : collect u s ⊆ tags := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact all.subset (in_collect (inTen (v.2 i hi)) hx)
  have r := (allowed_iff _ _ (by decide : 0 ≤ 3)).mp j
  rw [pop_selected ns sub,mass_collect] at r
  rw [← mult_collect,paired_internal ns]
  exact Nat.mul_le_mul_left 2 r

end Phase2M.Coverage
