import Proof.GolayCensusOrder
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! The order of degrees used to branch on cells is forced by the
profile, independently of the admissible tie breaks between groups. -/

def profiles := nine.map (0 :: ·) ++ ten

theorem degrees_sorted {n lo rem b : Nat} {ds : List Nat} (h : ds ∈ degrees n lo rem b) :
    ds.Pairwise (· ≤ ·) ∧ ∀ i ∈ ds, lo ≤ i := by
  induction n generalizing ds lo rem b with
  | zero =>
    rw [degrees] at h
    split at h <;> simp_all
  | succ n ih =>
    rw [degrees] at h
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp h
    split at h
    · obtain ⟨a,k,rfl⟩ := List.mem_map.mp h
      obtain ⟨s,c⟩ := ih k
      obtain ⟨i,_,e⟩ := List.mem_range'.mp hd
      refine ⟨List.pairwise_cons.mpr ⟨c,s⟩,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with z|z
      · omega
      exact Nat.le_trans (by omega) (c j z)
    contradiction

theorem profile_sorted {ds : List Nat} (h : ds ∈ profiles) : ds.Pairwise (· ≤ ·) := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    exact List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _,(degrees_sorted hl).1⟩
  obtain ⟨i,_,w⟩ := List.mem_flatMap.mp h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp w
  exact List.pairwise_cons.mpr ⟨fun j hj => Nat.le_trans (Nat.le_max_left _ _) ((degrees_sorted hl).2 j hj),
    (degrees_sorted hl).1⟩

theorem census_sorted {d a} (c : Census d a) : (slots10.map d).Pairwise (· ≤ ·) := by
  change ((List.range 10).map d).Pairwise (· ≤ ·)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [List.getElem_map,List.getElem_range]
  exact c.sorted _ _ (Nat.le_of_lt lt) (by simpa using hj)

variable {rs : Grove} {m : Block} {u : Short.Slots}

theorem profile_perm (k : Layout rs m u) :
    (slots10.map (sizes u)).Perm (m.length :: rs.map leaves) := by
  have e := k.perm.map List.length
  have eq : List.length ∘ army = leaves := by
    funext r
    simp [army,List.length_flatMap,leaves,sum,tips_length]
  rw [List.map_map,blocks,List.map_cons,List.map_map,eq] at e
  exact e

theorem layout_profile (h : accept rs m = true) (k : Layout rs m u) :
    slots10.map (sizes u) ∈ profiles := by
  have aux (ds) (hd : ds ∈ profiles) (p : ds.Perm (m.length :: rs.map leaves)) :
      slots10.map (sizes u) ∈ profiles := by
    have eq := List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b)
      (census_sorted k.ok) (profile_sorted hd) ((profile_perm k).trans p.symm)
    rw [eq]; exact hd
  rcases degree_coverage h with ⟨rfl,d,hd,p⟩|⟨_,d,hd,p⟩
  · exact aux (0::d) (List.mem_append_left _ (List.mem_map.mpr ⟨d,hd,rfl⟩)) (.cons _ p)
  exact aux d (List.mem_append_right _ hd) p

theorem layout_total (k : Layout rs m u) : volume (sizes u) slots10 = 46 := by
  rw [← mass_collect,k.cover.length_eq]
  exact List.length_range

theorem genuine_large (h : accept rs m = true) (k : Layout rs m u)
    (forced : sizes u 0 ≤ 1 ∨ 17 < sum slots10 (fun i => Bound.Check.cost (sizes u i)))
    {j} (hj : j < 10) (big : 4 ≤ sizes u j) : ∃ r ∈ rs, army r = u j := by
  have mem := k.perm.subset (List.mem_map.mpr ⟨j,inTen hj,rfl⟩)
  rcases List.mem_cons.mp mem with v|v
  · exfalso
    have high : 4 ≤ m.length := v ▸ (show 4 ≤ (u j).length from big)
    obtain ⟨_,lo,_,cost⟩ := whole_sizes h
    rcases forced with f|f
    · have e := (profile_perm k).subset (List.mem_map.mpr ⟨0,inTen (by decide),rfl⟩)
      rcases List.mem_cons.mp e with b|b
      · omega
      have := lo _ b; omega
    have e := sum_perm (profile_perm k) Bound.Check.cost
    rw [sum_cons,show Bound.Check.cost m.length = 0 by unfold Bound.Check.cost; (repeat' split) <;> omega,
        Nat.zero_add] at e
    simp only [sum,List.map_map,Function.comp_def] at e cost f
    omega
  exact List.mem_map.mp v

end Phase2M.Coverage
