import Proof.GolayForestCover
namespace Phase2M.Coverage
variable {goal credit : Nat}
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! Index the two occurrences of every unit separately, including loops. -/
def ends (h : Net) := h.map Edge.u ++ h.map Edge.v
def tags := List.range 46
def pickEdge (h : Net) (i : Nat) := h[i]?.getD ⟨0,0,1⟩
def source (h : Net) (i : Nat) := if i < 23 then (pickEdge h i).u else (pickEdge h (i-23)).v

theorem ends_count (h : Net) (j : V) : (ends h).count j = deg h j := by
  induction h with
  | nil => rfl
  | cons e t ih =>
    simp only [ends,List.map_cons,List.count_append,List.count_cons,deg_cons,hit] at ih ⊢
    by_cases x : e.u = j <;> by_cases y : e.v = j <;> simp [x,y,eq_comm (a:=j)] <;> omega

variable {g : Net} {l : Block}

theorem relist (h : Net) (n : h.length = 23) : (List.range 23).map (pickEdge h) = h := by
  rw [← n]
  apply List.ext_getElem
  · simp
  intro i _ hi
  simp [pickEdge,List.getElem?_eq_getElem hi]

theorem tags_map (d : Board goal credit g l) : tags.map (source (ones g)) = ends (ones g) := by
  let h := ones g
  have k := relist h d.units
  have a : (List.range 23).map (source h) = h.map Edge.u := by
    conv => rhs; rw [← k,List.map_map]
    exact List.map_congr_left fun i hi => by simp [source,List.mem_range.mp hi]
  have b : ((List.range 23).map (fun j => 23+j)).map (source h) = h.map Edge.v := by
    rw [List.map_map]
    conv => rhs; rw [← k,List.map_map]
    exact List.map_congr_left fun i _ => by simp [source,show ¬23+i<23 by omega]
  unfold tags ends
  rw [List.range_add (n:=23) (m:=23),List.map_append,a,b]

def edgeAt (r : Nat → V) (i : Nat) : Edge := ⟨r i,r (23+i),1⟩

theorem unit_list (d : Board goal credit g l) :
    (List.range 23).map (edgeAt (source (ones g))) = ones g := by
  let h := ones g
  have k := relist h d.units
  refine Eq.trans ?_ k
  apply List.map_congr_left
  intro i hi
  have m : pickEdge h i ∈ (List.range 23).map (pickEdge h) := List.mem_map.mpr ⟨i,hi,rfl⟩
  rw [k] at m
  change pickEdge h i ∈ ones g at m
  obtain ⟨m,nz⟩ := List.mem_filter.mp m
  have low := d.unit _ m
  have eq : (pickEdge h i).w = 1 := by simp at nz; omega
  change edgeAt (source h) i = pickEdge h i
  simp [edgeAt,source,List.mem_range.mp hi,show ¬23+i<23 by omega]
  rw [← eq]

theorem perm_lift (r : Nat → V) (x y : List Nat) (p : (x.map r).Perm y) :
    ∃ z : List Nat, z.Perm x ∧ z.map r = y := by
  induction y generalizing x with
  | nil =>
    have z : x = [] := by simpa using p.length_eq
    exact ⟨x,.refl _,by simp [z]⟩
  | cons i y ih =>
    obtain ⟨j,h,e⟩ := List.mem_map.mp (p.mem_iff.mpr List.mem_cons_self)
    subst i
    have t := List.perm_cons_erase h
    have a := (t.map r).symm.trans p
    rw [List.map_cons] at a
    obtain ⟨z,u,v⟩ := ih _ a.cons_inv
    exact ⟨j::z,(u.cons j).trans t.symm,by simp [v]⟩

end Phase2M.Coverage
