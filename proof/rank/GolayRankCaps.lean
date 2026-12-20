import Proof.GolayForestBound
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! The exact interval tables used by the two-split checker. The fourth row
also covers three splits. Both implications are checked, including the large
side of each cut and all boundary cases. -/
def limits : List (List Nat) := [
  [0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,3,3,4,4,5,5,5,6,6,7,8,8,9,9,10,10,11,12,12,13,14,15,16,16,17,18,19,20,21,22,23],
  [0,0,1,1,1,1,1,1,1,2,2,2,2,2,3,3,3,4,4,5,5,6,6,6,7,8,8,9,9,10,10,11,12,12,13,14,15,16,16,17,18,19,20,21,22,22,23],
  [0,0,1,1,2,2,2,2,2,2,3,3,3,3,3,4,4,4,5,5,6,6,7,8,8,8,9,9,10,10,11,12,12,13,14,15,16,16,17,18,19,20,21,21,22,22,23],
  [0,0,1,1,2,2,3,3,3,3,3,4,4,4,4,4,5,5,5,6,6,7,8,8,9,9,9,10,10,11,12,12,13,14,15,16,16,17,18,19,20,20,21,21,22,22,23]]

def limit (z v : Nat) := ((limits[z]?.getD [])[v]?).getD 0
def entry (z i l : Nat) := decide (i ≤ limit z (i+l)) ==
  decide (rankFloor l + rankFloor (23-i) ≤ 11 + (z + (l-i)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
theorem checked_table :
    (List.range 4).all (fun z => (List.range 24).all fun l =>
      (List.range (l+1)).all fun i => entry z i l) = true := by
  decide +kernel

theorem limit_iff {i l z : Nat} (a : i ≤ l) (b : l ≤ 23) (k : z ≤ 3) :
    i ≤ limit z (i+l) ↔ admissible i l (z + (l-i)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    checked_table z (List.mem_range.mpr (by omega))) l (List.mem_range.mpr (by omega)))
    i (List.mem_range.mpr (by omega))
  simpa [entry,admissible] using h

def pop (x : Paint) := sum tags fun i => (x i).toNat
def pairs (x : Paint) := sum (List.range 23) fun i => (x i && x (23+i)).toNat

theorem statistics (x : Paint) :
    inside paired x = pairs x ∧ pop x = pairs x + touch paired x ∧
    pairs x + cut paired x = touch paired x ∧ touch paired x ≤ 23 := by
  have same : inside paired x = pairs x := by
    simp only [inside,paired,sum,edgeAt,pairs,Function.comp_def,List.map_map,id]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    exact (show ∀ a : Bool, (if a then 1 else 0) = a.toNat from fun a => by cases a <;> rfl) _
  rw [same]
  refine ⟨rfl,?_,?_,?_⟩
  · unfold pop tags
    rw [List.range_add (n:=23) (m:=23),app]
    have move : ∀ (s : List Nat) (f : Nat → Nat), sum (s.map (23+·)) f = sum s (fun i => f (23+i)) :=
      fun s f => by simp [sum,Function.comp_def]
    rw [move,← linear]
    have aux : touch paired x = sum (List.range 23) fun i => if x i || x (23+i) then 1 else 0 := by
      simp only [touch,sum,paired,edgeAt,Function.comp_def,List.map_map,id]
      rfl
    rw [aux,pairs,← linear]
    exact sum_eq fun i _ => by cases x i <;> cases x (23+i) <;> decide
  · rw [← same]
    unfold inside cut touch
    rw [← linear]
    apply sum_eq
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    simp only [edgeAt,id]
    exact (show ∀ a b : Bool,
        (if a && b then 1 else 0) + diff a b = if a || b then 1 else 0
      from fun a b => by cases a <;> cases b <;> rfl) _ _
  have high : sum paired (fun _ => 1) = 23 := by simp [constant_sum,paired]
  refine Nat.le_trans ?_ (Nat.le_of_eq high)
  apply sum_le
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  simp [edgeAt]
  split <;> decide

theorem allowed_iff (x : Paint) (z : Nat) (k : z ≤ 3) : Allowed x z ↔ pairs x ≤ limit z (pop x) := by
  obtain ⟨a,b,c,d⟩ := statistics x
  unfold Allowed
  rw [a,b,show cut paired x = touch paired x - pairs x by omega]
  exact (limit_iff (by omega) d k).symm

end Phase2M.Coverage
