import Proof.GolayCensusPrefix
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

variable {a : Entries} {d p i j : Nat}

def gap (a : Entries) (p r c : Nat) := a r c - cell p r c

theorem row_gap (s : Stage a p i i) (r) (hr : r < 10) {l : List Nat}
    (hl : ∀ x ∈ l, x < 10) :
    sum l (cell p r) + sum l (gap a p r) = sum l (a r) := by
  rw [← linear]
  exact sum_eq fun c hc => Nat.add_sub_of_le (s.lower _ _ hr (hl _ hc))

theorem free_eq (z : Feasible d a) (s : Stage a p i i) (hj : j < 10) :
    free d p j = sum slots10 (gap a p j) := by
  have eq := row_gap s j hj (l:=slots10) (fun _ h => Check.mem h)
  rw [z.row _ hj] at eq
  have lineSum : line p j % 63 = sum slots10 (cell p j) := by
    have l := digitSum (line p j) 10
    have b : line p j < 64^10 := Nat.mod_lt _ (by decide)
    have e : sum (List.range 10) (get (line p j)) = sum slots10 (cell p j) :=
      sum_eq fun c hc => line_cell _ _ _ (List.mem_range.mp hc)
    have := group_cap z.toCensus z.total _ hj
    rw [Nat.mod_eq_of_lt b,e,Nat.mod_eq_of_lt (show sum slots10 (cell p j) < 63 by omega)] at l
    exact l
  rw [free,lineSum,← eq,Nat.add_sub_cancel_left]

theorem range_tail (s : Stage a p i i) (hi : i < 10) {n} (e : i+n = 10) :
    sum slots10 (gap a p i) = sum (List.range' i n) (a i) := by
  have split : slots10 = List.range i ++ List.range' i n := by
    change List.range 10 = _
    rw [← e,List.range_add,List.range'_eq_map_range]
  rw [split,app]
  have empty : sum (List.range i) (gap a p i) = 0 := by
    rw [← sum0 (List.range i)]
    apply sum_eq
    intro k hk
    have l := List.mem_range.mp hk
    rw [gap,s _ _ hi (by omega),ite_eq_left (.inr (.inl l)),Nat.sub_self]
  rw [empty,Nat.zero_add]
  apply sum_eq
  intro k hk
  obtain ⟨x,u,v⟩ := List.mem_range'.mp hk
  rw [gap,s _ _ hi (by omega),ite_eq_right (by omega),Nat.sub_zero]

theorem free_le (z : Feasible d a) (s : Stage a p i i) (ij : i ≤ j) (hj : j < 10) :
    a i j ≤ free d p j := by
  rw [free_eq z s hj,z.symm]
  have h := single_term (inTen (show i < 10 by omega)) (gap a p j)
  rw [gap,s _ _ hj (by omega),ite_eq_right (by omega),Nat.sub_zero] at h
  exact h

theorem group_volume (z : Feasible d a) (w : Nat) :
    volume (get d) (group w) ≤ 46 := by
  rw [← z.total,volume,volume,group,grid_sum]
  apply sum_le
  intro x _
  split <;> omega

theorem exact_ceiling (z : Feasible d a) {w} (hw : w < 1024) :
    ceiling2 d w = 2 * limit 0 (volume (get d) (group w)) := by
  have := group_volume z w
  rw [ceiling2,sum_band hw,Nat.mod_eq_of_lt (by omega)]

theorem cut_gap (z : Feasible d a) (s : Stage a p i i) {w} (hw : w < 1024) :
    measured p w + edges2 (gap a p) (group w) ≤ ceiling2 d w := by
  have k := (group_in w).2
  have eq : edges2 (cell p) (group w) + edges2 (gap a p) (group w) = edges2 a (group w) := by
    unfold edges2
    rw [← linear]
    exact sum_eq fun r hr => row_gap s r (k _ hr) k
  rw [exact_ceiling z hw,measured,sum_box hw]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _)
    (Nat.le_trans (Nat.le_of_eq eq) (z.cut _ (group_in w)))

end Phase2M.Coverage.Packed
