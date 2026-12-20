import Proof.GolayCensusSlack
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

variable {a : Entries} {d p i j w : Nat}

theorem two_terms {l : List Nat} (hi : i ∈ l) (hj : j ∈ l) (ne : j ≠ i) (f : Nat → Nat) :
    f i + f j ≤ sum l f := by
  rw [sum_perm (List.perm_cons_erase hi),sum_cons]
  exact Nat.add_le_add_left (single_term ((List.mem_erase_of_ne ne).mpr hj) f) _

theorem gap_cost (z : Feasible d a) (s : Stage a p i i) (ij : i ≤ j) (hj : j < 10)
    (bw : (bit w i && bit w j) = true) :
    (if i = j then a i j else 2 * a i j) ≤ edges2 (gap a p) (group w) := by
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp bw
  have hi : i < 10 := by omega
  have mi : i ∈ group w := List.mem_filter.mpr ⟨inTen hi,x⟩
  have mj : j ∈ group w := List.mem_filter.mpr ⟨inTen hj,y⟩
  let f := fun r => sum (group w) (gap a p r)
  have e : a i j ≤ f i := by
    have k := single_term mj (gap a p i)
    rw [gap,s _ _ hi hj,ite_eq_right (by omega),Nat.sub_zero] at k
    exact k
  split
  · exact Nat.le_trans e (single_term mi f)
  rename_i ne
  have u : a i j ≤ f j := by
    have k := single_term mi (gap a p j)
    rw [gap,s _ _ hj hi,ite_eq_right (by omega),Nat.sub_zero,z.symm j i] at k
    exact k
  exact Nat.le_trans (by omega : 2*a i j ≤ f i + f j) (two_terms mi mj (Ne.symm ne) f)

theorem cell_allowed (z : Feasible d a) (s : Stage a p i i) (ij : i ≤ j) (hj : j < 10)
    (hw : w < 1024) : a i j ≤ allowance d p i j w := by
  have u := free_le z s ij hj
  unfold allowance
  dsimp only
  split
  · rename_i bw
    have b := gap_cost z s ij hj bw
    have c := cut_gap z s hw
    split
    · rename_i e
      subst j
      obtain ⟨n,eq⟩ := z.even i hj
      rw [ite_eq_left rfl] at b
      omega
    rename_i ne
    rw [ite_eq_right ne] at b
    omega
  exact u

theorem available_upper (z : Feasible d a) (s : Stage a p i i) (t n) (ij : i ≤ j) (endp : j+n ≤ 10) :
    sum (List.range' j n) (a i) ≤ available d p i t n j := by
  induction n generalizing j with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [List.range'_succ,sum_cons,available]
    exact Nat.add_le_add (cell_allowed z s ij (by omega) (Nat.mod_lt _ (by decide)))
      (ih (by omega) (by omega))

theorem tight_upper (z : Feasible d a) (s : Stage a p i i) {v : Nat} (u : Stage a v i j)
    (ij : i ≤ j) (hj : j < 10) (t : Nat) {r} (le : a i j ≤ r) :
    a i j ≤ upper d p i j v r t := by
  have cap : a i j ≤ min r (above d p i t j) :=
    Nat.le_min.mpr ⟨le,cell_allowed z s ij hj (Nat.mod_lt _ (by decide))⟩
  unfold upper
  dsimp only
  split
  · rename_i e
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at e
    have hi : i < 10 := by omega
    refine Nat.le_min.mpr ⟨cap,?_⟩
    rw [u _ _ hi (by omega),ite_eq_left (by omega)]
    exact z.ties i (j-1) j (by omega) (by omega) hj e.1.2
      (s.equal_lines z (by omega) hj hi e.2)
  exact cap

end Phase2M.Coverage.Packed
