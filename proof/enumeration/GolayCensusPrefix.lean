import Proof.GolayCensusWalk
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

structure Feasible (d : Nat) (a : Entries) : Prop extends Census (get d) a where
  total : volume (get d) slots10 = 46

def Stage (a : Entries) (p i j : Nat) : Prop :=
  ∀ r c, r < 10 → c < 10 →
    cell p r c = if r < i ∨ c < i ∨ (r = i ∧ c < j) ∨ (c = i ∧ r < j) then a r c else 0

variable {a : Entries} {d p i j : Nat}

theorem initial (a : Entries) : Stage a 0 0 0 := by
  intro r c _ _
  simp [cell,Check.get]

theorem Stage.lower (s : Stage a p i j) (r c) (hr : r < 10) (hc : c < 10) :
    cell p r c ≤ a r c := by rw [s r c hr hc]; split <;> omega

theorem Stage.step (s : Stage a p i j) (ij : i ≤ j) (hj : j < 10) (z : Feasible d a) :
    Stage a (writeCell p i j (a i j)) i (j+1) := by
  have b : a i j < 64 := by
    have r := single_term (inTen hj) (a i)
    rw [z.row _ (by omega)] at r
    exact Nat.lt_of_le_of_lt r (field_lt _ _)
  intro r c hr hc
  rw [cell,writeCell,lookup _ _ _ _ b,lookup _ _ _ _ b]
  have q := s r c hr hc
  unfold cell at q
  rw [q]
  by_cases u : r = i ∧ c = j
  · obtain ⟨rfl,rfl⟩ := u
    simp
  by_cases v : r = j ∧ c = i
  · obtain ⟨rfl,rfl⟩ := v
    simp
    exact z.symm _ _
  rw [ite_eq_right (by omega : 10*r+c ≠ 10*j+i),ite_eq_right (by omega : 10*r+c ≠ 10*i+j)]
  split <;> split <;> first | rfl | omega

theorem Stage.nextRow (s : Stage a p i 10) : Stage a p (i+1) (i+1) := by
  intro r c hr hc
  rw [s r c hr hc]
  split <;> split <;> first | rfl | omega

theorem Stage.done (s : Stage a p 10 10) : ∀ i j, i < 10 → j < 10 → cell p i j = a i j :=
  fun i j hi hj => by rw [s i j hi hj,ite_eq_left (.inl hi)]

theorem Stage.equal_lines (z : Feasible d a) (s : Stage a p i i) {x y} (hx : x < 10) (hy : y < 10)
    (hi : i < 10) (e : line p x = line p y) : ∀ k, k < i → a k x = a k y := by
  intro k hk
  have eq := congrArg (fun l => get l k) e
  have kt : k < 10 := by omega
  change get (line p x) k = get (line p y) k at eq
  rw [line_cell _ _ _ kt,line_cell _ _ _ kt,s _ _ hx kt,s _ _ hy kt,
      ite_eq_left (.inr (.inl hk)),ite_eq_left (.inr (.inl hk))] at eq
  rw [z.symm k x,z.symm k y,eq]

end Phase2M.Coverage.Packed
