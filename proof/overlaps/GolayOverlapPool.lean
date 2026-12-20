import Proof.GolayOverlapDomain
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get)

/-!
For each unordered pair the certificate carries a twelve-bit instruction.
The half-volume boundary must be tested in both roles. A missing complement
is certified by the packed inequality, a present one by a listed root.
-/

def poolRoot (g : Pool) (x y v : Nat) : Bool :=
  g.roots.any fun r =>
    [r.1,r.2.1,r.2.2].any fun z =>
      decide (z < g.n) && (g.val z == v) && (Pool.sort3 x y z == r)

def poolRule (d p i : Nat) (g : Pool) (x y q w : Nat) : Bool :=
  let u := line p i
  if 2048 ≤ w && w < 2058 then
    decide (get u (w-2048) < get q (w-2048))
  else
    (decide (u%63 < 2*(q%63)) ||
      (if w < 2048 then rejectSide d p i u q w
       else
         let z := w-2058
         decide (z < g.n) && (g.val z == q) && decide (Pool.sort2 x y ∈ g.splits z))) &&
    (decide (2*(q%63) < u%63) || decide (u < q) || absent g.vals g.n (u-q) ||
      poolRoot g x y (u-q))

def poolCheck (d p i : Nat) (g : Pool) : Bool :=
  decide (i < 10) && decide (4 ≤ line p i % 63) &&
  ((List.range g.n).all fun j => absent g.vals j (g.val j)) &&
  buds g.n g.vals (line p i) g.seeds &&
  (List.range g.n).all fun x =>
    let k := x*(x+1)/2
    (List.range (x+1)).all fun y =>
      poolRule d p i g x y (g.val x + g.val y) (g.rules / 4096^(k+y) % 4096)

theorem pool_swap2 (x y : Nat) : Pool.sort2 x y = Pool.sort2 y x := by
  unfold Pool.sort2
  rw [Nat.max_comm,Nat.min_comm]

theorem pool_swap3 (x y z : Nat) : Pool.sort3 x y z = Pool.sort3 y x z := by
  unfold Pool.sort3
  simp only [Prod.mk.injEq]
  omega

variable {d p i x y z q w : Nat} {g : Pool}

theorem pool_rule_swap (ok : poolRule d p i g y x (g.val y + g.val x) w = true) :
    poolRule d p i g x y (g.val x + g.val y) w = true := by
  simp only [poolRule,poolRoot,pool_swap2 x y,pool_swap3 x y,Nat.add_comm (g.val x) (g.val y)]
  exact ok

theorem pool_choose (h : poolCheck d p i g = true) (hx : x < g.n) (hy : y < g.n) :
    ∃ w, poolRule d p i g x y (g.val x + g.val y) w = true := by
  have entries := (Bool.and_eq_true_iff.mp h).2
  by_cases le : y ≤ x
  · have row := List.all_eq_true.mp entries x (List.mem_range.mpr hx)
    exact ⟨_,List.all_eq_true.mp row y (List.mem_range.mpr (by omega))⟩
  have row := List.all_eq_true.mp entries y (List.mem_range.mpr hy)
  exact ⟨_,pool_rule_swap (List.all_eq_true.mp row x (List.mem_range.mpr (by omega)))⟩

theorem pool_distinct (h : (List.range g.n).all (fun j => absent g.vals j (g.val j)) = true)
    (hx : x < g.n) (hy : y < g.n) (e : g.val x = g.val y) : x = y := by
  by_cases lt : x < y
  · exact False.elim (absent_ne (List.all_eq_true.mp h y (List.mem_range.mpr hy)) lt e)
  by_cases gt : y < x
  · exact False.elim (absent_ne (List.all_eq_true.mp h x (List.mem_range.mpr hx)) gt e.symm)
  omega

theorem pool_merge_ok (ok : poolRule d p i g x y q w = true)
    (valid : ∀ j, j < 10 → get q j ≤ get (line p i) j)
    (small : 2*(q%63) ≤ line p i%63)
    (sides : ∀ m, m < 1024 → broken d p i q m = false ∧ broken d p i (line p i-q) m = false) :
    ∃ z < g.n, g.val z = q ∧ Pool.sort2 x y ∈ g.splits z := by
  simp only [poolRule] at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact False.elim (Nat.not_lt_of_ge (valid (w-2048) (by omega)) (of_decide_eq_true ok))
  have pass := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).resolve_left
    (fun h => Nat.not_lt_of_ge small (of_decide_eq_true h))
  split at pass
  · rename_i h
    unfold rejectSide at pass
    split at pass
    · rename_i r; rw [(sides _ r).1] at pass; contradiction
    rw [(sides (w-1024) (by omega)).2] at pass; contradiction
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at pass
  exact ⟨_,pass.1.1,pass.1.2,pass.2⟩

theorem pool_root_ok (ok : poolRule d p i g x y q w = true)
    (unique : ∀ r s, r < g.n → s < g.n → g.val r = g.val s → r = s) (hz : z < g.n)
    (valid : ∀ j, j < 10 → get q j ≤ get (line p i) j)
    (big : line p i%63 ≤ 2*(q%63)) (eq : q + g.val z = line p i) :
    Pool.sort3 x y z ∈ g.roots := by
  simp only [poolRule] at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact False.elim (Nat.not_lt_of_ge (valid (w-2048) (by omega)) (of_decide_eq_true ok))
  have test := (Bool.and_eq_true_iff.mp ok).2
  simp only [Bool.or_eq_true_iff,decide_eq_true_eq] at test
  rcases test with ((bad|bad)|empty)|found
  · omega
  · omega
  · exact False.elim (absent_ne empty hz (show g.val z = _ by omega))
  obtain ⟨r,mem,m⟩ := List.any_eq_true.mp found
  obtain ⟨j,_,witness⟩ := List.any_eq_true.mp m
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at witness
  have same := unique j z witness.1.1 hz (by omega)
  rw [← same,witness.2]
  exact mem

theorem checked_pool (h : poolCheck d p i g = true) : ValidPool d p i g := by
  have tests := (Bool.and_eq_true_iff.mp h).1
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at tests
  obtain ⟨⟨⟨hi,big⟩,uniq⟩,start⟩ := tests
  have unique : ∀ r s, r < g.n → s < g.n → g.val r = g.val s → r = s :=
    fun _ _ hx hy eq => pool_distinct uniq hx hy eq
  refine ⟨hi,big,unique,start,?_,?_⟩
  · intro x y hx hy
    obtain ⟨_,pass⟩ := pool_choose h hx hy
    exact pool_merge_ok pass
  intro x y z hx hy hz
  obtain ⟨_,pass⟩ := pool_choose h hx hy
  exact pool_root_ok pass unique hz

end Phase2M.Coverage.Packed
