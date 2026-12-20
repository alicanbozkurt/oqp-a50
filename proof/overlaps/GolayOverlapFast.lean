import Proof.GolayOverlapData
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get)

/-! A checked alternate evaluator for the existing triangular pool tape.
Tests on the local identifiers precede packed value lookups. -/

def fastWord (q n stride : Nat) := q >>> (stride*n) % (2^stride)

theorem fastWord_eq (q n stride : Nat) :
    fastWord q n stride = q / (2^stride)^n % (2^stride) := by
  rw [fastWord,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

def fastValue (g : Pool) (x : Nat) := fastWord g.vals x 64

theorem fastValue_eq (g : Pool) (x : Nat) : fastValue g x = g.val x := by
  rw [fastValue,fastWord_eq]
  rfl

def fastHit (g : Pool) (x y v : Nat) (r : TripleIds) (z : Nat) : Bool :=
  decide (z < g.n) && (fastValue g z == v) && (Pool.sort3 x y z == r)

def fastRoot (g : Pool) (x y v : Nat) : Bool :=
  g.roots.any fun r =>
    (r.1 == x && r.2.1 == y && fastHit g x y v r r.2.2) ||
    (r.1 == x && r.2.2 == y && fastHit g x y v r r.2.1) ||
    (r.2.1 == x && r.2.2 == y && fastHit g x y v r r.1)

variable {d p i x y v q w : Nat} {g : Pool}

theorem fastRoot_ok (h : fastRoot g x y v = true) : poolRoot g x y v = true := by
  obtain ⟨r,mem,ok⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨r,mem,List.any_eq_true.mpr ?_⟩
  simp only [Bool.or_eq_true_iff,fastHit,fastValue_eq] at ok
  rcases ok with (a|a)|a
  · exact ⟨r.2.2,by simp,(Bool.and_eq_true_iff.mp a).2⟩
  · exact ⟨r.2.1,by simp,(Bool.and_eq_true_iff.mp a).2⟩
  exact ⟨r.1,by simp,(Bool.and_eq_true_iff.mp a).2⟩

def fastRule (d p i : Nat) (g : Pool) (x y q w : Nat) : Bool :=
  let u := line p i
  if 2048 ≤ w && w < 2058 then
    decide (get u (w-2048) < get q (w-2048))
  else
    (decide (u%63 < 2*(q%63)) ||
      (if w < 2048 then rejectSide d p i u q w
       else
         let z := w-2058
         decide (z < g.n) && (fastValue g z == q) && decide (Pool.sort2 x y ∈ g.splits z))) &&
    (decide (2*(q%63) < u%63) || decide (u < q) || absent g.vals g.n (u-q) ||
      fastRoot g x y (u-q))

theorem fastRule_ok (h : fastRule d p i g x y q w = true) :
    poolRule d p i g x y q w = true := by
  simp only [fastRule,fastValue_eq] at h
  simp only [poolRule]
  split
  · split at h <;> first | exact h | contradiction
  split at h
  · contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨a,Bool.or_eq_true_iff.mpr
    ((Bool.or_eq_true_iff.mp b).imp_right fastRoot_ok)⟩

def fastPool (d p i : Nat) (g : Pool) : Bool :=
  decide (i < 10) && decide (4 ≤ line p i % 63) &&
  ((List.range g.n).all fun j => absent g.vals j (fastValue g j)) &&
  buds g.n g.vals (line p i) g.seeds &&
  (List.range g.n).all fun x =>
    let k := x*(x+1)/2
    (List.range (x+1)).all fun y =>
      fastRule d p i g x y (fastValue g x + fastValue g y) (fastWord g.rules (k+y) 12)

theorem fastPool_check (h : fastPool d p i g = true) : poolCheck d p i g = true := by
  simp only [fastPool,fastValue_eq,fastWord_eq] at h
  obtain ⟨outer,rows⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨outer,List.all_eq_true.mpr ?_⟩
  intro x hx
  refine List.all_eq_true.mpr ?_
  intro y hy
  exact fastRule_ok (List.all_eq_true.mp (List.all_eq_true.mp rows x hx) y hy)

theorem fastPool_ok (h : fastPool d p i g = true) : ValidPool d p i g :=
  checked_pool (fastPool_check h)

def fastLibrary (G : Library) (d p : Nat) :=
  tagged d p && get d 0 == 0 &&
    slots10.all fun i => decide (get d i < 4) || fastPool d p i (G i)

theorem fastLibrary_ok {G : Library} (h : fastLibrary G d p = true) :
    libraryCheck G d p = true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨a,List.all_eq_true.mpr ?_⟩
  intro i hi
  exact Bool.or_eq_true_iff.mpr
    ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp b i hi)).imp_right fastPool_check)

end Phase2M.Coverage.Packed
