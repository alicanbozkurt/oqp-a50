import Proof.GolayArmDouble
import Proof.GolayOverlapDomain
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get)

/-! One overlap determines the entire two-by-two table of links between
two split groups. The scalar checks apply without a descendant move.
When both moves exist a single whole-group subset tests all four cuts. -/

def crossRange (p i j q r t : Nat) : Bool :=
  decide (t ≤ min (get q j) (get r i)) &&
    decide (get q j + get r i ≤ cell p i j + t)

def crossCut (d p q r t w : Nat) : Bool :=
  decide (measured p w + 2 * incident q w + 2 * incident r w + 2 * t ≤
    2 * limit 2 (incident d w + q % 63 + r % 63))

def crossTest (d p i j q r t w : Nat) : Bool :=
  let a := get q j
  let b := get r i
  let q' := line p i - q
  let r' := line p j - r
  crossRange p i j q r t &&
    (bit w i || bit w j ||
      (crossCut d p q r t w &&
       crossCut d p q r' (a-t) w &&
       crossCut d p q' r (b-t) w &&
       crossCut d p q' r' (cell p i j + t - (a+b)) w))

variable {rs : Grove} {m : Block} {u : Bins} {p i j d w : Nat}
variable {x y x' y' : Block}

theorem crossRange_ok (k : Layout rs m u) (e : Matches (mult u) p)
    (hi : i < 10) (hj : j < 10)
    (px : (x ++ x').Perm (u i)) (py : (y ++ y').Perm (u j)) :
    crossRange p i j (vec u x) (vec u y) (link paired x y) = true := by
  obtain ⟨aj,bi,total⟩ := cross_split k e hi hj px py
  simp only [crossRange,Bool.and_eq_true_iff,decide_eq_true_eq]
  omega

theorem crossTest_ok (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (tag : tagged d p = true) (hw : w < 1024)
    (hi : i < 10) (hj : j < 10) (ne : i ≠ j)
    (px : (x ++ x').Perm (u i)) (py : (y ++ y').Perm (u j))
    (ma : x ∈ moves rs) (mb : y ∈ moves rs) :
    crossTest d p i j (vec u x) (vec u y) (link paired x y) w = true := by
  simp only [crossTest,crossRange_ok k e hi hj px py,Bool.true_and]
  cases bi : bit w i with
  | true => simp
  | false =>
    cases bj : bit w j with
    | true => simp
    | false =>
      obtain ⟨a,b,c,f⟩ := cross_four k h e tag hw hi hj ne bi bj px py ma mb
      obtain ⟨_,ab,ba,bb⟩ := cross_entries k e hi hj px py
      have q : line p i - vec u x = vec u x' := by
        rw [← vec_line e hi,← vec_perm u px,vec_join]
        omega
      have r : line p j - vec u y = vec u y' := by
        rw [← vec_line e hj,← vec_perm u py,vec_join]
        omega
      simp only [Bool.false_or,Bool.and_eq_true_iff,crossCut,decide_eq_true_eq,
        q,r,← ab,← ba,← bb]
      exact ⟨⟨⟨a,b⟩,c⟩,f⟩

end Phase2M.Coverage.Packed
