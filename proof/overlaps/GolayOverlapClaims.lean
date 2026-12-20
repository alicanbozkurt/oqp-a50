import Proof.GolayOverlapTests
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! Each instruction cites only earlier lines. A numeral is decoded to
a proposition before comparing it to a dependency, so no unproved
injectivity of the wire format is needed. -/
inductive Claim where
  | live (i x : Nat)
  | apart (i x y : Nat)
  | under (i x y : Nat)
  | meet (i x j y t : Nat)
  | final
  deriving DecidableEq

def Holds (R : Relations) : Claim → Prop
  | .live i x => R.live i x
  | .apart i x y => R.apart i x y
  | .under i x y => R.under i x y
  | .meet i x j y t => R.meet i x j y t
  | .final => True

def Claim.flip : Claim → Claim
  | .apart i x y => .apart i y x
  | .meet i x j y t => .meet j y i x t
  | c => c

def readClaim (w : Nat) : Claim :=
  let i := w/16%16
  let x := w/256%1024
  let j := w/262144%16
  let y := w/4194304%1024
  let t := w/4294967296
  match w%16 with
  | 0 => .live i x
  | 1 => .apart i x y
  | 2 => .under i x y
  | 3 => .meet i x j y t
  | _ => .final

def atStep (table r : Nat) := readClaim (table / 1099511627776^(r-1) % 1099511627776)
def refAt (b k : Nat) := b / 65536^k % 65536

structure Earlier (R : Relations) (table n : Nat) : Prop where
  denied : ∀ r, 1 ≤ r → r < n → ¬ Holds R (atStep table r)

def reject (table n r : Nat) (a : Claim) :=
  decide (1 ≤ r) && decide (r < n) &&
    (decide (atStep table r = a) || decide (atStep table r = a.flip))

variable {G : Library} {R : Relations} {table n r b d p : Nat}

theorem flip_true (u : BranchLaws R G) {a : Claim} (h : Holds R a) : Holds R a.flip := by
  cases a with
  | apart i x y => exact u.apart_symm _ _ _ h
  | meet i x j y t => exact u.meet_symm _ _ _ _ _ h
  | _ => exact h

theorem no_ref (u : BranchLaws R G) (old : Earlier R table n)
    {a : Claim} (hit : reject table n r a = true) (v : Holds R a) : False := by
  simp only [reject,Bool.and_eq_true_iff,Bool.or_eq_true_iff,decide_eq_true_eq] at hit
  obtain ⟨⟨hr,lt⟩,e⟩ := hit
  apply old.denied r hr lt
  rcases e with e|e
  · rw [e]; exact v
  · rw [e]; exact flip_true u v

def arithmetic (G : Library) (d p w : Nat) : Claim → Bool
  | .apart i x y => !ownTest d p i ((G i).val x) ((G i).val y) w false
  | .under i x y =>
    decide ((G i).val x % 63 ≤ (G i).val y % 63) ||
      !ownTest d p i ((G i).val x) ((G i).val y) w true
  | .meet i x j y t =>
    let q := (G i).val x
    let r := (G j).val y
    decide (25 < t) || !crossRange p i j q r t ||
      (decide (2 ≤ q%63) && decide (2 ≤ r%63) && !crossTest d p i j q r t w)
  | _ => false

theorem arithmetic_sound (c : CutLaws R G d p) {w} (hw : w < 1024) {f : Claim}
    (b : arithmetic G d p w f = true) : ¬ Holds R f := by
  intro h
  cases f with
  | live | final => contradiction
  | apart i x y =>
    rw [arithmetic,c.apart i x y w hw h] at b
    contradiction
  | under i x y =>
    obtain ⟨lt,yes⟩ := c.under i x y w hw h
    simp [arithmetic,yes,Nat.not_le_of_gt lt] at b
  | meet i x j y t =>
    obtain ⟨le,ok,test⟩ := c.meet i x j y t w hw h
    simp only [arithmetic,ok,Nat.not_lt_of_ge le,decide_false,Bool.not_true,
      Bool.false_or,Bool.and_eq_true_iff,decide_eq_true_eq] at b
    rw [test b.1.1 b.1.2] at b
    simp at b

end Phase2M.Coverage.Packed
