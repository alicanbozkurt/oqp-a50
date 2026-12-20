import Proof.GolayOverlapDomain
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! A finite family of necessary conditions. Positions in different
groups may use the same local identifier. Counts on a parallel bundle
are exact, including zero. -/
structure Relations where
  live : Nat → Nat → Prop
  apart : Nat → Nat → Nat → Prop
  under : Nat → Nat → Nat → Prop
  meet : Nat → Nat → Nat → Nat → Nat → Prop
  root : Nat → TripleIds → Prop

variable (R : Relations) (G : Library)
def Branch (i x a b : Nat) := R.live i a ∧ R.live i b ∧ R.apart i a b ∧
    R.under i x a ∧ R.under i x b
def Center (i a b c : Nat) := R.live i a ∧ R.live i b ∧ R.live i c ∧
    R.apart i a b ∧ R.apart i b c ∧ R.apart i c a
def Along (i x a b c : Nat) := (x = a ∨ R.under i a x) ∧ R.apart i x b ∧ R.apart i x c
def AllMeet (i x j a b c k : Nat) := ∃ u v w, u + v + w = k ∧
    R.meet i x j a u ∧ R.meet i x j b v ∧ R.meet i x j c w

def NonTip (i x : Nat) := 2 ≤ (G i).val x % 63
def Through (i x : Nat) (f : Nat → Nat → Prop) :=
    ∃ a b, (a,b) ∈ (G i).splits x ∧ Branch R i x a b ∧ f a b

structure RootLaws (d : Nat) : Prop where
  witness : ∀ i, i < 10 → 4 ≤ get d i → ∃ r ∈ (G i).roots, R.root i r
  center : ∀ i a b c, R.root i (a,b,c) → Center R i a b c
  along : ∀ i x a b c, R.live i x → R.root i (a,b,c) →
    Along R i x a b c ∨ Along R i x b c a ∨ Along R i x c a b
  allMeet : ∀ i x j a b c, i ≠ j → R.live i x → R.root j (a,b,c) →
    AllMeet R i x j a b c (get ((G i).val x) j)

structure BranchLaws : Prop where
  apart_symm : ∀ i x y, R.apart i x y → R.apart i y x
  meet_symm : ∀ i x j y t, R.meet i x j y t → R.meet j y i x t
  live : ∀ i x, NonTip G i x → R.live i x → Through R G i x (fun _ _ => True)
  apart : ∀ i x y, NonTip G i x → R.apart i x y →
    Through R G i x (fun a b => R.apart i a y ∧ R.apart i b y)
  under : ∀ i x y, NonTip G i x → R.under i y x →
    Through R G i x (fun a b => R.under i y a ∧ R.under i y b)
  meet : ∀ i x j y t, NonTip G i x → R.meet i x j y t →
    Through R G i x (fun a b => ∃ s u, s + u = t ∧ R.meet i a j y s ∧ R.meet i b j y u)

end Phase2M.Coverage.Packed
