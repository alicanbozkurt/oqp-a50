import Proof.GolayOverlapActual
import Proof.GolayOverlapLaws
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

def Actual (rs : Grove) (u : Bins) (G : Library) (d p i x : Nat) (a : Limb) : Prop :=
  ValidPool d p i (G i) ∧ RealArm rs u i a ∧ Represent u i (G i) a x
def RealCenter (rs : Grove) (u : Bins) (G : Library) (d p i : Nat) (s : TripleIds) : Prop :=
  ∃ a b c, Actual rs u G d p i s.1 a ∧ Actual rs u G d p i s.2.1 b ∧
    Actual rs u G d p i s.2.2 c ∧
    ∃ r ∈ rs, army r = u i ∧ r.Perm [a,b,c]

def actual (rs : Grove) (u : Bins) (G : Library) (d p : Nat) : Relations where
  live i x := ∃ a, Actual rs u G d p i x a
  apart i x y := ∃ a b, Actual rs u G d p i x a ∧ Actual rs u G d p i y b ∧ Apart a b
  under i x y := ∃ a b, Actual rs u G d p i x a ∧ Actual rs u G d p i y b ∧ Under a b
  meet i x j y t := i ≠ j ∧ ∃ a b, Actual rs u G d p i x a ∧ Actual rs u G d p j y b ∧
    link paired a.tips b.tips = t
  root := RealCenter rs u G d p

def ValidLib (G : Library) (d p : Nat) : Prop :=
  ∀ i, i < 10 → 4 ≤ get d i → ValidPool d p i (G i)

end Phase2M.Coverage.Packed
