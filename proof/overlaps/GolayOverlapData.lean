import Proof.GolayOverlapRelations
import Proof.GolayOverlapPool
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

def pairVal (x : Nat) : PairIds := (x % 1024,x / 1024 % 1024)
def rootVal (x : Nat) : TripleIds := (x % 1024,x / 1024 % 1024,x / 1048576 % 1024)

def getPool (n vals seeds rules offsets productions r roots : Nat) : Pool where
  n := n
  vals := vals
  seeds := seeds
  rules := rules
  splits z :=
    let a := offsets / 1048576^z % 1048576
    let b := offsets / 1048576^(z+1) % 1048576
    (List.range (b-a)).map fun i => pairVal (productions / 1048576^(i+a))
  roots := (List.range r).map fun j => rootVal (roots / 1073741824^j)

def blankPool : Pool := getPool 0 0 0 0 0 0 0 0

def library (ls : List Pool) : Library := fun i => ls[i]?.getD blankPool

def libraryCheck (G : Library) (d p : Nat) :=
  tagged d p && get d 0 == 0 &&
    slots10.all fun i => decide (get d i < 4) || poolCheck d p i (G i)

theorem library_ok {G : Library} {d p : Nat} (h : libraryCheck G d p = true) :
    tagged d p = true ∧ get d 0 = 0 ∧ ValidLib G d p := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨k,e⟩ := Bool.and_eq_true_iff.mp l
  refine ⟨k,eq_of_beq e,?_⟩
  intro i hi big
  have c := List.all_eq_true.mp r i (inTen hi)
  exact checked_pool ((Bool.or_eq_true_iff.mp c).resolve_left (fun a =>
    Nat.not_lt_of_ge big (of_decide_eq_true a)))

end Phase2M.Coverage.Packed
