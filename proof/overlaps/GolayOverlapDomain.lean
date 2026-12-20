import Proof.GolayArmReject
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

abbrev PairIds := Nat × Nat
abbrev TripleIds := Nat × Nat × Nat
structure Pool where
  n : Nat
  vals : Nat
  seeds : Nat
  rules : Nat
  splits : Nat → List PairIds
  roots : List TripleIds

def Pool.val (g : Pool) (x : Nat) := lane g.vals x

abbrev Library := Nat → Pool

def Pool.sort2 (a b : Nat) : PairIds := (max a b, min a b)
def Pool.sort3 (a b c : Nat) : TripleIds :=
  (max a (max b c), max (min a (max b c)) (min b c), min a (min b c))

structure ValidPool (d p i : Nat) (g : Pool) : Prop where
  small : i < 10
  large : 4 ≤ line p i % 63
  unique : ∀ x y, x < g.n → y < g.n → g.val x = g.val y → x = y
  buds : buds g.n g.vals (line p i) g.seeds = true
  merge : ∀ x y, x < g.n → y < g.n →
    let q := g.val x + g.val y
    (∀ j, j < 10 → get q j ≤ get (line p i) j) →
    2*(q%63) ≤ line p i%63 →
    (∀ w, w < 1024 → broken d p i q w = false ∧ broken d p i (line p i-q) w = false) →
    ∃ z < g.n, g.val z = q ∧ Pool.sort2 x y ∈ g.splits z
  root : ∀ x y z, x < g.n → y < g.n → z < g.n →
    let q := g.val x + g.val y
    (∀ j, j < 10 → get q j ≤ get (line p i) j) →
    line p i%63 ≤ 2*(q%63) →
    q + g.val z = line p i → Pool.sort3 x y z ∈ g.roots

end Phase2M.Coverage.Packed
