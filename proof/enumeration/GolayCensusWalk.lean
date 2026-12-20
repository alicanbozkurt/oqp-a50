import Proof.GolayCensusMasks
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! A certificate chooses a cut to bound each cell, and supplies offsets
for disjoint subtrees of the certificate. No branch endpoints are taken
on trust. The result distinguishes a failed proof from an empty set. -/
inductive Result where
  | fail
  | empty
  | graph (p : Nat)
  | fork (a b : Result)

def Result.weight : Result → Nat
  | .fail => 100000000
  | .empty => 0
  | .graph _ => 1
  | .fork a b => a.weight + b.weight

def Result.all (f : Nat → Bool) : Result → Bool
  | .fail => false
  | .empty => true
  | .graph p => f p
  | .fork a b => a.all f && b.all f

def measured (p w : Nat) := (p &&& box w) % (64^100) % 63
def ceiling2 (d w : Nat) := 2 * limit 0 ((d &&& band w) % (64^10) % 63)
def free (d p i : Nat) := get d i - line p i % 63

def allowance (d p i j w : Nat) :=
  let rem := free d p j
  if bit w i && bit w j then
    let slack := ceiling2 d w - measured p w
    if i = j then 2 * (min rem slack / 2) else min rem (slack / 2)
  else rem

def above (d p i t j : Nat) := allowance d p i j (t / 1024^j % 1024)

def available (d p i t : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, j => above d p i t j + available d p i t n (j+1)

def upper (d p i j a r t : Nat) :=
  let cap := min r (above d p i t j)
  if i+1 < j && get d (j-1) == get d j && line p (j-1) == line p j
  then min cap (cell a i (j-1)) else cap

def writeCell (a i j x : Nat) := put (put a (10*i+j) x) (10*j+i) x

def choices (f : Nat → Nat → Result) : Nat → Nat → Nat → Result
  | 0, lo, b => f lo b
  | n+1, lo, b =>
    let width := b % 16777216
    let r := b / 16777216
    .fork (f lo (r % (2^width))) (choices f n (lo+1) (r / (2^width)))

def scan (next : Nat → Nat → Result) (d p i t : Nat) : Nat → Nat → Nat → Nat → Nat → Result
  | 0, _, a, _, b => next a b
  | n+1, j, a, r, b =>
    let step := if i = j then 2 else 1
    let lo := (r - available d p i t n (j+1) + (step-1))/step
    let hi := upper d p i j a r t / step
    if hi < lo then .empty
    else choices (fun x tail => scan next d p i t n (j+1)
      (writeCell a i j (x*step)) (r-x*step) tail) (hi-lo) lo b

def walk (d : Nat) : Nat → Nat → Nat → Nat → Result
  | 0, _, p, _ => .graph p
  | n+1, i, p, b =>
    if b%2 = 1 then
      let w := b/2%1024
      if ceiling2 d w < measured p w then .empty else .fail
    else
      let t := b/2 % (1024^(n+1)) * 1024^i
      scan (walk d n (i+1)) d p i t (n+1) i p (free d p i) (b/2/(1024^(n+1)))

def run (d b : Nat) := walk d 10 0 0 b

end Phase2M.Coverage.Packed
