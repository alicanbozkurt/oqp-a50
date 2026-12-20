import Proof.GolayCensusBound
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! A certificate consists of proposed vectors for the pendant sides of
one tree, followed by a triangular array of rules for joining them. -/
abbrev radix := 18446744073709551616
def lane (v i : Nat) := v / radix^i % radix
def repeats (n : Nat) := (radix^n - 1) / (radix-1)
def absent (v n x : Nat) :=
  let one := repeats n
  let top := one * 9223372036854775808
  ((((v ^^^ (one*x)) ||| top) - one) &&& top) == top

def incident (q w : Nat) := (q &&& band w) % (64^10) % 63
def broken (d p i q w : Nat) :=
  !(bit w i) && decide (2 * limit 1 (incident d w + q%63) <
    measured p w + 2 * incident q w)

def rejectSide (d p i u q w : Nat) :=
  if w < 1024 then broken d p i q w
  else broken d p i (u-q) (w-1024)

def mergeRule (d p i n v u q w : Nat) :=
  if 2048 ≤ w && w < 2058 then
    decide (get u (w-2048) < get q (w-2048))
  else
    (decide (2*(q%63) < u%63) || decide (u < q) || absent v n (u-q)) &&
    (decide (u%63 < 2*(q%63)) ||
      (if w < 2048 then rejectSide d p i u q w
       else decide (w-2058 < n) && lane v (w-2058) == q))

def triangle (d p i n v u rules : Nat) :=
  (List.range n).all fun x =>
    let k := x*(x+1)/2
    (List.range (x+1)).all fun y =>
      mergeRule d p i n v u (lane v x + lane v y) (rules / 4096^(k+y) % 4096)

def buds (n v u indices : Nat) :=
  slots10.all fun j =>
    let k := indices / 256^j % 256
    get u j == 0 || (decide (k < n) && lane v k == 64^j)

def armReject (d p b : Nat) :=
  let i := b%16
  let n := b/16%256
  let indices := b/4096 % 2^80
  let t := b/2^92
  let v := t % radix^n
  let u := line p i
  decide (i < 10) && decide (4 ≤ u%63) && buds n v u indices &&
    triangle d p i n v u (t / radix^n)

def mandatory (d : Nat) :=
  decide (get d 0 ≤ 1) || decide (17 < sum slots10 (fun i => Check.cost (get d i)))

def groupReject (d p b c : Nat) :=
  armReject d p b && (mandatory d || (b%16 != c%16 && armReject d p c))

end Phase2M.Coverage.Packed
