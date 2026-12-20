import Proof.GolayOverlapCross
import Proof.GolayArmWithin
import Proof.GolayOverlapRelations
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

def ownTest (d p i x y w : Nat) (nested : Bool) : Bool :=
  let q := if nested then x-y else x+y
  let u := line p i
  (slots10.all fun k =>
    if nested then decide (get y k ≤ get x k) else decide (get x k + get y k ≤ get u k)) &&
  (decide (x%63 ≤ 1) || decide (y%63 ≤ 1) ||
    (safe2 d p i q w && safe2 d p i (u-q) w))

structure CutLaws (R : Relations) (G : Library) (d p : Nat) : Prop where
  apart : ∀ i x y w, w < 1024 → R.apart i x y →
    ownTest d p i ((G i).val x) ((G i).val y) w false = true
  under : ∀ i x y w, w < 1024 → R.under i x y →
    (G i).val y % 63 < (G i).val x % 63 ∧
      ownTest d p i ((G i).val x) ((G i).val y) w true = true
  meet : ∀ i x j y t w, w < 1024 → R.meet i x j y t →
    let q := (G i).val x
    let r := (G j).val y
    t ≤ 25 ∧ crossRange p i j q r t = true ∧
      (2 ≤ q%63 → 2 ≤ r%63 → crossTest d p i j q r t w = true)

end Phase2M.Coverage.Packed
