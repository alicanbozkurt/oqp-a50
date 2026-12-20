import Proof.GolayArmCheck
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! Word-parallel absence test. Only the implication to inequality
is needed. A borrow entering a lane cannot hide a zero xor there. -/
def ones64 : Nat → Nat
  | 0 => 0
  | n+1 => 1 + radix * ones64 n

theorem mul_ones64 (n : Nat) : (radix-1) * ones64 n + 1 = radix^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ones64,Nat.pow_succ',← ih]
    unfold radix
    omega

theorem repeat_eq (n : Nat) : repeats n = ones64 n := by
  rw [repeats,← mul_ones64,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem lane_same {n k x : Nat} (hk : k < n) (hx : x < radix) : lane (repeats n * x) k = x := by
  rw [repeat_eq]
  induction n generalizing k with
  | zero => contradiction
  | succ n ih =>
    rw [ones64,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    cases k with
    | zero =>
      rw [lane,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
    | succ k =>
      rw [lane,Nat.pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt hx,Nat.zero_add]
      exact ih (by omega)

theorem lane_or (v w k : Nat) : lane (v ||| w) k = lane v k ||| lane w k := by
  unfold lane
  rw [show radix = 2^64 by decide,← Nat.pow_mul,Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem lane_and (v w k : Nat) : lane (v &&& w) k = lane v k &&& lane w k := by
  unfold lane
  rw [show radix = 2^64 by decide,← Nat.pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem lane_xor (v w k : Nat) : lane (v ^^^ w) k = lane v k ^^^ lane w k := by
  unfold lane
  rw [show radix = 2^64 by decide,← Nat.pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

abbrev marker := 9223372036854775808

theorem borrow {v w k : Nat} (hv : lane v k = marker) (hw : lane w k = 1) :
    lane (v-w) k < marker := by
  by_cases le : w ≤ v
  · have q := Nat.add_div (a:=v-w) (b:=w) (c:=radix^k) (Nat.pow_pos (by decide))
    rw [Nat.sub_add_cancel le] at q
    unfold lane at *
    unfold marker radix at *
    split at q <;> omega
  rw [Nat.sub_eq_zero_of_le (by omega)]
  simp [lane,marker]

theorem absent_ne {n v x k : Nat} (h : absent v n x = true) (hk : k < n) : lane v k ≠ x := by
  intro eq
  have hx : x < radix := eq ▸ (show lane v k < radix from Nat.mod_lt _ (by decide))
  let top := repeats n * marker
  let m := (v ^^^ (repeats n*x)) ||| top
  have a : lane top k = marker := lane_same hk (by decide)
  have b : lane m k = marker := by
    unfold m
    rw [lane_or,a,lane_xor,lane_same hk hx,eq,Nat.xor_self,Nat.zero_or]
  have c := borrow b (show lane (repeats n) k = 1 by simpa using lane_same hk (by decide : 1 < radix))
  have e : (m-repeats n) &&& top = top := eq_of_beq h
  have r := congrArg (fun z => lane z k) e
  change lane (_ &&& top) k = lane top k at r
  rw [lane_and,a] at r
  exact Nat.not_le_of_lt c (by rw [← r]; exact Nat.and_le_left)

end Phase2M.Coverage.Packed
