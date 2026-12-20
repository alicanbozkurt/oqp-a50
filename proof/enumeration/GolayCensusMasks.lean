import Proof.GolayCensusPacking
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! Two five-bit lookups expand a set of slots. The tables contain only
the bit masks, independent of the degrees, graph, and certificates. -/

def bit (w i : Nat) : Bool := w / 2^i % 2 == 1
def group (w : Nat) := slots10.filter (bit w)
def five (v : Nat) := (0xfffffffffffffc0ffffc0ffffff000fff03fffffc0fc0fff000ffffc0000fc0ffffff03ffc0fc0fc0fff03f000fc003ffff000fc0fc0000fff00000003fffffc0ffffc003ffc0fc0fff00003f03ffc0fc0fc003f000fc0fc0000000ffffc003ffc0000fc0fc003f00000003ffc0000fc0000000fc0000000 >>> (30*v)) % 2^30
def rows5 (v : Nat) := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffff000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffff000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000fffffffffffffff000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000ffffffffffffffffffffffffffffff000000000000000fffffffffffffff000000000000000fffffffffffffff000000000000000ffffffffffffffffffffffffffffff000000000000000fffffffffffffff000000000000000000000000000000fffffffffffffff000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000fffffffffffffff000000000000000fffffffffffffff000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000fffffffffffffff000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000fffffffffffffff000000000000000ffffffffffffffffffffffffffffff000000000000000fffffffffffffff000000000000000fffffffffffffff000000000000000000000000000000fffffffffffffff000000000000000000000000000000fffffffffffffff000000000000000fffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000fffffffffffffff000000000000000fffffffffffffff000000000000000000000000000000fffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000fffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (300*v)) % 2^300
def band (w : Nat) := five (w%32) + 2^30 * five (w/32)
def slab (w : Nat) := rows5 (w%32) + 2^300 * rows5 (w/32)
def box (w : Nat) := slab w &&& (band w * 3599131035634557109370179356464777721185040172599557875884790285230504624460009410426123277303775073380291315348792366565321201192683682011312706223655389583376385)
def flags (w : Nat) :=
  slots10.all fun i =>
    get (band w) i == (if bit w i then 63 else 0) &&
    slots10.all fun j => cell (box w) i j == (if bit w i && bit w j then 63 else 0)

set_option maxRecDepth 20000
set_option maxHeartbeats 120000000

theorem flags_checked : (List.range 1024).all flags = true := by decide +kernel

theorem member_flags {i w} (hi : i < 10) (hw : w < 1024) :
    get (band w) i = (if bit w i then 63 else 0) ∧
    ∀ j ∈ slots10, cell (box w) i j = if bit w i && bit w j then 63 else 0 := by
  have p := List.all_eq_true.mp flags_checked w (List.mem_range.mpr hw)
  simpa only [Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true] using
    (List.all_eq_true.mp p i (inTen hi))

theorem group_in (w : Nat) : InBoard (group w) :=
  ⟨(show slots10.Nodup by decide).filter _, fun _ hi => Check.mem (List.mem_filter.mp hi).1⟩

theorem sum_band {w} (hw : w < 1024) (x : Nat) :
    (x &&& band w) % (64^10) % 63 = volume (get x) (group w) % 63 := by
  rw [digitSum,volume,group,grid_sum]
  exact congrArg (· % 63) (sum_eq fun i hi =>
    field_mask x _ i _ (member_flags (List.mem_range.mp hi) hw).1)

theorem sum_box {w} (hw : w < 1024) (x : Nat) :
    (x &&& box w) % (64^100) % 63 = edges2 (cell x) (group w) % 63 := by
  rw [matrix_sum,edges2,edges2,group,grid_sum]
  apply congrArg (· % 63)
  apply sum_eq
  intro i hi
  have a := (member_flags (Check.mem hi) hw).2
  by_cases h : bit w i = true
  · rw [ite_eq_left h,grid_sum]
    exact sum_eq fun j hj => field_mask x _ _ _ (by simpa only [h,Bool.true_and,cell] using a j hj)
  rw [ite_eq_right h,← sum0 slots10]
  apply sum_eq
  intro j hj
  rw [cell,digit_and,show get (box w) (10*i+j) = 0 by simpa [cell,h] using a j hj,Nat.and_zero]

end Phase2M.Coverage.Packed
