import Proof.GolayCensusDegrees
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! Base 64 digits. No carry can be dropped when summing a submatrix,
since even the sum of the entire symmetric matrix is only 46. -/
def cell (x i j : Nat) := get x (10*i+j)
def line (x i : Nat) := x / 64^(10*i) % 64^10

theorem digit_and (a b i : Nat) : get (a &&& b) i = (get a i &&& get b i) := by
  unfold Check.get
  rw [show (64:Nat) = 2^6 by decide,← Nat.pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem line_cell (x i j : Nat) (hj : j < 10) : get (line x i) j = cell x i j := by
  have dvd : 64^j * 64 ∣ 64^10 := by rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow 64 hj
  unfold line cell Check.get
  rw [Nat.pow_add,← Nat.div_div_eq_div_mul x,← Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ dvd,Nat.mod_mul_right_div_self]

theorem digitSum (x n : Nat) :
    x % (64^n) % 63 = sum (List.range n) (get x) % 63 := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ,app,Nat.pow_succ]
    let y := x % (64^n * 64)
    have eq : y = x % (64^n) + 64^n * get x n := by
      have u := (Nat.mod_add_div y (64^n)).symm
      unfold y at u
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),Nat.mod_mul_right_div_self] at u
      exact u
    change y % 63 = (sum (List.range n) (get x) + get x n) % 63
    rw [eq,Nat.add_mod,ih,Nat.mul_mod,Nat.pow_mod]
    simp only [show (64:Nat)%63 = 1 by decide,Nat.one_pow,
      Nat.one_mul,Nat.mod_mod,Nat.add_mod_mod,Nat.mod_add_mod]

theorem grid_sum {α : Type} (v : α → Nat) (l : List α) {s : α → Bool} :
    sum (l.filter s) v = sum l (fun i => if s i then v i else 0) := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : s i <;> simp [h,sum_cons,ih]

theorem tiled (x n : Nat) :
    sum (List.range (10*n)) (get x) =
    sum (List.range n) (fun i => sum slots10 (cell x i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,List.range_add,app,ih,List.range_succ (n:=n),app]
    simp only [sum,List.map_map,List.map_nil,List.map_cons,List.sum_cons,List.sum_nil,
      Function.comp_def,Nat.add_zero]
    rfl

theorem matrix_sum (x : Nat) : x % (64^100) % 63 = edges2 (cell x) slots10 % 63 :=
  (digitSum x (10*10)).trans (congrArg (· % 63) (tiled x 10))

theorem field_lt (x i : Nat) : get x i < 64 := Nat.mod_lt _ (by decide)

theorem field_mask (x m i : Nat) (b : Bool) (h : get m i = if b then 63 else 0) :
    get (x &&& m) i = if b then get x i else 0 := by
  rw [digit_and,h]
  cases b
  · simp
  change get x i &&& (2^6-1) = get x i
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (field_lt _ _)]

theorem group_cap {d a} (_c : Census d a) (total : volume d slots10 = 46) (i) (hi : i < 10) :
    d i ≤ 46 := by rw [← total]; exact single_term (inTen hi) _

theorem whole_sum {d a} (c : Census d a) (total : volume d slots10 = 46) :
    edges2 a slots10 = 46 :=
  (sum_eq fun i hi => c.row i (Check.mem hi)).trans total

end Phase2M.Coverage.Packed
