import Proof.GolayArmCompare
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

def Listed (n v x : Nat) : Prop := ∃ k < n, lane v k = x

variable {n v u d p i x y z rules w q : Nat}

theorem seed_listed {idx} (ok : buds n v u idx = true)
    {j} (hj : j ∈ slots10) (a : 1 ≤ get u j) : Listed n v (64^j) := by
  have r := List.all_eq_true.mp ok j hj
  simp only [Bool.or_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at r
  exact ⟨_,r.resolve_left (by omega)⟩

theorem pair_rule (test : triangle d p i n v u rules = true) (a : Listed n v x) (b : Listed n v y) :
    ∃ rule, mergeRule d p i n v u (x+y) rule = true := by
  obtain ⟨j,hj,rfl⟩ := a
  obtain ⟨k,hk,rfl⟩ := b
  by_cases le : k ≤ j
  · have g := List.all_eq_true.mp test j (List.mem_range.mpr hj)
    exact ⟨_,List.all_eq_true.mp g k (List.mem_range.mpr (by omega))⟩
  have g := List.all_eq_true.mp test k (List.mem_range.mpr hk)
  rw [Nat.add_comm]
  exact ⟨_,List.all_eq_true.mp g j (List.mem_range.mpr (by omega))⟩

theorem rule_close (ok : mergeRule d p i n v u q w = true)
    (valid : ∀ j, j < 10 → get q j ≤ get u j) (small : 2*(q%63) ≤ u%63)
    (sides : ∀ m, m < 1024 → broken d p i q m = false ∧ broken d p i (u-q) m = false) :
    Listed n v q := by
  unfold mergeRule at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact False.elim (Nat.not_lt_of_ge (valid (w-2048) (by omega)) (of_decide_eq_true ok))
  have a := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).resolve_left
    (fun h => Nat.not_lt_of_ge small (of_decide_eq_true h))
  split at a
  · rename_i h
    unfold rejectSide at a
    split at a
    · rename_i r; rw [(sides _ r).1] at a; contradiction
    rw [(sides (w-1024) (by omega)).2] at a; contradiction
  exact ⟨_,of_decide_eq_true (Bool.and_eq_true_iff.mp a).1,eq_of_beq (Bool.and_eq_true_iff.mp a).2⟩

theorem rule_root (ok : mergeRule d p i n v u q w = true)
    (valid : ∀ j, j < 10 → get q j ≤ get u j) (big : u%63 ≤ 2*(q%63))
    (eq : q + z = u) (a : Listed n v z) : False := by
  unfold mergeRule at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact Nat.not_lt_of_ge (valid (w-2048) (by omega)) (of_decide_eq_true ok)
  obtain ⟨k,hk,r⟩ := a
  have l := (Bool.and_eq_true_iff.mp ok).1
  simp only [Bool.or_eq_true_iff,decide_eq_true_eq] at l
  exact absent_ne (l.resolve_left (by omega)) hk (by omega)

end Phase2M.Coverage.Packed
