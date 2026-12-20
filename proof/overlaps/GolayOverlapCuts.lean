import Proof.GolayOverlapTests
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get)

/-! Scalar bounds hold for every pair of actual arms, including tips.
Only the cut inequalities require the corresponding moves in the cube. -/

variable {rs : Grove} {m : Block} {u : Bins} {i j d p w : Nat} {a b : Limb}

private theorem tips_clear (k : Layout rs m u) (hi : i < 10)
    (r : RealArm rs u i a) : a.tips.Nodup := by
  have nd := k.cover.nodup_iff.mpr (show tags.Nodup from List.nodup_range)
  have one : (u i).Nodup := by
    simpa [collect] using nodup_collect (s:=[i]) nd (by simp) (by simp [hi])
  exact r.sub.nodup one

private theorem tips_size (k : Layout rs m u) (hi : i < 10)
    (r : RealArm rs u i a) : vec u a.tips % 63 = a.size := by
  obtain ⟨_,part⟩ := remainder_of_sublist r.sub
  obtain ⟨s,n⟩ := piece_bounds k hi part
  rw [vec_size k s n,tips_length]

private theorem apart_test (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true)
    (hi : i < 10) (ra : RealArm rs u i a) (rb : RealArm rs u i b)
    (away : Apart a b) (hw : w < 1024) :
    ownTest d p i (vec u a.tips) (vec u b.tips) w false = true := by
  have nd : (a.tips ++ b.tips).Nodup := List.nodup_append.mpr
    ⟨tips_clear k hi ra,tips_clear k hi rb,fun v hv _ hq eq => away v hv (eq.symm ▸ hq)⟩
  have sub : a.tips ++ b.tips ⊆ u i := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun ha => ra.sub.subset ha)
      (fun hb => rb.sub.subset hb)
  simp only [ownTest,Bool.false_eq_true,ite_false,Bool.and_eq_true_iff,
    List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · obtain ⟨_,part⟩ := remainder_of_subset nd sub
    obtain ⟨s,len⟩ := piece_bounds k hi part
    intro j hj
    have q := piece_le k e hi part j (Check.mem hj)
    rw [vec_field k s len (Check.mem hj),into,link_add] at q
    rw [List.length_append] at len
    rw [vec_field k (x:=a.tips) (fun _ hx => s (List.mem_append_left _ hx))
          (by omega) (Check.mem hj),
        vec_field k (x:=b.tips) (fun _ hx => s (List.mem_append_right _ hx))
          (by omega) (Check.mem hj)]
    exact q
  rw [tips_size k hi ra,tips_size k hi rb]
  by_cases sm : a.size ≤ 1 ∨ b.size ≤ 1
  · exact .inl sm
  exact .inr (within_disjoint k h e t hi (ra.mv (by omega)) (rb.mv (by omega))
    nd sub hw).2

private theorem under_test (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true)
    (hi : i < 10) (ra : RealArm rs u i a) (rb : RealArm rs u i b)
    (below : Under a b) (hw : w < 1024) :
    vec u b.tips % 63 < vec u a.tips % 63 ∧
    ownTest d p i (vec u a.tips) (vec u b.tips) w true = true := by
  have nd := tips_clear k hi ra
  have strict : b.tips.length < a.tips.length := by
    rw [tips_length,tips_length]
    exact below.small
  simp only [ownTest,ite_true,Bool.and_eq_true_iff,List.all_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,tips_size k hi ra,tips_size k hi rb]
  refine ⟨below.small,?_,?_⟩
  · obtain ⟨_,split⟩ := remainder_of_sublist below.1.tips
    obtain ⟨_,part⟩ := remainder_of_sublist ra.sub
    obtain ⟨s,len⟩ := piece_bounds k hi part
    intro j hj
    rw [vec_field k (x:=b.tips) (fun _ hx => s (below.1.tips.subset hx))
          (by omega) (Check.mem hj),
        vec_field k s len (Check.mem hj),into,into,← link_perm _ _ split,link_add]
    exact Nat.le_add_right _ _
  by_cases sm : a.size ≤ 1 ∨ b.size ≤ 1
  · exact .inl sm
  exact .inr (within_nested k h e t hi (ra.mv (by omega)) (rb.mv (by omega))
    ra.sub.subset below.1.tips.subset nd strict hw).2

private theorem arm_cap (k : Layout rs m u) (h : accept rs m = true)
    (hi : i < 10) (hj : j < 10) (ra : RealArm rs u i a) :
    get (vec u a.tips) j ≤ 25 := by
  obtain ⟨_,part⟩ := remainder_of_sublist ra.sub
  obtain ⟨s,len⟩ := piece_bounds k hi part
  have v := single_term (inTen hj) (into u a.tips)
  rw [part_sum k s] at v
  rw [vec_field k s len hj]
  have r := ra.sub.length_le
  obtain ⟨tree,ht,eq,_⟩ := ra
  have limit := (cap_degree h).1 tree ht
  rw [real_leaves eq] at limit
  exact Nat.le_trans v (Nat.le_trans r limit)

theorem cut_laws (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (G : Library) :
    CutLaws (actual rs u G d p) G d p := by
  constructor
  · rintro i x y w hw ⟨a,b,⟨va,ra,xa⟩,⟨_,rb,yb⟩,away⟩
    rw [xa.2,yb.2]
    exact apart_test k h e t va.small ra rb away hw
  · rintro i x y w hw ⟨a,b,⟨va,ra,xa⟩,⟨_,rb,yb⟩,below⟩
    rw [xa.2,yb.2]
    exact under_test k h e t va.small ra rb below hw
  rintro i x j y z w hw ⟨ne,a,b,⟨va,ra,xa⟩,⟨vb,rb,yb⟩,rfl⟩
  dsimp only
  rw [xa.2,yb.2]
  have hi := va.small
  have hj := vb.small
  obtain ⟨_,px⟩ := remainder_of_sublist ra.sub
  obtain ⟨_,py⟩ := remainder_of_sublist rb.sub
  refine ⟨?_,crossRange_ok k e hi hj px py,?_⟩
  · obtain ⟨aj,_,_⟩ := cross_split k e hi hj px py
    have cap := arm_cap k h hi hj ra
    omega
  intro sa sb
  rw [tips_size k hi ra] at sa
  rw [tips_size k hj rb] at sb
  exact crossTest_ok k h e t hw hi hj ne px py (ra.mv sa) (rb.mv sb)

end Phase2M.Coverage.Packed
