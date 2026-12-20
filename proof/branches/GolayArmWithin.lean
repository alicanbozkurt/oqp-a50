import Proof.GolayArmInternal
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get)

/-!
A disjoint pair of actual fork cuts exposes their union. When one
contains the other it exposes the difference. The packed integer
operations below are genuine coordinatewise sums and differences.
-/

variable {rs : Grove} {m : Block} {u : Bins} {p i d w : Nat} {a b x y : Block}

theorem remainder_of_subset (nd : a.Nodup) (sub : a ⊆ b) :
    ∃ x, (a++x).Perm b := by
  induction a generalizing b with
  | nil => exact ⟨b,List.Perm.refl _⟩
  | cons v a ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (sub List.mem_cons_self)
    have rest : a ⊆ l++r := by
      intro j hj
      have vj := sub (List.mem_cons_of_mem v hj)
      rcases List.mem_append.mp vj with t|t
      · exact List.mem_append_left _ t
      rcases List.mem_cons.mp t with rfl|z
      · exact False.elim ((List.nodup_cons.mp nd).1 hj)
      exact List.mem_append_right _ z
    obtain ⟨x,q⟩ := ih (List.nodup_cons.mp nd).2 rest
    exact ⟨x,(List.Perm.cons v q).trans List.perm_middle.symm⟩

theorem within_fork {l : Limb} (a : Block) (h : a ∈ l.forks) : a.Sublist l.tips := by
  induction l with
  | tip x => simp [Limb.forks] at h
  | fork r s hr hs =>
    rw [Limb.tips]
    rcases List.mem_cons.mp h with rfl|z
    · exact List.Sublist.refl _
    rcases List.mem_append.mp z with z|z
    · exact (hr z).trans (List.sublist_append_left _ _)
    exact (hs z).trans (List.sublist_append_right _ _)

theorem within_move_nd (h : accept rs m = true) (ma : a ∈ moves rs) : a.Nodup := by
  have base : (parade rs ++ m).Perm tags := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).2
  have nd := (List.nodup_append.mp (base.nodup_iff.mpr List.nodup_range)).1
  obtain ⟨r,hr,mv⟩ := List.mem_flatMap.mp ma
  obtain ⟨l,hl,q⟩ := List.mem_flatMap.mp mv
  exact (within_fork a q).nodup ((slice Limb.tips hl).nodup ((slice army hr).nodup nd))

theorem within_disjoint (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (hi : i < 10)
    (ma : a ∈ moves rs) (mb : b ∈ moves rs) (nd : (a++b).Nodup)
    (sub : a++b ⊆ u i) (hw : w < 1024) :
    (∀ j, j < 10 → get (vec u a) j + get (vec u b) j ≤ get (line p i) j) ∧
    safe2 d p i (vec u a + vec u b) w = true ∧
    safe2 d p i (line p i - (vec u a + vec u b)) w = true := by
  obtain ⟨y,part⟩ := remainder_of_subset nd sub
  have result := internal_pair k h e t hi ma mb (internal_disjoint nd) part hw
  have full := vec_perm u part
  rw [vec_join,vec_join,vec_line e hi] at full
  have rem : line p i - (vec u a + vec u b) = vec u y := by omega
  rw [rem,← vec_join]
  refine ⟨?_,result⟩
  obtain ⟨s,len⟩ := piece_bounds k hi part
  rw [List.length_append] at len
  intro j hj
  have q := piece_le k e hi part j hj
  rw [vec_field k s (by rw [List.length_append]; omega) hj,into,link_add] at q
  rw [vec_field k (x:=a) (fun _ hx => s (List.mem_append_left _ hx)) (by omega) hj,
      vec_field k (x:=b) (fun _ hx => s (List.mem_append_right _ hx)) (by omega) hj]
  exact q

theorem within_nested (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (hi : i < 10)
    (ma : a ∈ moves rs) (mb : b ∈ moves rs) (big : a ⊆ u i) (little : b ⊆ a)
    (nd : a.Nodup) (strict : b.length < a.length) (hw : w < 1024) :
    (∀ j, j < 10 → get (vec u b) j ≤ get (vec u a) j) ∧
    safe2 d p i (vec u a - vec u b) w = true ∧
    safe2 d p i (line p i - (vec u a - vec u b)) w = true := by
  obtain ⟨x,split⟩ := remainder_of_subset (within_move_nd h mb) little
  have nx := (List.nodup_append.mp (split.nodup_iff.mpr nd)).2.1
  have sub : x ⊆ u i := fun _ hx => big (split.subset (List.mem_append_right _ hx))
  obtain ⟨y,part⟩ := remainder_of_subset nx sub
  have result := internal_pair k h e t hi mb ma (internal_nested split nd) part hw
  have full := vec_perm u part
  rw [vec_join,vec_line e hi] at full
  have halves := vec_perm u split
  rw [vec_join] at halves
  have diff : vec u a - vec u b = vec u x := by omega
  have rem : line p i - vec u x = vec u y := by omega
  rw [diff,rem]
  refine ⟨?_,result⟩
  obtain ⟨_,piece⟩ := remainder_of_subset nd big
  obtain ⟨s,len⟩ := piece_bounds k hi piece
  intro j hj
  rw [vec_field k (x:=b) (fun _ hx => s (little hx)) (Nat.le_trans (Nat.le_of_lt strict) len) hj,
    vec_field k s len hj,into,into,← link_perm _ _ split,link_add]
  exact Nat.le_add_right _ _

end Phase2M.Coverage.Packed
