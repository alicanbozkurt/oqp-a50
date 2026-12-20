import Proof.GolayArmVector
import Proof.GolayArmBook
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! A disjoint union of whole groups and a pendant side. We drop only
the nonnegative internal contribution of the side, and check both
orientations by including or omitting its parent group. -/

variable {rs : Grove} {m : Block} {u : Bins} {p i d w : Nat} {x y : Block}

theorem digit_degrees (k : Layout rs m u) (e : Matches (mult u) p) (t : tagged d p = true)
    (hi : i < 10) : get d i = sizes u i :=
  (eq_of_beq (List.all_eq_true.mp t i (inTen hi))).trans (line_size k e hi)

theorem incident_degree (k : Layout rs m u) (e : Matches (mult u) p) (t : tagged d p = true)
    (hw : w < 1024) : incident d w = volume (sizes u) (group w) := by
  have eq (s) (h : InBoard s) : volume (get d) s = volume (sizes u) s :=
    sum_eq fun j hj => digit_degrees k e t (h.2 j hj)
  have small : volume (sizes u) (group w) ≤ 46 := by
    rw [← layout_total k,volume,volume,group,grid_sum]
    apply sum_le
    intro j _
    split <;> omega
  rw [incident,sum_band hw,eq _ (group_in w),Nat.mod_eq_of_lt (by omega)]

theorem incident_vec (k : Layout rs m u) (sub : x ⊆ tags) (h : x.length ≤ 46) (hw : w < 1024) :
    incident (vec u x) w ≤ link paired x (collect u (group w)) := by
  rw [incident,sum_band hw,collect_link]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_of_eq
    (sum_eq fun _ hj => vec_field k sub h ((group_in w).2 _ hj)))

theorem measured_le (e : Matches (mult u) p) (hw : w < 1024) :
    measured p w ≤ link paired (collect u (group w)) (collect u (group w)) := by
  rw [measured,sum_box hw,mult_collect]
  have h := (group_in w).2
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_of_eq
    (sum_eq fun _ hi => sum_eq fun _ hj => e _ _ (h _ hi) (h _ hj)))

theorem break_false (k : Layout rs m u) (e : Matches (mult u) p) (t : tagged d p = true)
    (hw : w < 1024) (sub : x ⊆ tags) (h : x.length ≤ 46)
    (nd : (x ++ collect u (group w)).Nodup)
    (ok : Allowed (sel (x ++ collect u (group w))) 1) :
    broken d p i (vec u x) w = false := by
  have all : x ++ collect u (group w) ⊆ tags := by
    intro j hj
    rcases List.mem_append.mp hj with l|l
    · exact sub l
    obtain ⟨b,hb,z⟩ := List.mem_flatten.mp l
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    exact slot_sub k ((group_in w).2 _ hr) z
  have g := (allowed_iff _ _ (by decide : 1 ≤ 3)).mp ok
  have a := paired_internal nd
  rw [link_add,link_app,link_app,links paired (collect _ _) x] at a
  rw [pop_selected nd all,List.length_append,mass_collect,Nat.add_comm x.length] at g
  have q := measured_le e hw
  have r := incident_vec k sub h hw
  rw [broken,incident_degree k e t hw,vec_size k sub h]
  simp only [Bool.and_eq_false_imp,decide_eq_false_iff_not]
  omega

theorem sel_add {x y : Block} (nd : (x++y).Nodup) :
    add (sel x) (sel y) = sel (x++y) := by
  funext i
  by_cases hi : i ∈ x
  · have no : i ∉ y := fun z => (List.nodup_append.mp nd).2.2 i hi i z rfl
    simp [add,sel,hi,no]
  simp [add,sel,hi]

theorem pull_side (k : Layout rs m u) (h : accept rs m = true) (mv : x ∈ moves rs)
    {s : List Nat} (b : InBoard s) : Allowed (add (sel x) (sel (collect u s))) 1 := by
  have nd := k.cover.nodup_iff.mpr (show tags.Nodup from List.nodup_range)
  have f := flip_transport _ _ (k.perm.map sel) _ (gather_flip nd b)
  have test := (Bool.and_eq_true_iff.mp h).2
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp test _ f)).2 _ mv)).1


theorem flip_rest {l c : Block} (part : (x++y).Perm l) (nd : (l++c).Nodup)
    (t : Allowed (add (sel x) (sel c)) 1)
    (r : Allowed (add (sel x) (sel (l++c))) 1) :
    ((x++c).Nodup ∧ Allowed (sel (x++c)) 1) ∧ ((y++c).Nodup ∧ Allowed (sel (y++c)) 1) := by
  have joint := (part.append_right c).nodup_iff.mpr nd
  have alone := (List.nodup_append.mp joint).1
  have xc := ((List.sublist_append_left x y).append_right c).nodup joint
  have yc := ((List.sublist_append_right x y).append_right c).nodup joint
  have eq : sel l = sel (x++y) := by
    funext j
    simp only [sel,part.mem_iff]
  have eq2 : add (sel x) (sel (l++c)) = sel (y++c) := by
    rw [← sel_add nd,eq,← sel_add alone,← sel_add yc]
    funext j
    simp only [add]
    cases sel x j <;> cases sel y j <;> cases sel c j <;> rfl
  rw [eq2] at r
  rw [sel_add xc] at t
  exact ⟨⟨xc,t⟩,yc,r⟩

theorem both_sides (k : Layout rs m u) (h : accept rs m = true) (e : Matches (mult u) p)
    (t : tagged d p = true) (hi : i < 10) (mv : x ∈ moves rs)
    (part : (x++y).Perm (u i)) (hw : w < 1024) :
    broken d p i (vec u x) w = false ∧ broken d p i (vec u y) w = false := by
  by_cases b : bit w i = true
  · simp only [broken,b,Bool.not_true,Bool.false_and,and_self]
  have z : InBoard (i :: group w) :=
    ⟨List.nodup_cons.mpr ⟨fun q => b (List.mem_filter.mp q).2,(group_in w).1⟩,
      fun j hj => (List.mem_cons.mp hj).elim (fun v => v.symm ▸ hi) ((group_in w).2 j)⟩
  have eq : collect u (i::group w) = u i ++ collect u (group w) := by
    simp only [collect,List.map_cons,List.flatten_cons]
  have nd := nodup_collect (k.cover.nodup_iff.mpr (show tags.Nodup from List.nodup_range)) z.1 z.2
  have r := pull_side k h mv z
  rw [eq] at nd r
  obtain ⟨⟨xc,q⟩,yc,s⟩ := flip_rest part nd (pull_side k h mv (group_in w)) r
  have sub : x ++ y ⊆ tags := fun _ hi' => slot_sub k hi (part.subset hi')
  have le := slot_bound k hi
  have len := part.length_eq
  rw [List.length_append] at len
  exact ⟨break_false k e t hw (x:=x) (fun _ hx => sub (List.mem_append_left _ hx)) (by omega) xc q,
    break_false k e t hw (x:=y) (fun _ hy => sub (List.mem_append_right _ hy)) (by omega) yc s⟩

end Phase2M.Coverage.Packed
