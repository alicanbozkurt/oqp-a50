import Proof.GolayArmReject
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short

/-! Two actual fork moves in a single group. The selected side is the
symmetric difference of these moves. Whole-group flips can expose either
that side or its complement with at most two zero edges crossing. -/

variable {rs : Grove} {m : Block} {u : Bins} {p i d w : Nat} {a b x y : Block}

def safe2 (d p i q w : Nat) :=
  bit w i || decide (measured p w + 2 * incident q w ≤ 2 * limit 2 (incident d w + q%63))

theorem internal_disjoint (nd : (a++b).Nodup) :
    add (sel a) (sel b) = sel (a++b) :=
  sel_add nd

theorem internal_nested (part : (a++x).Perm b) (nd : b.Nodup) :
    add (sel a) (sel b) = sel x := by
  have eq : sel b = sel (a++x) := by
    funext j
    simp only [sel,part.mem_iff]
  rw [eq,← sel_add (part.nodup_iff.mpr nd)]
  funext j
  simp only [add]
  cases sel a j <;> cases sel x j <;> rfl

theorem internal_pull (k : Layout rs m u) (h : accept rs m = true)
    (ma : a ∈ moves rs) (mb : b ∈ moves rs) (eq : add (sel a) (sel b) = sel x)
    {s : List Nat} (z : InBoard s) : Allowed (add (sel x) (sel (collect u s))) 2 := by
  have nd := k.cover.nodup_iff.mpr (show tags.Nodup from List.nodup_range)
  have f := flip_transport _ _ (k.perm.map sel) _ (gather_flip nd z)
  have test := (Bool.and_eq_true_iff.mp h).2
  have first := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp test _ f)).2
  have second := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp first _ mb)).2
  have q := of_decide_eq_true (List.all_eq_true.mp second _ ma)
  have same : add (sel x) (sel (collect u s)) =
      add (sel a) (add (sel b) (sel (collect u s))) := by
    rw [← eq]
    funext j
    simp only [add]
    cases sel a j <;> cases sel b j <;> cases sel (collect u s) j <;> rfl
  rw [same]
  exact q

theorem internal_side (k : Layout rs m u) (e : Matches (mult u) p) (t : tagged d p = true)
    (hw : w < 1024) (sub : x ⊆ tags) (h : x.length ≤ 46)
    (nd : (x ++ collect u (group w)).Nodup)
    (ok : Allowed (sel (x ++ collect u (group w))) 2) :
    safe2 d p i (vec u x) w = true := by
  have all : x ++ collect u (group w) ⊆ tags := by
    intro j hj
    rcases List.mem_append.mp hj with l|l
    · exact sub l
    obtain ⟨b,hb,z⟩ := List.mem_flatten.mp l
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    exact slot_sub k ((group_in w).2 _ hr) z
  have g := (allowed_iff _ _ (by decide : 2 ≤ 3)).mp ok
  have a := paired_internal nd
  rw [link_add,link_app,link_app,links paired (collect _ _) x] at a
  rw [pop_selected nd all,List.length_append,mass_collect,Nat.add_comm x.length] at g
  have q := measured_le e hw
  have r := incident_vec k sub h hw
  rw [safe2,incident_degree k e t hw,vec_size k sub h]
  apply Bool.or_eq_true_iff.mpr
  right
  apply decide_eq_true
  omega

theorem internal_flip {l c : Block} (part : (x++y).Perm l) (nd : (l++c).Nodup)
    (t : Allowed (add (sel x) (sel c)) 2)
    (r : Allowed (add (sel x) (sel (l++c))) 2) :
    ((x++c).Nodup ∧ Allowed (sel (x++c)) 2) ∧ ((y++c).Nodup ∧ Allowed (sel (y++c)) 2) := by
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

theorem internal_pair (k : Layout rs m u) (h : accept rs m = true) (e : Matches (mult u) p)
    (t : tagged d p = true) (hi : i < 10)
    (ma : a ∈ moves rs) (mb : b ∈ moves rs) (eq : add (sel a) (sel b) = sel x)
    (part : (x++y).Perm (u i)) (hw : w < 1024) :
    safe2 d p i (vec u x) w = true ∧ safe2 d p i (vec u y) w = true := by
  by_cases b : bit w i = true
  · simp only [safe2,b,Bool.true_or,and_self]
  have z : InBoard (i :: group w) :=
    ⟨List.nodup_cons.mpr ⟨fun q => b (List.mem_filter.mp q).2,(group_in w).1⟩,
      fun j hj => (List.mem_cons.mp hj).elim (fun v => v.symm ▸ hi) ((group_in w).2 j)⟩
  have collect_cons : collect u (i::group w) = u i ++ collect u (group w) := by
    simp only [collect,List.map_cons,List.flatten_cons]
  have nd := nodup_collect (k.cover.nodup_iff.mpr (show tags.Nodup from List.nodup_range)) z.1 z.2
  have r := internal_pull k h ma mb eq z
  rw [collect_cons] at nd r
  obtain ⟨⟨xc,q⟩,yc,s⟩ := internal_flip part nd (internal_pull k h ma mb eq (group_in w)) r
  have sub : x ++ y ⊆ tags := fun _ hi' => slot_sub k hi (part.subset hi')
  have le := slot_bound k hi
  have len := part.length_eq
  rw [List.length_append] at len
  exact ⟨internal_side k e t hw (x:=x) (fun _ hx => sub (List.mem_append_left _ hx)) (by omega) xc q,
    internal_side k e t hw (x:=y) (fun _ hy => sub (List.mem_append_right _ hy)) (by omega) yc s⟩

end Phase2M.Coverage.Packed
