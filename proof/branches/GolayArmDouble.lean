import Proof.GolayArmReject
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get)

/-! Two actual pendant cuts, with optional complements and a disjoint
union of whole groups. The internal contribution of their joint side
retains both directed incidences of each link between the trees. -/

variable {rs : Grove} {m : Block} {u : Bins} {p i j d w : Nat}
variable {x y a b : Block}

theorem double_bound (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (hw : w < 1024)
    (sub : x ⊆ tags) (nd : (x ++ collect u (group w)).Nodup)
    (valid : Allowed (sel (x ++ collect u (group w))) 2) :
    measured p w + 2 * incident (vec u x) w + link paired x x ≤
      2 * limit 2 (incident d w + vec u x % 63) := by
  have cover : (parade rs ++ m).Perm tags :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).2
  have len : x.length ≤ 46 := by
    have le := (List.nodup_append.mp nd).1.length_le_of_subset
      (show x ⊆ parade rs ++ m from fun _ hx => cover.symm.subset (sub hx))
    rw [cover.length_eq] at le
    exact le
  have all : x ++ collect u (group w) ⊆ tags := by
    intro j hj
    rcases List.mem_append.mp hj with l|l
    · exact sub l
    obtain ⟨b,hb,z⟩ := List.mem_flatten.mp l
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    exact slot_sub k ((group_in w).2 _ hr) z
  have g := (allowed_iff _ _ (by decide : 2 ≤ 3)).mp valid
  have z := paired_internal nd
  rw [link_add,link_app,link_app,links paired (collect _ _) x] at z
  rw [pop_selected nd all,List.length_append,mass_collect,Nat.add_comm x.length] at g
  have q := measured_le e hw
  have r := incident_vec k sub len hw
  rw [incident_degree k e t hw,vec_size k sub len]
  omega

theorem two_flip (k : Layout rs m u) (h : accept rs m = true)
    (ma : a ∈ moves rs) (mb : b ∈ moves rs) {s : List Nat} (g : InBoard s) :
    Allowed (add (sel b) (add (sel a) (sel (collect u s)))) 2 := by
  have nd := k.cover.nodup_iff.mpr (show tags.Nodup from List.nodup_range)
  have f := flip_transport _ _ (k.perm.map sel) _ (gather_flip nd g)
  have test := (Bool.and_eq_true_iff.mp h).2
  have one := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp test _ f)).2
  have two := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp one _ ma)).2
  exact of_decide_eq_true (List.all_eq_true.mp two _ mb)

private theorem switch_side {l c : Block} (part : (x ++ y).Perm l)
    (nd : (l ++ c).Nodup) :
    add (sel y) (sel (l ++ c)) = add (sel x) (sel c) := by
  have alone := (List.nodup_append.mp ((part.append_right c).nodup_iff.mpr nd)).1
  have eq : sel l = sel (x ++ y) := by
    funext j
    simp only [sel,part.mem_iff]
  rw [← sel_add nd,eq,← sel_add alone]
  funext j
  simp only [add]
  cases sel x j <;> cases sel y j <;> cases sel c j <;> rfl

private theorem swap_flips (f g z : Paint) :
    add f (add g z) = add g (add f z) := by
  funext j
  simp only [add]
  cases f j <;> cases g j <;> cases z j <;> rfl

private theorem board_push {s : List Nat} (g : InBoard s) (hi : i < 10) (no : i ∉ s) :
    InBoard (i :: s) :=
  ⟨List.nodup_cons.mpr ⟨no,g.1⟩,
    fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ hi) (g.2 j)⟩

private theorem collect_push (u : Bins) (i : Nat) (s : List Nat) :
    collect u (i :: s) = u i ++ collect u s := by
  simp only [collect,List.map_cons,List.flatten_cons]

private theorem board_clear (k : Layout rs m u) {s : List Nat} (g : InBoard s) :
    (collect u s).Nodup :=
  nodup_collect (k.cover.nodup_iff.mpr (show tags.Nodup from List.nodup_range)) g.1 g.2

variable {x' y' : Block}

private theorem first_side (k : Layout rs m u) (h : accept rs m = true)
    (px : (x ++ x').Perm (u i)) (mx : x ∈ moves rs ∨ x' ∈ moves rs) (mb : b ∈ moves rs)
    {s : List Nat} (g : InBoard s) (z : InBoard (i :: s)) :
    Allowed (add (sel b) (add (sel x) (sel (collect u s)))) 2 := by
  rcases mx with a|a
  · exact two_flip k h a mb g
  have v := two_flip k h a mb z
  have nd := board_clear k z
  rw [collect_push] at v nd
  rw [switch_side px nd] at v
  exact v

theorem both_selected (k : Layout rs m u) (h : accept rs m = true)
    (hi : i < 10) (hj : j < 10) (ne : i ≠ j)
    (bi : bit w i = false) (bj : bit w j = false)
    (px : (x ++ x').Perm (u i)) (py : (y ++ y').Perm (u j))
    (mx : x ∈ moves rs ∨ x' ∈ moves rs) (my : y ∈ moves rs ∨ y' ∈ moves rs) :
    ((x ++ y) ++ collect u (group w)).Nodup ∧
    Allowed (sel ((x ++ y) ++ collect u (group w))) 2 := by
  have noI : i ∉ group w := fun v => Bool.noConfusion (bi.symm.trans (List.mem_filter.mp v).2)
  have noJ : j ∉ group w := fun v => Bool.noConfusion (bj.symm.trans (List.mem_filter.mp v).2)
  have g := group_in w
  have gi := board_push g hi noI
  have gj := board_push g hj noJ
  have gij := board_push gj hi (by simp [ne,noI])
  have nd := board_clear k gij
  rw [collect_push,collect_push] at nd
  have full := (px.append (py.append_right _)).nodup_iff.mpr nd
  have sm := ((List.sublist_append_left x x').append
    ((List.sublist_append_left y y').append_right (collect u (group w)))).nodup full
  rw [← List.append_assoc] at sm
  refine ⟨sm,?_⟩
  have ok : Allowed (add (sel y) (add (sel x) (sel (collect u (group w))))) 2 := by
    rcases my with b|b
    · exact first_side k h px mx b g gi
    have r := first_side k h px mx b gj gij
    have c := board_clear k gj
    rw [collect_push] at r c
    rw [swap_flips,switch_side py c,swap_flips] at r
    exact r
  rw [← sel_add sm,← sel_add (List.nodup_append.mp sm).1]
  have eq (f g z : Paint) : add (add f g) z = add g (add f z) := by
    funext q
    simp only [add]
    cases f q <;> cases g q <;> cases z q <;> rfl
  rw [eq]
  exact ok

theorem cross_add (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (hw : w < 1024)
    (hi : i < 10) (hj : j < 10) (ne : i ≠ j)
    (bi : bit w i = false) (bj : bit w j = false)
    (px : (x ++ x').Perm (u i)) (py : (y ++ y').Perm (u j))
    (mx : x ∈ moves rs ∨ x' ∈ moves rs) (my : y ∈ moves rs ∨ y' ∈ moves rs) :
    measured p w + 2 * incident (vec u x) w + 2 * incident (vec u y) w +
        2 * link paired x y ≤
      2 * limit 2 (incident d w + vec u x % 63 + vec u y % 63) := by
  obtain ⟨nd,v⟩ := both_selected k h hi hj ne bi bj px py mx my
  obtain ⟨sx,lx⟩ := piece_bounds k hi px
  obtain ⟨sy,ly⟩ := piece_bounds k hj py
  have all : (x ++ y) ++ collect u (group w) ⊆ tags := by
    intro j hj
    rcases List.mem_append.mp hj with l|l
    · exact (List.mem_append.mp l).elim (fun hx => sx hx) (fun hy => sy hy)
    obtain ⟨b,hb,z⟩ := List.mem_flatten.mp l
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    exact slot_sub k ((group_in w).2 _ hr) z
  have g := (allowed_iff _ _ (by decide : 2 ≤ 3)).mp v
  have z := paired_internal nd
  simp only [link_add,link_app] at z
  rw [links paired (collect _ _) x,links paired (collect _ _) y,links paired y x] at z
  rw [pop_selected nd all,List.length_append,List.length_append,mass_collect,
    Nat.add_comm (x.length + y.length),← Nat.add_assoc] at g
  have q := measured_le e hw
  have r := incident_vec k sx lx hw
  have s := incident_vec k sy ly hw
  rw [incident_degree k e t hw,vec_size k sx lx,vec_size k sy ly]
  omega

theorem cross_bound (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (hw : w < 1024)
    (hi : i < 10) (hj : j < 10) (ne : i ≠ j)
    (bi : bit w i = false) (bj : bit w j = false)
    (px : (x ++ x').Perm (u i)) (py : (y ++ y').Perm (u j))
    (mx : x ∈ moves rs ∨ x' ∈ moves rs) (my : y ∈ moves rs ∨ y' ∈ moves rs) :
    2 * link paired x y ≤ 2 * limit 2 (incident d w + vec u x % 63 + vec u y % 63) -
      (measured p w + 2 * incident (vec u x) w + 2 * incident (vec u y) w) := by
  have b := cross_add k h e t hw hi hj ne bi bj px py mx my
  omega

theorem cross_four (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (hw : w < 1024)
    (hi : i < 10) (hj : j < 10) (ne : i ≠ j)
    (bi : bit w i = false) (bj : bit w j = false)
    (px : (x ++ x').Perm (u i)) (py : (y ++ y').Perm (u j))
    (ma : x ∈ moves rs) (mb : y ∈ moves rs) :
    let ok (a b : Block) :=
      measured p w + 2 * incident (vec u a) w + 2 * incident (vec u b) w +
          2 * link paired a b ≤
        2 * limit 2 (incident d w + vec u a % 63 + vec u b % 63)
    ok x y ∧ ok x y' ∧ ok x' y ∧ ok x' y' := by
  have ax : (x' ++ x).Perm (u i) := List.perm_append_comm.trans px
  have ay : (y' ++ y).Perm (u j) := List.perm_append_comm.trans py
  exact ⟨cross_add k h e t hw hi hj ne bi bj px py (.inl ma) (.inl mb),
    cross_add k h e t hw hi hj ne bi bj px ay (.inl ma) (.inr mb),
    cross_add k h e t hw hi hj ne bi bj ax py (.inr ma) (.inl mb),
    cross_add k h e t hw hi hj ne bi bj ax ay (.inr ma) (.inr mb)⟩

theorem cross_split (k : Layout rs m u) (e : Matches (mult u) p)
    (hi : i < 10) (hj : j < 10)
    (px : (x ++ x').Perm (u i)) (py : (y ++ y').Perm (u j)) :
    get (vec u x) j = link paired x y + link paired x y' ∧
    get (vec u y) i = link paired x y + link paired x' y ∧
    cell p i j = link paired x y + link paired x y' + link paired x' y +
      link paired x' y' := by
  obtain ⟨sx,lx⟩ := piece_bounds k hi px
  obtain ⟨sy,ly⟩ := piece_bounds k hj py
  refine ⟨?_,?_,?_⟩
  · rw [vec_field k sx lx hj,into,links,← link_perm _ _ py,link_add,
      links paired y x,links paired y' x]
  · rw [vec_field k sy ly hi,into,links,← link_perm _ _ px,link_add]
  rw [e i j hi hj,mult,← link_perm _ _ px,links,← link_perm _ _ py]
  simp only [link_add,link_app]
  rw [links paired y x,links paired y' x,links paired y x',links paired y' x']
  omega

theorem cross_entries (k : Layout rs m u) (e : Matches (mult u) p)
    (hi : i < 10) (hj : j < 10)
    (px : (x ++ x').Perm (u i)) (py : (y ++ y').Perm (u j)) :
    let r := link paired x y
    let a := get (vec u x) j
    let b := get (vec u y) i
    link paired x y = r ∧ link paired x y' = a - r ∧ link paired x' y = b - r ∧
      link paired x' y' = cell p i j + r - (a + b) := by
  obtain ⟨aj,bi,total⟩ := cross_split k e hi hj px py
  exact ⟨rfl,by omega,by omega,by omega⟩

end Phase2M.Coverage.Packed
