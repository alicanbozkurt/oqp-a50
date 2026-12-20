import Proof.GolayForestCounts
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! A small negative proof object. Give a component and one bad whole
flip per possible pair of sibling leaves. This method does not require
enumerating any of the trees or choosing an orientation of a split. -/

theorem has_twins (a : Limb) : a.size = 1 ∨
    ∃ x y, [x,y] ∈ a.forks ∧ [x,y].Sublist a.tips := by
  induction a with
  | tip i => exact .inl rfl
  | fork a b ha hb =>
    right
    rw [Limb.forks,Limb.tips]
    rcases ha with ha|⟨x,y,u,v⟩
    · rcases hb with hb|⟨x,y,u,v⟩
      · have tip (t : Limb) (l : t.size = 1) : ∃ i, t = .tip i := by
          cases t with
          | tip i => exact ⟨_,rfl⟩
          | fork a b =>
            have := positive a
            have := positive b
            rw [Limb.size] at l
            omega
        obtain ⟨i,rfl⟩ := tip a ha
        obtain ⟨j,rfl⟩ := tip b hb
        exact ⟨i,j,List.mem_cons_self,.refl _⟩
      exact ⟨x,y,List.mem_cons_of_mem _ (List.mem_append_right _ u),
        v.trans (List.sublist_append_right _ _)⟩
    exact ⟨x,y,List.mem_cons_of_mem _ (List.mem_append_left _ u),
      v.trans (List.sublist_append_left _ _)⟩

theorem root_twins {rs : Grove} {m : Block} {n b : Nat}
    (h : acceptAt n b rs m = true) {r} (hr : r ∈ rs) (k : 4 ≤ (army r).length) :
    ∃ x ∈ army r, ∃ y ∈ army r, x ≠ y ∧ [x,y] ∈ moves rs := by
  simp only [acceptAt,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_,p⟩,_⟩,sh⟩,_⟩ := h
  have nd := ((slice army hr).trans (List.sublist_append_left _ m)).nodup
    (p.nodup_iff.mpr List.nodup_range)
  have large : ∃ a ∈ r, a.size ≠ 1 := by
    apply Classical.byContradiction
    intro bad
    have len : (army r).length = leaves r := by simp [army,leaves,sum,List.length_flatMap,tips_length]
    have eq : leaves r = sum r (fun _ => 1) := sum_eq fun a ha =>
      Classical.byContradiction fun e => bad ⟨a,ha,e⟩
    rw [constant_sum] at eq
    rcases (sh r hr).1 with e|e <;> omega
  obtain ⟨a,ha,ne⟩ := large
  obtain ⟨x,y,u,v⟩ := (has_twins a).resolve_left ne
  have sub := v.trans (slice Limb.tips ha)
  exact ⟨x,sub.subset (by simp),y,sub.subset (by simp),by simpa using sub.nodup nd,
    List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨a,ha,u⟩⟩⟩

def chooseFlip : List Block → Nat → Paint
  | [], _ => off
  | a::t, u => if u % 2 = 0 then chooseFlip t (u/2) else add (sel a) (chooseFlip t (u/2))

theorem flip_mem (bs : List Block) (u : Nat) : chooseFlip bs u ∈ flips bs := by
  induction bs generalizing u with
  | nil => exact List.mem_cons_self
  | cons a t ih =>
    rw [chooseFlip,flips]
    split
    · exact List.mem_append_left _ (ih _)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih _,rfl⟩)

def veto (bs : List Block) (l : Block) (w : Nat → Nat → Nat) : Bool :=
  l.all fun x => l.all fun y =>
    x == y || !decide (Allowed (add (sel [x,y]) (chooseFlip bs (w x y))) 1)

theorem veto_sound {rs : Grove} {m : Block} {n b : Nat}
    {r} (hr : r ∈ rs) (k : 4 ≤ (army r).length) (w : Nat → Nat → Nat)
    (bad : veto (blocks rs m) (army r) w = true) : acceptAt n b rs m = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨x,hx,y,hy,ne,mv⟩ := root_twins h hr k
  have p := List.all_eq_true.mp (List.all_eq_true.mp bad x hx) y hy
  have test := (Bool.and_eq_true_iff.mp h).2
  have q := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp test _ (flip_mem _ (w x y)))).2 _ mv)).1
  simp [ne,q] at p

end Phase2M.Coverage
