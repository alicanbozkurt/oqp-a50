import Proof.GolayArmReject

/-! Ancestry, disjointness and strict descent in the tagged binary trees. -/
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short

inductive Occurs : Limb → Limb → Prop where
  | refl (a : Limb) : Occurs a a
  | left {a b c : Limb} : Occurs a b → Occurs a (.fork b c)
  | right {a b c : Limb} : Occurs a c → Occurs a (.fork b c)

def Under (a b : Limb) : Prop := Occurs b a ∧ b ≠ a
def Apart (a b : Limb) : Prop := ∀ i ∈ a.tips, i ∉ b.tips

variable {a b c d z X Y Z : Limb}

theorem Occurs.trans (ab : Occurs a b) (bc : Occurs b c) : Occurs a c := by
  induction bc with
  | refl => exact ab
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Occurs.tips (o : Occurs a b) : a.tips.Sublist b.tips := by
  induction o with
  | refl => exact List.Sublist.refl _
  | left _ ih => exact ih.trans (List.sublist_append_left _ _)
  | right _ ih => exact ih.trans (List.sublist_append_right _ _)

theorem Occurs.le (o : Occurs a b) : a.size ≤ b.size := by
  simpa only [tips_length] using o.tips.length_le

theorem Occurs.small (o : Occurs a b) (ne : a ≠ b) : a.size < b.size := by
  cases o with
  | refl => exact (ne rfl).elim
  | @left x y h =>
    rw [Limb.size]
    have := positive y
    have := h.le
    omega
  | @right x y h =>
    rw [Limb.size]
    have := positive x
    have := h.le
    omega

theorem Occurs.forks (o : Occurs a b) : ∀ t ∈ a.forks, t ∈ b.forks := by
  induction o with
  | refl => exact fun _ h => h
  | left _ ih =>
    intro t ht
    exact List.mem_cons.mpr (.inr (List.mem_append_left _ (ih t ht)))
  | right _ ih =>
    intro t ht
    exact List.mem_cons.mpr (.inr (List.mem_append_right _ (ih t ht)))

theorem Occurs.fork_iff : Occurs z (.fork a b) ↔ z = .fork a b ∨ Occurs z a ∨ Occurs z b := by
  constructor
  · intro h
    cases h with
    | refl => exact .inl rfl
    | left o => exact .inr (.inl o)
    | right o => exact .inr (.inr o)
  · rintro (rfl|o|o)
    · exact .refl _
    · exact .left o
    · exact .right o

theorem Occurs.under_of_lt (o : Occurs b a) (lt : b.size < a.size) : Under a b :=
  ⟨o, fun eq => (Nat.ne_of_lt lt) (congrArg Limb.size eq)⟩

theorem Under.small (h : Under a b) : b.size < a.size := h.1.small h.2

theorem Under.trans (h : Under a b) (g : Under b c) : Under a c :=
  (g.1.trans h.1).under_of_lt (Nat.lt_trans g.small h.small)

theorem Under.descend (h : Under a b) (g : Occurs c b) : Under a c :=
  (g.trans h.1).under_of_lt (Nat.lt_of_le_of_lt g.le h.small)

theorem Under.left (h : Under z (.fork a b)) : Under z a :=
  h.descend (.left (.refl _))

theorem Under.right (h : Under z (.fork a b)) : Under z b :=
  h.descend (.right (.refl _))

theorem Under.children (h : Under z (.fork a b)) : Under z a ∧ Under z b := ⟨h.left, h.right⟩

theorem Apart.symm (h : Apart a b) : Apart b a := fun i hi hj => h i hj hi

theorem Apart.inherit (h : Apart a b) (x : Occurs c a) (y : Occurs d b) : Apart c d :=
  fun i hi hj => h i (x.tips.subset hi) (y.tips.subset hj)

theorem Apart.left (h : Apart a b) (x : Occurs c a) : Apart c b := h.inherit x (.refl _)
theorem Apart.right (h : Apart a b) (x : Occurs c b) : Apart a c := h.inherit (.refl _) x

theorem Apart.of_fork (h : (Limb.fork X Y).tips.Nodup) : Apart X Y := by
  rw [Limb.tips] at h
  exact fun i hi hj => (List.nodup_append.mp h).2.2 i hi i hj rfl

theorem apart_arms (nd : (army [X,Y,Z]).Nodup) : Apart X Y ∧ Apart X Z ∧ Apart Y Z := by
  have q : (X.tips ++ (Y.tips ++ Z.tips)).Nodup := by simpa [army] using nd
  obtain ⟨_,sub,eq⟩ := List.nodup_append.mp q
  refine ⟨fun i hi hj => eq i hi i (List.mem_append_left _ hj) rfl,
    fun i hi hj => eq i hi i (List.mem_append_right _ hj) rfl, ?_⟩
  exact fun i hi hj => (List.nodup_append.mp sub).2.2 i hi i hj rfl

theorem apart_xy (nd : (army [X,Y,Z]).Nodup) (x : Occurs a X) (y : Occurs b Y) :
    Apart a b := (apart_arms nd).1.inherit x y
theorem apart_xz (nd : (army [X,Y,Z]).Nodup) (x : Occurs a X) (z : Occurs b Z) :
    Apart a b := (apart_arms nd).2.1.inherit x z
theorem apart_yz (nd : (army [X,Y,Z]).Nodup) (y : Occurs a Y) (z : Occurs b Z) :
    Apart a b := (apart_arms nd).2.2.inherit y z

end Phase2M.Coverage.Packed
