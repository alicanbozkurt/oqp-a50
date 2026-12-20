import Proof.GolayArmAncestry

/-! Which subtrees occur at a prescribed slot in the tagged forest. -/
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short

def RealArm (rs : Grove) (u : Bins) (i : Nat) (a : Limb) : Prop :=
  ∃ r ∈ rs, army r = u i ∧ ∃ b ∈ r, Occurs a b

variable {rs : Grove} {m : Block} {u : Bins} {i : Nat} {a b x y z : Limb}

theorem RealArm.descend (h : RealArm rs u i a) (o : Occurs b a) : RealArm rs u i b := by
  obtain ⟨r,hr,e,c,hc,t⟩ := h
  exact ⟨r,hr,e,c,hc,o.trans t⟩

theorem RealArm.left (h : RealArm rs u i (.fork a b)) : RealArm rs u i a :=
  h.descend (.left (.refl _))

theorem RealArm.right (h : RealArm rs u i (.fork a b)) : RealArm rs u i b :=
  h.descend (.right (.refl _))

theorem RealArm.sub (h : RealArm rs u i a) : a.tips.Sublist (u i) := by
  obtain ⟨r,_,e,c,hc,t⟩ := h
  rw [← e]
  exact t.tips.trans (slice Limb.tips hc)

theorem RealArm.moves (h : RealArm rs u i a) : ∀ t ∈ a.forks, t ∈ Phase2M.Coverage.moves rs := by
  obtain ⟨r,hr,_,c,hc,o⟩ := h
  exact fun t ht => List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨c,hc,o.forks t ht⟩⟩

theorem RealArm.mv (h : RealArm rs u i a) (z : 2 ≤ a.size) : a.tips ∈ Phase2M.Coverage.moves rs := by
  cases a with
  | tip j => simp [Limb.size] at z
  | fork c d => exact h.moves _ List.mem_cons_self

theorem real_shape (h : accept rs m = true) {r} (hr : r ∈ rs) : shape r :=
  of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 r hr)

theorem real_leaves {r : List Limb} (e : army r = u i) : leaves r = (u i).length := by
  rw [← e]
  simp [leaves,army,List.length_flatMap,tips_length,sum]

theorem RealArm.small (r : RealArm rs u i a) (h : accept rs m = true) :
    2*a.size ≤ (u i).length := by
  obtain ⟨s,hs,e,c,hc,o⟩ := r
  rw [← real_leaves e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ o.le) ((real_shape h hs).2 c hc)

theorem root_triple (k : Layout rs m u) (h : accept rs m = true) (hi : i < 10)
    (first : sizes u 0 = 0) (big : 4 ≤ sizes u i) :
    ∃ a b c, [a,b,c] ∈ rs ∧ army [a,b,c] = u i := by
  obtain ⟨r,hr,e⟩ := genuine_large h k (.inl (by omega)) hi big
  have three : r.length = 3 := by
    have card := real_leaves e
    unfold sizes at big
    rcases (real_shape h hr).1 with q|q <;> omega
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, r = [a,b,c] := by
    cases r with
    | nil => simp at three
    | cons a r =>
      cases r with
      | nil => simp at three
      | cons b r =>
        cases r with
        | nil => simp at three
        | cons c r =>
          have : r = [] := List.eq_nil_of_length_eq_zero (by simpa using three)
          exact ⟨a,b,c,by rw [this]⟩
  exact ⟨a,b,c,hr,e⟩

theorem common_root {r s : List Limb} {j : Nat} (nd : (parade rs).Nodup)
    (hr : r ∈ rs) (hs : s ∈ rs) (jr : j ∈ army r) (js : j ∈ army s) : r = s := by
  induction rs with
  | nil => simp at hr
  | cons a rest ih =>
    change (army a ++ parade rest).Nodup at nd
    obtain ⟨_,tail,away⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp hr with rfl | hrTail
    · rcases List.mem_cons.mp hs with rfl | hsTail
      · rfl
      exact False.elim (away j jr j (List.mem_flatMap.mpr ⟨s,hsTail,js⟩) rfl)
    rcases List.mem_cons.mp hs with rfl | hsTail
    · exact False.elim (away j js j (List.mem_flatMap.mpr ⟨r,hrTail,jr⟩) rfl)
    exact ih tail hrTail hsTail

theorem RealArm.placement (r : RealArm rs u i a) (k : Layout rs m u) (hi : i < 10)
    (ha : accept rs m = true) (hr : [x,y,z] ∈ rs) (he : army [x,y,z] = u i) :
    Occurs a x ∨ Occurs a y ∨ Occurs a z := by
  have perm : (parade rs ++ m).Perm tags := by
    simp only [accept,acceptAt,Bool.and_eq_true_iff,decide_eq_true_eq] at ha
    exact ha.1.1.1.2
  have nd := (List.nodup_append.mp (perm.nodup_iff.mpr (show tags.Nodup from List.nodup_range))).1
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil a.tips (by
    intro eq
    have len := tips_length a
    rw [eq,List.length_nil] at len
    have := positive a
    omega)
  have s := r.sub.subset hj
  obtain ⟨q,sq,_⟩ : ∃ q ∈ u i, q ∈ tags := ⟨j,s,slot_sub k hi s⟩
  obtain ⟨v,hv,e,b,hb,o⟩ := r
  have eq := common_root nd hv hr (j:=q) (by rw [e]; exact sq) (by rw [he]; exact sq)
  rw [eq] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl
  · exact .inl o
  · exact .inr (.inl o)
  · exact .inr (.inr o)

end Phase2M.Coverage.Packed
