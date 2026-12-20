import Proof.GolayComponents

/-! EXP-083/088. Exact simultaneous omission for nested codes.
The interface records how projection ranks are witnessed by codewords.
No Golay-specific table or distance assumption is used in the maximum. -/
namespace Phase2M.Omission
variable {α : Type}
abbrev Space (α : Type) := (α → Bool) → Prop

def Fresh (W : Space α) (i : α) (u : List α) : Prop :=
  ∃ x, W x ∧ x i = true ∧ ∀ j ∈ u, x j = false

structure Projection (W : Space α) (r : List α → Nat) : Prop where
  mono : ∀ {u v : List α}, u.Sublist v → r u ≤ r v
  step : ∀ i u, r (i::u) ≤ r u + 1
  gains : ∀ i u, r u < r (i::u) ↔ Fresh W i u

variable {D C : Space α} {d c : List α → Nat}

theorem Projection.extend (hc : Projection C c) (s i : List α) :
    c (s ++ i) ≤ c i + s.length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have := hc.step a (t ++ i)
    rw [List.cons_append,List.length_cons]
    omega

theorem omission_max (hd : Projection D d) (hc : Projection C c)
    (nested : ∀ x, D x → C x) (u i : List α) :
    (∀ s : List α, s.Sublist u →
        d (s ++ i) + c (s ++ i) ≤ d (u ++ i) + c i + s.length) ∧
    ∃ s : List α, s.Sublist u ∧ d (s ++ i) + c (s ++ i) = d (u ++ i) + c i + s.length := by
  constructor
  · intro s le
    have := hd.mono (le.append_right i)
    have := hc.extend s i
    omega
  induction u with
  | nil => exact ⟨[],.refl _,by simp⟩
  | cons a t ih =>
    obtain ⟨s,le,eq⟩ := ih
    have dm := hd.mono ((List.Sublist.refl (t ++ i)).cons a)
    rw [List.cons_append]
    by_cases up : d (t ++ i) < d (a :: (t ++ i))
    · obtain ⟨x,hx,x1,x0⟩ := (hd.gains _ _).mp up
      have z (j) (h : j ∈ s ++ i) := x0 j ((le.append_right i).subset h)
      have hg := (hd.gains a (s ++ i)).mpr ⟨x,hx,x1,z⟩
      have cg := (hc.gains a (s ++ i)).mpr ⟨x,nested x hx,x1,z⟩
      have := hd.step a (t ++ i)
      have := hd.step a (s ++ i)
      have := hc.step a (s ++ i)
      refine ⟨a::s,le.cons_cons a,?_⟩
      rw [List.cons_append,List.length_cons]
      omega
    exact ⟨s,le.cons a,by omega⟩

theorem capacity_iff (hd : Projection D d) (hc : Projection C c)
    (nested : ∀ x, D x → C x) (u i outside : List α) (b : Nat)
    (dual : c i + 11 = i.length + d outside) :
    (∀ s : List α, s.Sublist u → d (s ++ i) + c (s ++ i) ≤ (s ++ i).length + b)
      ↔ d (u ++ i) + d outside ≤ 11 + b := by
  obtain ⟨upper,s,le,eq⟩ := omission_max hd hc nested u i
  constructor
  · intro h
    have := h s le
    rw [List.length_append] at this
    omega
  · intro cap t sub
    have := upper t sub
    rw [List.length_append]
    omega

end Phase2M.Omission
