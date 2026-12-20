import Proof.GolayPortCode

/-! EXP-088. Greedy elimination on actual Golay coordinates. A pivot
is a coordinate exposed by a dual word that vanishes on all older ones. -/
namespace Phase2M.Ports
open Golay Bound Bound.Short

def addBit (s : Bits) (i : Wire) : Bits := fun j => if j = i then true else s j
def Spans (p s : Bits) := ∀ x, dual x → Zero x p → Zero x s
def Free (p : Bits) := ∀ x, Orth x → On x p → x = emptyW

theorem sub_trans {u v w : Bits} (a : On u v) (b : On v w) : On u w :=
  fun i hi => a i (b i hi)

theorem on_active {u v : Bits} (h : On u v) (i : Wire) (a : u i = true) : v i = true := by
  cases b : v i
  · exact False.elim (Bool.false_ne_true ((h i b).symm.trans a))
  · rfl

theorem sub_add (s : Bits) (i : Wire) : On s (addBit s i) := by
  intro j hj
  by_cases eq : j = i
  · simp [addBit,eq] at hj
  simpa [addBit,eq] using hj

theorem add_sub {s l : Bits} (a : On s l) (i : Wire) (b : l i = true) : On (addBit s i) l := by
  intro j hj
  have ne : j ≠ i := fun eq => Bool.false_ne_true (hj.symm.trans (eq ▸ b))
  simp [addBit,ne,a j hj]

theorem orth_drop {s y x : Bits} {i : Wire} (dy : dual y) (yi : y i = true)
    (z : Zero y s) (h : Orth x) (a : On x (addBit s i)) : On x s := by
  have d := dot_at (v:=x) (w:=y) (x:=x) (y:=emptyW) i (by
    intro j ne
    cases u : s j
    · have e := a j (by simp [addBit,u,ne])
      simp [e]
    · simp [z j u,emptyW])
  rw [h y dy,yi,dot_empty] at d
  have e : x i = false := by simpa [emptyW] using d.symm
  intro j hj
  by_cases ne : j = i
  · exact ne.symm ▸ e
  exact a j (by simp [addBit,hj,ne])

structure Frame (p s : Bits) : Prop where
  sub : On p s
  spans : Spans p s
  free : Free p

theorem Frame.grow {p s y : Bits} (f : Frame p s) {i : Wire}
    (dy : dual y) (yi : y i = true) (z : Zero y p) :
    Frame (addBit p i) (addBit s i) := by
  refine ⟨add_sub (sub_trans f.sub (sub_add s i)) i (by simp [addBit]),?_,?_⟩
  · intro x dx h j hj
    by_cases ne : j = i
    · exact h j (by simp [addBit,ne])
    have zp : Zero x p := fun k hk => h k (on_active (sub_add _ _) k hk)
    exact f.spans x dx zp j (by simpa [addBit,ne] using hj)
  · intro x hx a
    exact f.free x hx (orth_drop dy yi z hx a)

theorem extend {p s l : Bits} (f : Frame p s) (sl : On s l)
    (xs : List Wire) (hl : ∀ i ∈ xs, l i = true) :
    ∃ q t, Frame q t ∧ On p q ∧ On s t ∧ On t l ∧
      (∀ x, Orth x → On x t → On x s) ∧
      (∀ x, dual x → Zero x q → ∀ j ∈ xs, x j = false) := by
  induction xs generalizing p s with
  | nil => exact ⟨p,s,f,fun _ h => h,fun _ h => h,sl,fun _ _ h => h,by simp⟩
  | cons i xs ih =>
    have tail := fun j (hj : j ∈ xs) => hl j (List.mem_cons_of_mem _ hj)
    by_cases new : ∃ y, dual y ∧ y i = true ∧ Zero y p
    · obtain ⟨y,dy,yi,z⟩ := new
      obtain ⟨q,t,g,sub,a,b,c,d⟩ :=
        ih (f.grow dy yi z) (add_sub sl i (hl _ List.mem_cons_self)) tail
      refine ⟨q,t,g,sub_trans (sub_add _ i) sub,sub_trans (sub_add _ i) a,b,
        fun x hx ax => orth_drop dy yi (f.spans y dy z) hx (c x hx ax),?_⟩
      intro x dx zx j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact zx _ (on_active sub _ (by simp [addBit]))
      exact d x dx zx j hj
    obtain ⟨q,t,g,sub,a,b,c,d⟩ := ih f sl tail
    refine ⟨q,t,g,sub,a,b,c,?_⟩
    intro x dx zx j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact Bool.eq_false_iff.mpr fun e =>
        new ⟨x,dx,e,fun k hk => zx k (on_active sub k hk)⟩
    exact d x dx zx j hj

theorem fill {p s l : Bits} (f : Frame p s) (sl : On s l) :
    ∃ q t, Frame q t ∧ On s t ∧ On t l ∧
      (∀ x, Orth x → On x t → On x s) ∧ Spans q l := by
  obtain ⟨q,t,g,_,a,b,c,d⟩ :=
    extend f sl (wires.filter l) (fun _ m => (List.mem_filter.mp m).2)
  exact ⟨q,t,g,a,b,c,fun x dx zx j hj => d x dx zx j
    (List.mem_filter.mpr ⟨List.mem_finRange _,hj⟩)⟩

theorem pivot_cover {s l : Bits} (sl : On s l) :
    ∃ p t, Frame p t ∧ On s t ∧ On t l ∧
      (∀ x, dual x → On x t → On x s) ∧ Spans p l := by
  have base : Frame emptyW emptyW :=
    ⟨fun _ h => h,fun _ _ h => h,fun _ _ h => funext fun j => h j rfl⟩
  obtain ⟨q,t,g,_,a,_,b⟩ := fill base (show On emptyW s from fun _ _ => rfl)
  obtain ⟨u,v,m,n,e,h,z⟩ := fill (Frame.mk (sub_trans g.sub a) b g.free) sl
  exact ⟨u,v,m,n,e,fun _ dx => h _ (dual_self_orthogonal dx),z⟩

end Phase2M.Ports
