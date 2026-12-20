import Proof.GolayOverlapRoots
import Proof.GolayOverlapTests

/-! It suffices to retain one supported root at a prescribed slot.
The other four relations do not change. -/
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get)

def prefer (j : Nat) (r : TripleIds) (k : Nat) (v : TripleIds) : Bool :=
  decide (k ≠ j ∨ v = r)

def Compatible (R : Relations) (P : Nat → TripleIds → Bool) : Prop :=
  ∀ k v, R.root k v → P k v = true

def retainRoot (R : Relations) (j : Nat) (r : TripleIds) : Relations :=
  { R with root := fun k v => R.root k v ∧ prefer j r k v = true }

variable {R : Relations} {G : Library} {d p j : Nat} {r : TripleIds}

theorem no_roots (h : RootLaws R G d) (hj : j < 10) (big : 4 ≤ get d j)
    (empty : ∀ v ∈ (G j).roots, ¬R.root j v) : False := by
  obtain ⟨v,mem,hv⟩ := h.witness j hj big
  exact empty v mem hv

theorem retained_compatible (R : Relations) (j : Nat) (r : TripleIds) :
    Compatible (retainRoot R j r) (prefer j r) := fun _ _ h => h.2

theorem retained_roots (h : RootLaws R G d) (mem : r ∈ (G j).roots) (hr : R.root j r) :
    RootLaws (retainRoot R j r) G d where
  witness := by
    intro k hk large
    by_cases eq : k = j
    · subst k
      exact ⟨r,mem,hr,decide_eq_true (.inr rfl)⟩
    obtain ⟨v,hv,w⟩ := h.witness k hk large
    exact ⟨v,hv,w,decide_eq_true (.inl eq)⟩
  center := fun i a b c v => h.center i a b c v.1
  along := fun i x a b c live v => h.along i x a b c live v.1
  allMeet := fun i x k a b c ne live v => h.allMeet i x k a b c ne live v.1

theorem retained_branches (h : BranchLaws R G) (j : Nat) (r : TripleIds) :
    BranchLaws (retainRoot R j r) G :=
  ⟨h.apart_symm, h.meet_symm, h.live, h.apart, h.under, h.meet⟩

theorem retained_cuts (h : CutLaws R G d p) (j : Nat) (r : TripleIds) :
    CutLaws (retainRoot R j r) G d p :=
  ⟨h.apart,h.under,h.meet⟩

theorem prefer_root (h : RootLaws R G d) (hj : j < 10) (big : 4 ≤ get d j) :
    ∃ S : Relations, S.live = R.live ∧ S.meet = R.meet ∧
      S.apart = R.apart ∧ S.under = R.under ∧ RootLaws S G d ∧
      (BranchLaws R G → BranchLaws S G) ∧
      (∀ q, CutLaws R G d q → CutLaws S G d q) ∧
      ∃ v ∈ (G j).roots, Compatible S (prefer j v) := by
  obtain ⟨v,mem,hv⟩ := h.witness j hj big
  exact ⟨retainRoot R j v,rfl,rfl,rfl,rfl,retained_roots h mem hv,
    fun hb => retained_branches hb j v, fun _ hc => retained_cuts hc j v,
    v,mem,retained_compatible R j v⟩

theorem prefer_laws (h : RootLaws R G d) (b : BranchLaws R G) (c : CutLaws R G d p)
    (hj : j < 10) (big : 4 ≤ get d j) :
    ∃ v ∈ (G j).roots, ∃ S : Relations, RootLaws S G d ∧ BranchLaws S G ∧
      CutLaws S G d p ∧ Compatible S (prefer j v) := by
  obtain ⟨S,_,_,_,_,hs,hb,hc,v,mem,ok⟩ := prefer_root h hj big
  exact ⟨v,mem,S,hs,hb b,hc p c,ok⟩

end Phase2M.Coverage.Packed
