import Proof.GolayOverlapCentre
import Proof.GolayOverlapSplit
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! Refuting an arm by a missing root, including the sum of overlaps
with the three arms of a different tree. -/
def badCenter (table n r i a b c : Nat) :=
  reject table n r (.live i a) || reject table n r (.live i b) ||
    reject table n r (.live i c) || reject table n r (.apart i a b) ||
    reject table n r (.apart i b c) || reject table n r (.apart i c a)

def badPlace (table n r i x a b c : Nat) :=
  (x != a && reject table n r (.under i a x)) ||
    reject table n r (.apart i x b) || reject table n r (.apart i x c)

def badSelf (table n w i x a b c : Nat) :=
  badPlace table n (refAt w 1) i x a b c &&
  badPlace table n (refAt w 2) i x b c a &&
  badPlace table n (refAt w 3) i x c a b

def badSum (table n w i x j a b c k : Nat) :=
  (List.range (k+1)).all fun s =>
    (List.range (k-s+1)).all fun t =>
      let r := refAt w (1 + s*(k+1) - s*(s-1)/2 + t)
      reject table n r (.meet i x j a s) || reject table n r (.meet i x j b t) ||
        reject table n r (.meet i x j c (k-s-t))

abbrev Guard := Nat → TripleIds → Bool
def rootAt (G : Library) (P : Guard) (d table n j : Nat) (args : List Nat)
    (extra : Nat → Nat → Nat → Nat → Bool) :=
  decide (j < 10) && decide (4 ≤ get d j) &&
  everyOption (fun r w =>
    !P j r || (if w%65536 = 0 then extra r.1 r.2.1 r.2.2 w
      else badCenter table n (w%65536) j r.1 r.2.1 r.2.2)) ((G j).roots) args

def rootStep (G : Library) (P : Guard) (d table n j : Nat) (args : List Nat) : Claim → Bool
  | .final => rootAt G P d table n j args (fun _ _ _ _ => false)
  | .live i x => rootAt G P d table n j args fun a b c w =>
      if i = j then badSelf table n w i x a b c
      else badSum table n w i x j a b c (get ((G i).val x) j)
  | _ => false

variable {G : Library} {R : Relations} {P : Guard}
variable {table n d i x j a b c k r w : Nat} {args : List Nat}

theorem center_contra (u : BranchLaws R G) (old : Earlier R table n)
    (bad : badCenter table n r i a b c = true) (h : Center R i a b c) : False := by
  obtain ⟨f,g,l,v,z,t⟩ := h
  simp only [badCenter,Bool.or_eq_true_iff] at bad
  rcases bad with ((((e|e)|e)|e)|e)|e
  · exact no_ref u old e f
  · exact no_ref u old e g
  · exact no_ref u old e l
  · exact no_ref u old e v
  · exact no_ref u old e z
  exact no_ref u old e t

theorem place_contra (u : BranchLaws R G) (old : Earlier R table n)
    (bad : badPlace table n r i x a b c = true) (h : Along R i x a b c) : False := by
  obtain ⟨f,g,l⟩ := h
  simp only [badPlace,Bool.or_eq_true_iff,Bool.and_eq_true_iff,bne_iff_ne] at bad
  rcases bad with (⟨ne,e⟩|e)|e
  · exact no_ref u old e (f.resolve_left ne)
  · exact no_ref u old e g
  exact no_ref u old e l

theorem sum_contra (u : BranchLaws R G) (old : Earlier R table n)
    (bad : badSum table n w i x j a b c k = true) (h : AllMeet R i x j a b c k) : False := by
  obtain ⟨s,t,v,q,f,g,l⟩ := h
  have y := List.all_eq_true.mp bad s (List.mem_range.mpr (by omega))
  have z := List.all_eq_true.mp y t (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true_iff] at z
  rcases z with (e|e)|e
  · exact no_ref u old e f
  · exact no_ref u old e g
  rw [show k-s-t = v by omega] at e
  exact no_ref u old e l

theorem root_contra (u : BranchLaws R G) (old : Earlier R table n)
    (g : RootLaws R G d) (q : Compatible R P)
    {test : Nat → Nat → Nat → Nat → Bool} (bad : rootAt G P d table n j args test = true)
    (contra : ∀ a b c w, test a b c w = true → R.root j (a,b,c) → False) : False := by
  obtain ⟨l,ok⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨lt,big⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨⟨a,b,c⟩,m,h⟩ := g.witness j (of_decide_eq_true lt) (of_decide_eq_true big)
  obtain ⟨w,t⟩ := from_every ok m
  simp only [q _ _ h,Bool.not_true,Bool.false_or] at t
  split at t
  · exact contra _ _ _ w t h
  exact center_contra u old t (g.center _ _ _ _ h)

theorem root_sound (u : BranchLaws R G) (old : Earlier R table n)
    (g : RootLaws R G d) (q : Compatible R P) {f : Claim}
    (bad : rootStep G P d table n j args f = true) : ¬ Holds R f := by
  intro h
  cases f with
  | final =>
    rw [rootStep] at bad
    exact root_contra u old g q bad (fun _ _ _ _ t => by contradiction)
  | live i x =>
    rw [rootStep] at bad
    apply root_contra u old g q bad
    intro a b c w v t
    split at v
    · rename_i he
      subst j
      obtain ⟨l,z⟩ := Bool.and_eq_true_iff.mp v
      obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp l
      rcases g.along i x a b c h t with e|e|e
      · exact place_contra u old r e
      · exact place_contra u old s e
      exact place_contra u old z e
    rename_i ne
    exact sum_contra u old v (g.allMeet i x j a b c ne h t)
  | _ => contradiction

end Phase2M.Coverage.Packed
