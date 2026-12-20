import Proof.GolayOverlapClaims
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! Each alternative is accompanied by a word. Its first sixteen bits
can name a contradiction in the branch itself. The remaining fields
handle a prescribed relation to another arm. -/
def everyOption {α : Type} (f : α → Nat → Bool) : List α → List Nat → Bool
  | [], [] => true
  | x::xs, b::bs => f x b && everyOption f xs bs
  | _, _ => false

theorem from_every {α : Type} {f : α → Nat → Bool} {xs : List α} {bs : List Nat}
    (h : everyOption f xs bs = true) {x} (hx : x ∈ xs) : ∃ b, f x b = true := by
  induction xs generalizing bs with
  | nil => contradiction
  | cons y xs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [everyOption,Bool.and_eq_true_iff] at h
      rcases List.mem_cons.mp hx with rfl|a
      · exact ⟨_,h.1⟩
      exact ih h.2 a

def badBranch (table n r i x a b : Nat) :=
  reject table n r (.live i a) || reject table n r (.live i b) ||
    reject table n r (.apart i a b) || reject table n r (.under i x a) ||
    reject table n r (.under i x b)

def badDivide (table n w i a b j y t : Nat) :=
  (List.range (t+1)).all fun s =>
    let r := refAt w (s+1)
    reject table n r (.meet i a j y s) || reject table n r (.meet i b j y (t-s))

def expandAt (G : Library) (table n i x : Nat) (args : List Nat)
    (extra : Nat → Nat → Nat → Bool) :=
  decide (2 ≤ (G i).val x % 63) &&
  everyOption (fun ab w =>
    if w%65536 = 0 then extra ab.1 ab.2 w
    else badBranch table n (w%65536) i x ab.1 ab.2) ((G i).splits x) args

def divideStep (G : Library) (table n : Nat) (args : List Nat) : Claim → Bool
  | .live i x => expandAt G table n i x args (fun _ _ _ => false)
  | .apart i x y => expandAt G table n i x args (fun a b w =>
      reject table n (refAt w 1) (.apart i a y) || reject table n (refAt w 1) (.apart i b y))
  | .under i x y => expandAt G table n i y args (fun a b w =>
      reject table n (refAt w 1) (.under i x a) || reject table n (refAt w 1) (.under i x b))
  | .meet i x j y t => expandAt G table n i x args (fun a b w => badDivide table n w i a b j y t)
  | .final => false

variable {G : Library} {R : Relations} {table n i x a b j y t w : Nat} {args : List Nat}

theorem branch_contra (u : BranchLaws R G) (old : Earlier R table n) {r}
    (bad : badBranch table n r i x a b = true) (h : Branch R i x a b) : False := by
  obtain ⟨f,g,l,v,z⟩ := h
  simp only [badBranch,Bool.or_eq_true_iff] at bad
  rcases bad with (((e|e)|e)|e)|e
  · exact no_ref u old e f
  · exact no_ref u old e g
  · exact no_ref u old e l
  · exact no_ref u old e v
  exact no_ref u old e z

theorem divide_contra (u : BranchLaws R G) (old : Earlier R table n)
    (bad : badDivide table n w i a b j y t = true)
    (h : ∃ s v, s+v = t ∧ R.meet i a j y s ∧ R.meet i b j y v) : False := by
  obtain ⟨s,v,e,f,g⟩ := h
  have r := List.all_eq_true.mp bad s (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp r with z|z
  · exact no_ref u old z f
  rw [show t-s = v by omega] at z
  exact no_ref u old z g

theorem expand_contra (u : BranchLaws R G) (old : Earlier R table n)
    {test : Nat → Nat → Nat → Bool} {P : Nat → Nat → Prop}
    (bad : expandAt G table n i x args test = true)
    (law : NonTip G i x → Through R G i x P)
    (contra : ∀ a b w, test a b w = true → P a b → False) : False := by
  obtain ⟨hi,all⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨l,r,hr,c,k⟩ := law (show 2 ≤ (G i).val x % 63 from of_decide_eq_true hi)
  obtain ⟨w,z⟩ := from_every all hr
  dsimp only at z
  split at z
  · exact contra _ _ w z k
  exact branch_contra u old z c

theorem divide_sound (u : BranchLaws R G) (old : Earlier R table n) {f : Claim}
    (bad : divideStep G table n args f = true) : ¬ Holds R f := by
  intro h
  cases f with
  | final => contradiction
  | live i x =>
    rw [divideStep] at bad
    exact expand_contra u old bad (fun t => u.live i x t h) (fun _ _ _ v => by contradiction)
  | apart i x y =>
    rw [divideStep] at bad
    apply expand_contra u old bad (fun t => u.apart i x y t h)
    intro a b w r e
    rcases Bool.or_eq_true_iff.mp r with z|z
    · exact no_ref u old z e.1
    exact no_ref u old z e.2
  | under i x y =>
    rw [divideStep] at bad
    apply expand_contra u old bad (fun t => u.under i y x t h)
    intro a b w r e
    rcases Bool.or_eq_true_iff.mp r with z|z
    · exact no_ref u old z e.1
    exact no_ref u old z e.2
  | meet i x j y t =>
    rw [divideStep] at bad
    exact expand_contra u old bad (fun t' => u.meet i x j y t t' h)
      (fun _ _ _ => divide_contra u old)

end Phase2M.Coverage.Packed
