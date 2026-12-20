import Proof.GolayOverlapRootTrace
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! The table of conclusions is indexed from one. The other two
integers describe choices of inference and citations. Their packing
affects performance only. -/
structure Trace where
  count : Nat
  conclusions : Nat
  headers : Nat
  args : Nat

def Trace.header (s : Trace) (n : Nat) := s.headers >>> (64*(n-1)) % radix
def Trace.params (s : Trace) (n : Nat) :=
  let h := s.header n
  let bits := h / 4096 % 256
  let len := h / 1048576 % 1048576
  let data := s.args >>> (h / 1099511627776)
  (List.range len).map fun j => (data >>> (j*bits)) % (2^bits)

def step (G : Library) (P : Guard) (d p : Nat) (s : Trace) (n : Nat) :=
  let w := s.header n % 4096
  let f := atStep s.conclusions n
  if w < 1024 then arithmetic G d p w f
  else if w < 1030 then
    divideStep G s.conclusions n (s.params n) (if w = 1024 then f else f.flip)
  else rootStep G P d s.conclusions n (w-1030) (s.params n) f

def verified (G : Library) (P : Guard) (d p : Nat) (s : Trace) :=
  decide (0 < s.count) && decide (atStep s.conclusions s.count = .final) &&
  (List.range s.count).all (fun j => step G P d p s (j+1))

variable {G : Library} {R : Relations} {P : Guard} {d p : Nat}

theorem step_sound (b : BranchLaws R G) (r : RootLaws R G d) (c : CutLaws R G d p)
    (g : Compatible R P) {s : Trace} {n : Nat}
    (old : Earlier R s.conclusions n) (ok : step G P d p s n = true) :
    ¬ Holds R (atStep s.conclusions n) := by
  unfold step at ok
  dsimp only at ok
  split at ok
  · rename_i hw; exact arithmetic_sound c hw ok
  split at ok
  · split at ok
    · exact divide_sound b old ok
    exact fun h => divide_sound b old ok (flip_true b h)
  exact root_sound b old r g ok

theorem trace_sound (b : BranchLaws R G) (r : RootLaws R G d) (c : CutLaws R G d p)
    (g : Compatible R P) {s : Trace} (ok : verified G P d p s = true) : False := by
  obtain ⟨tests,steps⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo,last⟩ := Bool.and_eq_true_iff.mp tests
  have pos : 0 < s.count := of_decide_eq_true lo
  have endEq : atStep s.conclusions s.count = .final := of_decide_eq_true last
  have inductionClaim (n : Nat) (h : n ≤ s.count) : Earlier R s.conclusions (n+1) := by
    induction n with
    | zero => exact ⟨fun i hi lt => False.elim (by omega)⟩
    | succ n ih =>
      have prev := ih (by omega)
      refine ⟨?_⟩
      intro i hi li
      by_cases lt : i < n+1
      · exact prev.denied i hi lt
      rw [show i = n+1 by omega]
      exact step_sound b r c g prev (List.all_eq_true.mp steps n (List.mem_range.mpr h))
  apply (inductionClaim s.count (Nat.le_refl _)).denied s.count pos (by omega)
  rw [endEq]; trivial

def caseRuns (G : Library) (d p j : Nat) : List TripleIds → List Trace → Bool
  | [], [] => true
  | v :: vs, t :: ts => verified G (prefer j v) d p t && caseRuns G d p j vs ts
  | _, _ => false

def proofCheck (G : Library) (d p j : Nat) (proofs : List Trace) :=
  if j = 10 then proofs.any (verified G (fun _ _ => true) d p)
  else decide (j < 10) && decide (4 ≤ get d j) &&
    caseRuns G d p j (G j).roots proofs

theorem proof_sound (b : BranchLaws R G) (r : RootLaws R G d) (c : CutLaws R G d p)
    {j} {proofs} (ok : proofCheck G d p j proofs = true) : False := by
  unfold proofCheck at ok
  split at ok
  · obtain ⟨s,_,hs⟩ := List.any_eq_true.mp ok
    exact trace_sound b r c (fun _ _ _ => rfl) hs
  obtain ⟨pair,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lt,high⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨v,hv,S,s,t,u,y⟩ := prefer_laws r b c (of_decide_eq_true lt) (of_decide_eq_true high)
  suffices ∀ a l, caseRuns G d p j a l = true →
      v ∈ a → False from this _ _ h hv
  intro a
  induction a with
  | nil => intro _ _ m; contradiction
  | cons x xs ih =>
    intro l eq m
    cases l with
    | nil => contradiction
    | cons w ws =>
      rw [caseRuns] at eq
      obtain ⟨hw,rest⟩ := Bool.and_eq_true_iff.mp eq
      rcases List.mem_cons.mp m with rfl|q
      · exact trace_sound t s u y hw
      exact ih ws rest q

end Phase2M.Coverage.Packed
