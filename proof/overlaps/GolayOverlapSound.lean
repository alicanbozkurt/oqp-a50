import Proof.GolayOverlapBranches
import Proof.GolayOverlapCuts
import Proof.GolayOverlapData
import Proof.GolayOverlapTrace
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! Connect the local proof to the labelled forest. -/
theorem overlap_sound {G : Library} {d p j : Nat} {proofs : List Trace}
    (l : libraryCheck G d p = true) (z : proofCheck G d p j proofs = true) : ¬ Realized p := by
  rintro ⟨rs,m,u,h,k,e⟩
  obtain ⟨t,first,a⟩ := library_ok l
  exact proof_sound (branch_laws k h e t G) (root_laws k h e t first a)
    (cut_laws k h e t G) z

def Excluded (l : List Nat) : Prop := ∀ p ∈ l, ¬ Realized p

theorem excluded_cons {p : Nat} {l : List Nat} (a : ¬Realized p) (b : Excluded l) :
    Excluded (p::l) := by
  intro q h
  rcases List.mem_cons.mp h with rfl|r
  · exact a
  exact b q r

theorem excluded_nil : Excluded [] := fun _ h => False.elim (List.not_mem_nil h)

theorem excluded_join {l r : List Nat} (a : Excluded l) (b : Excluded r) :
    Excluded (l++r) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (a p) (b p)

end Phase2M.Coverage.Packed
