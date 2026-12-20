import Proof.GolayArmIndex
import Proof.GolayOverlapSound
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

theorem residual_necessary (h : searchAt 9 17 = true) :
    ∃ p ∈ remaining, Realized p := shrink remaining_ok (census_iff.mp h)

theorem physical_residual (c : Circuit) (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) (b : totalCNOTs c ≤ 37) :
    ∃ p ∈ remaining, Realized p := residual_necessary (direct_case37 c hc v b)

theorem final_step (e : Excluded remaining) : searchAt 9 17 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p,hp,a⟩ := residual_necessary h
  exact e _ hp a

end Phase2M.Coverage.Packed
