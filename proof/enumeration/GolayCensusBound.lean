import Proof.GolayCensusIndex
import Proof.GolayCensusTable
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! Exhaustion of the contracted matrices, including all exceptional
groups. The list counts visits. No uniqueness of the labelled graphs
or identification of a graph with a particular tree is required. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 300000000

theorem profile_codes : catalogue.map Record.degree = profiles.map code := by
  apply eq_of_beq
  decide +kernel

theorem visits : totalWeight catalogue = 99161 := by decide +kernel
theorem visits9 : totalWeight (catalogue.take 2087) = 84621 := by decide +kernel
theorem visits10 : totalWeight (catalogue.drop 2087) = 14540 := by decide +kernel

theorem small_catalogue : totalWeight catalogue < 100000000 := by rw [visits]; decide

def matrices := listRows catalogue

theorem census_count : matrices.length = 99161 :=
  (list_length catalogue_ok small_catalogue).trans visits

theorem census_member {rs : Grove} {m : Block} {u : Short.Slots}
    (h : accept rs m = true) (k : Layout rs m u) :
    ∃ p ∈ matrices, Matches (mult u) p := by
  apply list_member catalogue_ok small_catalogue (coded k.ok (layout_total k))
  rw [profile_codes]
  exact List.mem_map.mpr ⟨_,layout_profile h k,rfl⟩

def Realized (p : Nat) : Prop :=
  ∃ rs m u, accept rs m = true ∧ Layout rs m u ∧ Matches (mult u) p

theorem census_iff : searchAt 9 17 = true ↔ ∃ p ∈ matrices, Realized p := by
  rw [search_iff]
  constructor
  · rintro ⟨rs,m,h⟩
    obtain ⟨u,k⟩ := ordered_layout h
    obtain ⟨p,hp,r⟩ := census_member h k
    exact ⟨p,hp,rs,m,u,h,k,r⟩
  rintro ⟨_,_,rs,m,_,h,_,_⟩
  exact ⟨rs,m,h⟩

theorem census_closed (no : ∀ p ∈ matrices, ¬ Realized p) : searchAt 9 17 = false := by
  apply Bool.eq_false_iff.mpr
  intro b
  obtain ⟨p,hp,r⟩ := census_iff.mp b
  exact no p hp r

theorem physical_census (c : Circuit) (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) (b : totalCNOTs c ≤ 37) :
    ∃ p ∈ matrices, Realized p := census_iff.mp (direct_case37 c hc v b)

end Phase2M.Coverage.Packed
