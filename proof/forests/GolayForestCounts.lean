import Proof.GolayForestProfiles
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! Exhaustive first-stage counts using the kernel's definitional equality. -/
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

theorem count_nine : nine.length = 2087 := by decide +kernel
theorem count_ten : ten.length = 3410 := by decide +kernel

theorem at_most_25 : nine.all (fun u => u.all (· ≤ 25)) = true := by decide +kernel
theorem at_most_24 : ten.all (fun u => u.all (· ≤ 24)) = true := by decide +kernel

theorem cap_degree {rs : Grove} {m : Block} (h : accept rs m = true) :
    (∀ a ∈ rs, leaves a ≤ 25) ∧ (m ≠ [] → m.length ≤ 24 ∧ ∀ a ∈ rs, leaves a ≤ 24) := by
  rcases degree_coverage h with ⟨z,d,hd,p⟩|⟨_,d,hd,p⟩
  · refine ⟨fun a ha => ?_,fun n => False.elim (n z)⟩
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp at_most_25 d hd) _
      (p.mem_iff.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)))
  have u (i) (hi : i ∈ m.length :: rs.map leaves) : i ≤ 24 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp at_most_24 d hd) _ (p.mem_iff.mpr hi))
  have b (a) (ha : a ∈ rs) : leaves a ≤ 24 :=
    u _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  exact ⟨fun _ ha => Nat.le_trans (b _ ha) (by decide),fun _ => ⟨u _ List.mem_cons_self,b⟩⟩

end Phase2M.Coverage
