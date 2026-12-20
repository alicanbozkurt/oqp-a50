import Proof.GolayUnitExpansion

/-! EXP-083. Degrees count the two ends of an internal unit edge.
Closed blocks are allowed to contain more than one zero component. -/
namespace Phase2M.Components
open Golay Bound Bound.Short

variable {g : Net} {l u : Block} {F : Family} {ψ : Wave}

theorem balance (one : ∀ e ∈ g, e.w ≤ 1) (nd : u.Nodup)
    (cl : Closed (zeros g) u) :
    degree g u = inside g (sel u) + touch g (sel u) ∧
    touch g (sel u) = inside g (sel u) + cut g (sel u) := by
  have base := balances (g:=g) (fun e he => Nat.le_trans (one e he) (by decide)) nd
  have weights (x : V) : deg (ones g) x = Bound.load g x := by
    unfold deg ones Bound.load
    rw [← sum_perm (zero_perm g) (fun e => (hit x e.u + hit x e.v) * e.w),app]
    have a : sum (zeros g) (fun e => (hit x e.u + hit x e.v) * e.w) = 0 := by
      rw [← sum0 (zeros g)]
      apply sum_eq
      intro e he
      have z : e.w = 0 := by simpa using (List.mem_filter.mp he).2
      simp [z]
    rw [a,Nat.zero_add]
    apply sum_eq
    intro e he
    obtain ⟨inG,ne⟩ := List.mem_filter.mp he
    have := one e inG
    simp at ne
    rw [show e.w = 1 by omega,Nat.mul_one]
  constructor
  · unfold degree
    rw [show deg (ones g) = Bound.load g from funext weights]
    exact base.2.1
  unfold touch inside cut
  rw [← linear]
  apply sum_eq
  intro e he
  by_cases zero : e.w = 0
  · have eq : sel u e.u = sel u e.v := by
      simp [sel,cl e (List.mem_filter.mpr ⟨he,by simp [zero]⟩)]
    simp [zero,eq,diff]
  have := one e he
  rw [show e.w = 1 by omega]
  cases sel u e.u <;> cases sel u e.v <;> rfl

/-- This identity uses the actual zero-degree sum, so it includes isolated
subdivisions and components with cycles. Here k counts cubic vertices only. -/
theorem component_degree {k β : Nat} (arity : sum u (deg g) = 2*u.length + k)
    (cycles : sum u (deg (zeros g)) + 2 = 2*(u.length + β)) :
    degree g u + 2*β = k+2 := by
  have := amount_add g u
  omega

theorem subdivision_degree {x : V} (d : deg g x = 2) (p : plainEnds g x = 0) :
    degree g [x] = 2 := by
  have eq := deg_both g x
  rw [zero_deg,p] at eq
  simp [degree]
  omega

theorem component_count {c β t vertices plain : Nat}
    (v : vertices = 28+t) (e : plain = 19+t) (cycles : plain+c = vertices+β) :
    c = 9+β := by omega

theorem unit_omission (s : Strong ψ F) (r : exactRay ψ) (h : Routed F g l)
    (one : ∀ e ∈ g, e.w ≤ 1) (f : Paint) (lo : inside g f ≤ 7)
    (small : cut g f ≤ 8) : touch g f ≤ cut g f + 1 := by
  apply Nat.le_of_not_gt
  intro bad
  let a := max (inside g f) (cut g f + 2)
  have both : inside g f ≤ touch g f := by
    apply sum_le; intro e _
    cases f e.u <;> cases f e.v <;> simp
  have := (Bound.Short.restrict s r h.allCuts h.weights 1 one f a (by unfold a; omega)
    (by unfold a; omega)).2 (by unfold a; omega) (by unfold a; omega)
  omega

theorem component_caps (s : Strong ψ F) (r : exactRay ψ) (h : Routed F g l)
    (one : ∀ e ∈ g, e.w ≤ 1) (nd : u.Nodup) (cl : Closed (zeros g) u) :
    (degree g u ≤ 7 → inside g (sel u) = 0) ∧
    (degree g u ≤ 12 → inside g (sel u) ≤ 1) ∧
    (2 ≤ inside g (sel u) → inside g (sel u) ≤ 7 → 9 ≤ cut g (sel u)) := by
  obtain ⟨a,b⟩ := balance one nd cl
  have cap := unit_omission s r h one (sel u)
  refine ⟨?_,?_,by intros; omega⟩
  · intro d
    by_cases z : inside g (sel u) = 0
    · exact z
    have pick := Bound.Short.restrict s r h.allCuts h.weights 1 one (sel u)
    obtain ⟨S,w,e⟩ := (pick _ (by omega : inside g (sel u) ≤ touch g (sel u)) (Nat.le_refl _)).1
    have := terminal_cut s r e (by omega)
    omega
  · intro d
    omega

theorem degree_eight (s : Strong ψ F) (r : exactRay ψ) (h : Routed F g l)
    (one : ∀ e ∈ g, e.w ≤ 1) (nd : u.Nodup) (cl : Closed (zeros g) u)
    (d : degree g u = 8) :
    inside g (sel u) ≤ 1 ∧
    (inside g (sel u) = 1 → cut g (sel u) = 6 ∧ touch g (sel u) = 7 ∧
      ∃ S, bw S = 7 ∧ Enc F S 6 ∧ ConstCheck S true) := by
  refine ⟨(component_caps s r h one nd cl).2.1 (by omega),?_⟩
  intro j
  obtain ⟨a,b⟩ := balance one nd cl
  have cap : cut g (sel u) = 6 := by omega
  have n : touch g (sel u) = 7 := by omega
  obtain ⟨S,w,e⟩ := (Bound.Short.restrict s r h.allCuts h.weights 1 one (sel u) 7
    (by omega) (by omega)).1
  rw [cap] at e
  exact ⟨cap,n,S,w,e,(seven_cut s r e w (by decide)).1⟩

end Phase2M.Components
