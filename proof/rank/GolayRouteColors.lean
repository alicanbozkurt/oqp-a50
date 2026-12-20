import Proof.GolayJointCapacity

/-! EXP-088. Use a single run for the full Boolean interval between
internal and incident marks. The histogram forces variable colors to
have multiplicity one, even on parallel edges. -/
namespace Phase2M.Colors
open Golay Bound Bound.Short Phase2M.Ports

def varying (k : Nat) : Color
  | 0 => false
  | 1 => true
  | n+2 => n.testBit k

def Allowed (x : Color) := x = flat false ∨ x = flat true ∨ ∃ k, x = varying k

theorem varying_eq {j k : Nat} : varying j = varying k ↔ j = k := by
  constructor
  · intro h
    have e := congrFun h (2^j+2)
    simpa [varying,Nat.testBit_two_pow] using e
  exact fun e => e ▸ rfl

noncomputable def flag (j : Nat) (x : Color) : Nat := by
  classical
  exact (decide (x = varying j)).toNat

@[simp] theorem flag_flat (j : Nat) (b : Bool) : flag j (flat b) = 0 := by
  have ne : flat b ≠ varying j := by
    intro eq
    have := congrFun eq 0
    have := congrFun eq 1
    cases b <;> simp_all [flat,varying]
  simp [flag,ne]

@[simp] theorem flag_eq (j k : Nat) : flag j (varying k) = if k = j then 1 else 0 := by
  by_cases eq : k = j <;> simp [flag,varying_eq,eq]

structure Record (b : Bill) (base slots internal incident cost : Nat) : Prop where
  cap : ∀ i, b (.inl i) = cost
  small : b (.inr (fun t => (t 0).toNat)) = internal
  large : b (.inr (fun t => (t 1).toNat)) = incident
  only : ∀ p : Color → Nat, p (flat false) = 0 → p (flat true) = 0 →
    (∀ j, p (varying j) = 0) → b (.inr p) = 0
  once : ∀ j, b (.inr (flag j)) ≤ if base ≤ j ∧ j < base + slots then 1 else 0

theorem record_add {b d : Bill} {i s n c a k u v t}
    (h : Record b i 1 s n c) (g : Record d (i+1) a k u v) (eq : t = a+1) :
    Record (b ⊕ₙ d) i t (s+k) (n+u) (c+v) := by
  refine ⟨fun j => by rw [Short.plus,h.cap,g.cap],by rw [Short.plus,h.small,g.small],
    by rw [Short.plus,h.large,g.large],?_,?_⟩
  · intro p x y z
    rw [Short.plus,h.only p x y z,g.only p x y z]
  intro j
  have y := h.once j
  have w := g.once j
  unfold Short.plus
  split at y <;> split at w <;> split <;> omega

theorem one_record (x y : Bool) (w k : Nat) (le : w ≤ 1) :
    ∃ b, Path (flat x) (flat y) w b ∧
      Record b k 1 (if x && y then w else 0) (if x || y then w else 0) (diff x y) := by
  rcases (show w = 0 ∨ w = 1 by omega) with rfl|rfl
  · refine ⟨_,.none,?_⟩
    constructor <;> simp [Short.cost,flat]
  cases x <;> cases y
  · refine ⟨_,.one (flat false),?_⟩
    constructor <;> simp [Short.plus,wire,Short.cost,diff] <;> intros <;> first | rfl | assumption
  · refine ⟨_,.one (varying k),?_⟩
    constructor
    · intro j; simp [Short.plus,Short.cost,wire,flat,diff]; cases varying k j <;> rfl
    · rfl
    · rfl
    · intro p _ _ h; simp [Short.plus,wire,Short.cost,h]
    · intro j; simp [Short.plus,Short.cost,wire]; (repeat' split) <;> omega
  · refine ⟨_,.one (varying k),?_⟩
    constructor
    · intro j; simp [Short.plus,Short.cost,wire,flat,diff]; cases varying k j <;> rfl
    · rfl
    · rfl
    · intro p _ _ h; simp [Short.plus,wire,Short.cost,h]
    · intro j; simp [Short.plus,Short.cost,wire]; (repeat' split) <;> omega
  · refine ⟨_,.one (flat true),?_⟩
    constructor <;> simp [Short.plus,wire,Short.cost,diff] <;> intros <;> first | rfl | assumption

theorem simultaneous (g : Net) (unit : ∀ e ∈ g, e.w ≤ 1) (f : Paint) (k : Nat) :
    ∃ b, Run (fun v => flat (f v)) g b ∧ Record b k g.length (inside g f) (touch g f) (cut g f) := by
  induction g generalizing k with
  | nil =>
    refine ⟨_,.nil,?_⟩
    constructor <;> simp [blank,inside,touch,cut,sum]
  | cons e t ih =>
    obtain ⟨b,h,a⟩ := one_record (f e.u) (f e.v) e.w k (unit _ List.mem_cons_self)
    obtain ⟨d,r,j⟩ := ih (fun q hq => unit q (List.mem_cons_of_mem _ hq)) (k+1)
    exact ⟨_,.cons h r,record_add a j rfl⟩

theorem valid_colors {b : Bill} {i a s t c} (h : Record b i a s t c)
    {x : Wire → Color} (hist : ∀ p, total (fun j => p (x j)) = b (.inr p)) :
    (∀ j, Allowed (x j)) ∧ (∀ j k n, x j = varying n → x k = varying n → j = k) := by
  classical
  constructor
  · let bad (p : Color) := if Allowed p then 0 else 1
    have u := h.only bad (ite_eq_left (.inl rfl)) (ite_eq_left (.inr (.inl rfl)))
      (fun n => ite_eq_left (.inr (.inr ⟨n,rfl⟩)))
    intro j
    have e := hist bad
    rw [total_erase j,u] at e
    by_cases y : Allowed (x j)
    · exact y
    have z : bad (x j) = 1 := by simp [bad,y]
    omega
  intro j k n hj hk
  apply Classical.byContradiction
  intro ne
  let f (a : Wire) := if a = j ∨ a = k then 1 else 0
  have u : total f = 2 := by
    rw [total_pair j k ne _ (by intro i p q; simp [f,p,q])]
    simp [f]
  have v : total f ≤ total (fun i => flag n (x i)) := by
    apply total_le
    intro i
    by_cases y : i = j ∨ i = k
    · rcases y with rfl|rfl <;> simp [f,hj,hk]
    simp [f,y]
  rw [u,hist] at v
  have hc := h.once n
  split at hc <;> omega

theorem as_number (x : Wire → Color) (s : Bits)
    (unique : ∀ j k n, x j = varying n → x k = varying n → j = k) (l : List Wire) :
    ∃ m : Nat, ∀ j ∈ l, ∀ n, x j = varying n → m.testBit n = s j := by
  classical
  suffices ∃ m : Nat, ∀ n, m.testBit n = true ↔
      ∃ j ∈ l, x j = varying n ∧ s j = true by
    obtain ⟨m,hm⟩ := this
    refine ⟨m,?_⟩
    intro j hj n hn
    apply Bool.eq_iff_iff.mpr
    rw [hm]
    constructor
    · rintro ⟨k,_,e,h⟩
      exact (unique k j n e hn) ▸ h
    exact fun h => ⟨j,hj,hn,h⟩
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons j l ih =>
    obtain ⟨m,hm⟩ := ih
    by_cases yes : ∃ n, x j = varying n ∧ s j = true
    · obtain ⟨k,hk,a⟩ := yes
      refine ⟨2^k ||| m,?_⟩
      intro n
      rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,hm]
      simp [hk,varying_eq,a]
    refine ⟨m,?_⟩
    intro n
    rw [hm]
    have no : ¬(x j = varying n ∧ s j = true) := fun e => yes ⟨n,e⟩
    simp [no]

theorem route_interval {F : Family} {g : Net} (rt : Routes F g [])
    (unit : ∀ e ∈ g, e.w ≤ 1) (f : Paint) :
    ∃ s l, bw s = inside g f ∧ bw l = touch g f ∧ On s l ∧
      ∀ t, On s t → On t l → Enc F t (cut g f) := by
  obtain ⟨b,h,r⟩ := simultaneous g unit f 0
  have legal := rt (fun v => flat (f v)) b h
  rw [leaves_nil,zero_plus] at legal
  obtain ⟨x,enc,hist⟩ := legal
  obtain ⟨valid,unique⟩ := valid_colors r hist
  refine ⟨fun i => x i 0, fun i => x i 1, (hist (fun p => (p 0).toNat)).trans r.small,
    (hist (fun p => (p 1).toNat)).trans r.large,?_,?_⟩
  · intro i a
    rcases valid i with e|e|⟨k,e⟩ <;> simp [e,flat,varying] at a ⊢
  intro t st tl
  obtain ⟨m,hm⟩ := as_number x t unique wires
  have eq : (fun i => x i (m+2)) = t := by
    funext i
    rcases valid i with e|e|⟨k,e⟩
    · have a := tl i (by simp [e,flat])
      simp [e,flat,a]
    · have a := on_active st i (by simp [e,flat])
      simp [e,flat,a]
    · rw [e]
      exact hm i (List.mem_finRange _) k e
  have result := enc (m+2)
  rw [eq,r.cap] at result
  exact result

end Phase2M.Colors
