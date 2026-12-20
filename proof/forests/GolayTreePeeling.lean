import Proof.GolayTreePieces

/-! EXP-088. Remove a degree-one vertex of the zero graph, carrying
its two arms as one new arm at its neighbor. This procedure preserves
all paints on the remaining vertices. No simplicity hypothesis. -/
namespace Phase2M.Coverage
variable {goal credit : Nat}
open Golay Bound Bound.Short

abbrev Slots := V → List Limb

def fee (a : Net) (t : Slots) (i : V) :=
  if deg a i = 0 then Bound.Check.cost (leaves (t i)) else 0

def marked (l : Block) (t : Slots) (f : Paint) (j : V) :=
  sum l (fun i => if f i then bag (t i) j else 0)

structure Pool (goal credit : Nat) (g a : Net) (l : Block) (t : Slots) : Prop where
  nd : l.Nodup
  ep : ∀ e ∈ a, e.u ∈ l ∧ e.v ∈ l
  balance : a.length + goal = l.length
  price : sum l (fee a t) ≤ credit
  arity : ∀ i ∈ l, deg a i + (t i).length = 3 ∨
    (deg a i = 0 ∧ (t i).length = 2 ∧ leaves (t i) = 2)
  tip : ∀ i ∈ l, ∀ r ∈ t i, LegalArm g r
  full : ∀ j, marked l t (fun _ => true) j = deg (ones g) j
  lift : ∀ f, Shown g (cut a f) (marked l t f)

def seeds (g : Net) : Slots := fun i => List.replicate (deg (ones g) i) (.tip i)

theorem seed_size (g : Net) (i : V) :
    (seeds g i).length = deg (ones g) i ∧ leaves (seeds g i) = deg (ones g) i := by
  have h (n : Nat) : leaves (List.replicate n (.tip i)) = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [leaves,List.replicate_succ,Limb.size] at ih ⊢; omega
  exact ⟨List.length_replicate,h _⟩

theorem seed_bag (g : Net) (i j : V) : bag (seeds g i) j = hit i j * deg (ones g) j := by
  have h (n : Nat) : bag (List.replicate n (.tip i)) j = hit i j * n := by
    induction n with
    | zero => simp [bag]
    | succ n ih =>
      unfold bag at ih ⊢
      rw [List.replicate_succ,sum_cons,ih,Limb.marks,Nat.mul_succ,Nat.add_comm]
  unfold seeds
  rw [h]
  by_cases e : i = j
  · rw [e]
  simp [hit_ne e]

variable {g a : Net} {l : Block} {t : Slots}

theorem initial_pool (G : Board goal credit g l) : Pool goal credit g (zeros g) l (seeds g) := by
  have ep (e) (he : e ∈ zeros g) := G.ep e (List.mem_filter.mp he).1
  refine ⟨G.nd,ep,G.balance,?_,?_,?_,?_,?_⟩
  · apply Nat.le_trans _ G.price
    apply sum_le
    intro x hx
    unfold fee smallWeight
    rw [← zero_deg,(seed_size g x).2]
    by_cases z : deg (zeros g) x = 0
    · have d := deg_both g x
      have b := G.degs x hx
      rw [ite_eq_left z,ite_eq_left z]
      unfold Bound.Check.cost
      (repeat' split) <;> omega
    simp [z]
  · intro i hi
    have d := deg_both g i
    have b := G.degs i hi
    rw [← zero_deg] at b
    rw [(seed_size g i).1,(seed_size g i).2]
    omega
  · intro i _ r hr
    rw [(List.mem_replicate.mp hr).2]
    exact .tip _
  · intro j
    have eq : marked l (seeds g) (fun _ => true) j =
        sum l (fun i => deg (ones g) j * hit i j) := by
      apply sum_eq
      intro i _
      simp [seed_bag,Nat.mul_comm]
    rw [eq,factor,select_sum l G.nd]
    by_cases mem : j ∈ l
    · simp [sel,mem]
    have z : deg (ones g) j = 0 := by
      rw [← sum0 (ones g)]
      apply sum_eq
      intro e he
      obtain ⟨a,b⟩ := G.ep e (List.mem_filter.mp he).1
      rw [hit_ne (show j ≠ e.u from fun u => mem (u.symm ▸ a)),
          hit_ne (show j ≠ e.v from fun u => mem (u.symm ▸ b))]
    simp [z]
  · intro f
    let h : Paint := fun i => decide (i ∈ l) && f i
    refine ⟨h,?_,?_⟩
    · apply Nat.le_of_eq
      apply sum_eq
      intro e he
      simp [h,(ep e he).1,(ep e he).2]
    intro j
    have eq : marked l (seeds g) f j =
        sum l (fun i => (if f j then deg (ones g) j else 0) * hit i j) := by
      apply sum_eq
      intro i _
      rw [seed_bag]
      by_cases e : i = j
      · simp [e]
      simp [hit_ne e]
    rw [eq,factor,select_sum l G.nd]
    by_cases mem : j ∈ l <;> simp [h,sel,mem]

theorem vertex_paint (h : Pool goal credit g a l t) {x : V} (m : x ∈ l) :
    Shown g (deg a x) (bag (t x)) := by
  let f : Paint := fun j => decide (j = x)
  obtain ⟨p,b,c⟩ := h.lift f
  have le : cut a f ≤ deg a x := by
    apply sum_le
    intro e _
    simp only [f,hit,diff,eq_comm (a:=x)]
    cases decide (e.u = x) <;> cases decide (e.v = x) <;> decide
  refine ⟨p,Nat.le_trans b le,?_⟩
  intro j
  rw [← c]
  have perm := List.perm_cons_erase m
  unfold marked
  rw [sum_perm perm,sum_cons]
  have z : sum (l.erase x) (fun i => if f i then bag (t i) j else 0) = 0 := by
    refine Eq.trans ?_ (sum0 (l.erase x))
    apply sum_eq
    intro i hi
    have ne : i ≠ x := fun e => h.nd.not_mem_erase (e ▸ hi)
    simp [f,ne]
  simp [f] at z ⊢
  exact z

structure Strip (a b : Net) (x y : V) : Prop where
  shorter : b.length + 1 = a.length
  mem : b ⊆ a
  neighbor : ∀ l : Block, (∀ e ∈ a, e.u ∈ l ∧ e.v ∈ l) → y ∈ l
  diff : x ≠ y
  lost : deg b x = 0
  next : deg a y = deg b y + 1
  unchanged : ∀ j, j ≠ x → j ≠ y → deg a j = deg b j
  invariant : ∀ f, f x = f y → cut a f = cut b f

theorem strip {x} (one : deg a x = 1) : ∃ b y, Strip a b x y := by
  have some : ∃ e ∈ a, x = e.u ∨ x = e.v := by
    apply Classical.byContradiction
    intro bad
    have z : deg a x = 0 := by
      rw [← sum0 a]
      apply sum_eq
      intro e he
      rw [hit_ne (show x ≠ e.u from fun t => bad ⟨e,he,.inl t⟩),
        hit_ne (show x ≠ e.v from fun t => bad ⟨e,he,.inr t⟩)]
    omega
  obtain ⟨e,he,z⟩ := some
  let b := a.erase e
  have perm : a.Perm (e::b) := List.perm_cons_erase he
  have len := perm.length_eq
  rw [List.length_cons] at len
  have d (i) : deg a i = hit i e.u + hit i e.v + deg b i := by rw [(samePerm perm).d]; rfl
  have q := d x
  have u : e.u ≠ e.v := by
    intro eq
    rw [one] at q
    rw [eq] at z q
    rw [z.elim id id,hit_self] at q
    omega
  have eq (j) (m : j ≠ e.u) (n : j ≠ e.v) : deg a j = deg b j := by
    rw [d,hit_ne m,hit_ne n]; simp
  have c (f : Paint) (p : f e.u = f e.v) : cut a f = cut b f := by
    rw [(samePerm perm).c]
    simp [cut,diff,p]
  rcases z with rfl|rfl
  · rw [hit_self,hit_ne u] at q
    exact ⟨b,e.v,len.symm,List.erase_subset,fun _ ep => (ep _ he).2,u,by omega,
      by rw [d,hit_ne (Ne.symm u),hit_self]; omega,eq,c⟩
  rw [hit_self,hit_ne (Ne.symm u)] at q
  exact ⟨b,e.u,len.symm,List.erase_subset,fun _ ep => (ep _ he).1,Ne.symm u,by omega,
    by rw [d,hit_ne u,hit_self]; omega,fun j t v => eq j v t,fun f t => c f t.symm⟩

end Phase2M.Coverage
