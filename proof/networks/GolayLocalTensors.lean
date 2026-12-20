import Proof.GolayTensorPhases

/-! Complete commuting restrictions to pure local stabilizer tableaux.
A maximal commuting group closed under local restriction is a tensor
product. The signed multiplication law fixes the phase on each product
from the phases of its disjoint factors. -/
namespace Golay.Tensor
open Cut
variable {α : Type}

def localize (a : α → Site) (f : Paint) (x : Word α) : Word α :=
  fun i => if f (a i) then x i else off

def Compatible (l : List α) (a : α → Site) (x y : Word α) := ∀ f : Paint,
  paritySum (fun i => f (a i) && sym (x i) (y i)) l = false

theorem compatible_symm {l : List α} {a : α → Site} {x y} (h : Compatible l a x y) :
    Compatible l a y x := by
  intro f
  rw [parity_congr (l := l) (f := fun i => f (a i) && sym (y i) (x i)) (g := fun i => f (a i) && sym (x i) (y i)) (by intro i _; rw [sym_comm])]
  exact h f

theorem compatible_comm {l : List α} {a : α → Site} {x y} (h : Compatible l a x y) :
    Comm l x y := by
  rw [comm_iff]
  simpa using h (fun _ => true)

theorem compatible_iff (l : List α) (a : α → Site) (x y : Word α) :
    Compatible l a x y ↔ ∀ f, Comm l x (localize a f y) := by
  have e (f) : paritySum (fun i => f (a i) && sym (x i) (y i)) l =
      paritySum (fun i => sym (x i) (localize a f y i)) l := by
    apply parity_congr
    intro i _
    cases h : f (a i) <;> simp [localize,h]
  simp only [Compatible,e,comm_iff]

structure Pure (l : List α) (M : Word α → Prop) (s : Word α → Phase) : Prop where
  identity : M zeroW ∧ s zeroW = unitPhase
  closed : Closed M
  multiplication : Signs l M s
  commute : ∀ x y, M x → M y → Comm l x y
  maximal : ∀ x, (∀ y, M y → Comm l x y) → M x

structure ProductTableau (l : List α) (a : α → Site) (M : Word α → Prop)
    (s : Word α → Phase) : Prop extends Pure l M s where
  split : ∀ f x, M x → M (localize a f x)
  local_commute : ∀ x y, M x → M y → Compatible l a x y

theorem ProductTableau.parts {l : List α} {a : α → Site} {M s} (h : ProductTableau l a M s)
    (f : Paint) (x : Word α) :
    let u := localize a f x
    let v := localize a (fun z => !f z) x
    (M x ↔ M u ∧ M v) ∧ (M x → s x = mulPhase (s u) (s v) false) := by
  intro u v
  have hv : addW u v = x := by
    funext i; cases h : f (a i) <;> simp [addW,u,v,localize,h,off,mix]
  have ht : twist l u v = false := by
    apply parity_zero
    intro i _
    cases h : f (a i) <;> simp [u,v,localize,h,off]
  refine ⟨⟨fun hx => ⟨h.split _ _ hx,h.split _ _ hx⟩,
      fun p => hv ▸ h.closed u v p.1 p.2⟩,?_⟩
  intro hx
  exact (congrArg s hv.symm).trans (by rw [h.multiplication _ _ (h.split _ _ hx) (h.split _ _ hx),ht])

structure Complete (l : List α) (a : α → Site) (M : Word α → Prop) : Prop where
  commute : ∀ x y, M x → M y → Compatible l a x y
  saturated : ∀ x, (∀ y, M y → Compatible l a x y) → M x

theorem Complete.split {l : List α} {a : α → Site} {M} (h : Complete l a M)
    (f : Paint) (x) (hx : M x) : M (localize a f x) := by
  apply h.saturated
  intro y hy g
  have e : ∀ i ∈ l, (g (a i) && sym (localize a f x i) (y i)) =
        ((g (a i) && f (a i)) && sym (x i) (y i)) := by
    intro i _
    cases hb : f (a i) <;> simp [localize,hb]
  rw [parity_congr e]
  exact h.commute _ _ hx hy (fun z => g z && f z)

theorem Complete.closed {l : List α} {a : α → Site} {M} (h : Complete l a M) : Closed M := by
  intro x y hx hy
  apply h.saturated
  intro z hz
  rw [compatible_iff]
  intro f
  have e : twist l x (localize a f z) = twist l (localize a f z) x :=
    compatible_comm (h.commute _ _ hx (h.split _ _ hz))
  have d : twist l y (localize a f z) = twist l (localize a f z) y :=
    compatible_comm (h.commute _ _ hy (h.split _ _ hz))
  unfold Comm
  rw [twist_left,twist_right,e,d]

theorem Complete.product {l : List α} {a : α → Site} {M} (h : Complete l a M)
    {s} (sign : Signs l M s) (zero : M zeroW ∧ s zeroW = unitPhase) :
    ProductTableau l a M s := by
  refine ⟨⟨zero,h.closed,sign,fun x y hx hy => compatible_comm (h.commute x y hx hy),?_⟩,
    h.split,h.commute⟩
  intro x hxy
  apply h.saturated
  intro y hy
  exact (compatible_iff _ _ _ _).mpr fun f => hxy _ (h.split f y hy)

theorem complete_local (l : List α) (all : ∀ i, i ∈ l) (a : α → Site)
    {ι : Type} (r : ι → Word α) (h : ∀ p q, Compatible l a (r p) (r q)) :
    ∃ M, Complete l a M ∧ ∀ p, M (r p) := by
  have aux (T : List (Word α)) : ∃ M : Word α → Prop, (∀ p, M (r p)) ∧
      (∀ x y, M x → M y → Compatible l a x y) ∧
      (∀ x ∈ T, (∀ y, M y → Compatible l a x y) → M x) := by
    induction T with
    | nil =>
      refine ⟨fun x => ∃ p, r p = x,fun p => ⟨p,rfl⟩,?_,by simp⟩
      rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
      exact h _ _
    | cons t T ih =>
      obtain ⟨M,inc,co,done⟩ := ih
      by_cases ok : ∀ y, M y → Compatible l a t y
      · refine ⟨fun x => M x ∨ x = t,fun p => Or.inl (inc p),?_,?_⟩
        · rintro x y (hx|rfl) (hy|rfl)
          · exact co _ _ hx hy
          · exact compatible_symm (ok _ hx)
          · exact ok _ hy
          intro f
          exact parity_zero (by simp)
        intro x hx k
        rcases List.mem_cons.mp hx with e|e
        · exact Or.inr e
        exact Or.inl (done _ e (fun y hy => k _ (Or.inl hy)))
      refine ⟨M,inc,co,?_⟩
      intro x hx k
      rcases List.mem_cons.mp hx with rfl|e
      · exact False.elim (ok k)
      exact done _ e k
  obtain ⟨T,ht⟩ := all_words l all
  obtain ⟨M,inc,co,done⟩ := aux T
  exact ⟨M,⟨co,fun x => done x (ht x)⟩,inc⟩

end Golay.Tensor
