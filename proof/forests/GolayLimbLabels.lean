import Proof.GolayEndTags
namespace Phase2M.Coverage
variable {goal credit : Nat}
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! Every forest lifts to a permutation of precisely 46 distinct ends. -/
def Limb.tips : Limb → List Nat
  | .tip x => [x]
  | .fork a b => a.tips ++ b.tips

def Limb.rename (f : Nat → Nat) : Limb → Limb
  | .tip x => .tip (f x)
  | .fork a b => .fork (a.rename f) (b.rename f)

def army (s : List Limb) := s.flatMap Limb.tips
def parade (rs : List (List Limb)) := rs.flatMap army

theorem counts (u : Limb) (j) : u.tips.count j = u.marks j := by
  induction u with
  | tip i => by_cases x : i = j <;> simp [Limb.tips,Limb.marks,hit,x]
  | fork a b ha hb => simp [Limb.tips,Limb.marks,ha,hb]

theorem army_count (u : List Limb) (j) : (army u).count j = bag u j := by
  induction u with
  | nil => rfl
  | cons a b ih => simp [army,bag] at ih ⊢; rw [counts,ih]

theorem parade_count (rs : List (List Limb)) (j) : (parade rs).count j = combined rs j := by
  induction rs with
  | nil => rfl
  | cons a b ih => simp [parade,combined] at ih ⊢; rw [army_count,ih]

def Liftable {α : Type} (r : Nat → Nat) (read : α → List Nat) (f : α → α) :=
  ∀ (u : α) (s : List Nat), s.map r = read u → ∃ v, read v = s ∧ f v = u

theorem lift_arm (r : Nat → Nat) : Liftable r Limb.tips (Limb.rename r) := by
  intro u
  induction u with
  | tip i =>
    intro s e
    obtain ⟨x,l,rfl,h,q⟩ := List.map_eq_cons_iff.mp e
    have z : l = [] := by simpa using q
    exact ⟨.tip x,by rw [z]; rfl,by simp [Limb.rename,h]⟩
  | fork a b ha hb =>
    intro s e
    obtain ⟨x,y,rfl,u,v⟩ := List.map_eq_append_iff.mp e
    obtain ⟨a',t,w⟩ := ha x u
    obtain ⟨b',k,q⟩ := hb y v
    exact ⟨.fork a' b',by rw [Limb.tips,t,k],by rw [Limb.rename,w,q]⟩

theorem lift_lists {α : Type} {r read} {f : α → α} (a : Liftable r read f) :
    Liftable r (List.flatMap read) (List.map f) := by
  intro us
  induction us with
  | nil =>
    intro s e
    have z : s = [] := by simpa using e
    exact ⟨[],z.symm,rfl⟩
  | cons u us ih =>
    intro s e
    obtain ⟨x,y,rfl,v,w⟩ := List.map_eq_append_iff.mp e
    obtain ⟨j,m,k⟩ := a u x v
    obtain ⟨t,b,c⟩ := ih y w
    exact ⟨j::t,by simp [m,b],by simp [k,c]⟩

theorem left_count {g : Net} {rest} (e : Shown g 0 rest) :
    ∃ l : List Nat, ∀ j, l.count j = rest j := by
  obtain ⟨f,_,b⟩ := e
  refine ⟨(ends (ones g)).filter f,fun j => ?_⟩
  rw [b]
  by_cases k : f j = true
  · rw [List.count_filter k,ends_count,ite_eq_left k]
  rw [ite_eq_right k]
  apply List.count_eq_zero.mpr
  simp [k]

variable {g : Net} {l : Block} {rs : List (List Limb)} {rest : V → Nat}

theorem label_all (d : Board goal credit g l) (h : Forest goal credit g rs rest) :
    ∃ (t : List (List Limb)) (m : List Nat), (parade t ++ m).Perm tags ∧
      t.map (List.map (Limb.rename (source (ones g)))) = rs ∧
      ∀ j, (m.map (source (ones g))).count j = rest j := by
  obtain ⟨u,e⟩ := left_count h.remaining
  have k : (tags.map (source (ones g))).Perm (parade rs ++ u) := by
    rw [tags_map d]
    exact List.perm_iff_count.mpr fun j => by
      rw [ends_count,List.count_append,parade_count,e,h.cover]
  obtain ⟨v,p,q⟩ := perm_lift _ _ _ k
  obtain ⟨a,b,rfl,r,t⟩ := List.map_eq_append_iff.mp q
  obtain ⟨s,m,n⟩ := lift_lists (lift_lists (lift_arm (source (ones g)))) rs a r
  exact ⟨s,b,by unfold parade army; rw [m]; exact p,n,fun j => by rw [t,e]⟩

end Phase2M.Coverage
