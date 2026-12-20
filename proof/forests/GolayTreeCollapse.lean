import Proof.GolayTreePeeling

/-! EXP-088. A complete peeling step and its terminal partition. -/
namespace Phase2M.Coverage
variable {goal credit : Nat}
open Golay Bound Bound.Short
variable {g a b : Net} {l : Block} {t : Slots} {x y : V}

def graft (t : Slots) (y : V) (p q : Limb) : Slots :=
  fun j => if j = y then (.fork p q)::t j else t j

def echo (x y : V) (f : Paint) : Paint := fun i => if i = x then f y else f i

theorem mark_merge (h : Pool goal credit g a l t) (hx : x ∈ l) (z : Strip a b x y)
    {p q} (s : t x = [p,q]) (f : Paint) :
    marked (l.erase x) (graft t y p q) f = marked l t (echo x y f) := by
  have hy := z.neighbor _ h.ep
  have mem := (List.mem_erase_of_ne (Ne.symm z.diff)).mpr hy
  let r := (l.erase x).erase y
  have p1 : l.Perm (x::l.erase x) := List.perm_cons_erase hx
  have p2 : (l.erase x).Perm (y::r) := List.perm_cons_erase mem
  funext j
  have same : sum r (fun i => if f i then bag (graft t y p q i) j else 0) =
      sum r (fun i => if echo x y f i then bag (t i) j else 0) := by
    apply sum_eq
    intro i hi
    have ne : i ≠ y := fun e => (h.nd.erase x).not_mem_erase (e ▸ hi)
    have nx : i ≠ x := fun e => h.nd.not_mem_erase (e ▸ List.erase_subset hi)
    simp [graft,ne,echo,nx]
  unfold marked
  rw [sum_perm p2, sum_cons, sum_perm p1,sum_cons, sum_perm p2,sum_cons,same]
  cases e : f y <;> simp [graft,echo,s,Limb.marks,bag,e,Ne.symm z.diff,Nat.add_assoc]

theorem peel (h : Pool goal credit g a l t) (hx : x ∈ l) (one : deg a x = 1) (z : Strip a b x y) :
    ∃ u, Pool goal credit g b (l.erase x) u := by
  have hy := z.neighbor _ h.ep
  have mem := (List.mem_erase_of_ne (Ne.symm z.diff)).mpr hy
  obtain ⟨p,q,s⟩ := double (l:=t x) (by have := h.arity x hx; omega)
  let u := graft t y p q
  have nx (i) (hi : i ∈ l.erase x) : i ≠ x := fun e => h.nd.not_mem_erase (e ▸ hi)
  have ar : deg b y + (t y).length = 2 := by
    have := h.arity y hy
    have := z.next
    omega
  have leg : LegalArm g (.fork p q) := by
    have c := vertex_paint h hx
    rw [one,s] at c
    have v : bag [p,q] = (Limb.fork p q).marks := by funext i; simp [bag,Limb.marks]
    rw [v] at c
    exact .fork (h.tip x hx _ (by simp [s])) (h.tip x hx _ (by simp [s])) c
  refine ⟨u,h.nd.erase x,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    have v := h.ep e (z.mem he)
    have n := absent z.lost he
    exact ⟨(List.mem_erase_of_ne (Ne.symm n.1)).mpr v.1,
      (List.mem_erase_of_ne (Ne.symm n.2)).mpr v.2⟩
  · have len := (List.perm_cons_erase hx).length_eq
    rw [List.length_cons] at len
    have := z.shorter
    have := h.balance
    omega
  · have bound := h.price
    rw [sum_perm (List.perm_cons_erase hx),sum_cons] at bound
    apply Nat.le_trans _ (show sum (l.erase x) (fee a t) ≤ credit by omega)
    apply sum_le
    intro i hi
    by_cases e : i = y
    · subst i
      by_cases zero : deg b y = 0
      · have le := enough (t y)
        have big : 4 ≤ leaves (u y) := by
          have := positive p
          have := positive q
          simp only [u,graft,ite_true,leaves,sum_cons,Limb.size] at le ⊢
          omega
        unfold fee Bound.Check.cost
        (repeat' split) <;> omega
      simp [fee,zero]
    simp [fee,u,graft,e,z.unchanged i (nx i hi) e]
  · intro i hi
    by_cases e : i = y
    · subst i
      left
      simp [u,graft]
      omega
    simpa [u,graft,e,z.unchanged i (nx i hi) e] using h.arity i (List.erase_subset hi)
  · intro i hi r hr
    by_cases e : i = y
    · subst i
      simp [u,graft] at hr
      exact hr.elim (fun k => k.symm ▸ leg) (h.tip _ hy _)
    exact h.tip i (List.erase_subset hi) _ (by simpa [u,graft,e] using hr)
  · intro j
    unfold u
    rw [mark_merge h hx z s,show echo x y (fun _ => true) = (fun _ => true) by funext i; simp [echo]]
    exact h.full j
  intro f
  have lift := h.lift (echo x y f)
  rw [z.invariant _ (by simp [echo,Ne.symm z.diff])] at lift
  have eq := (agree (g:=b) (f:=echo x y f) (t:=f) (by
    intro i hi
    have n : i ≠ x := by intro e; subst i; rw [z.lost] at hi; omega
    simp [echo,n])).1
  rw [eq,← mark_merge h hx z s] at lift
  exact lift

theorem terminal {a l t} (h : Pool goal credit g a l t) :
    ∃ b m u, Pool goal credit g b m u ∧ ∀ i ∈ m, deg b i ≠ 1 := by
  by_cases yes : ∃ i ∈ l, deg a i = 1
  · obtain ⟨i,hi,n⟩ := yes
    obtain ⟨r,j,z⟩ := strip n
    obtain ⟨u,h'⟩ := peel h hi n z
    have dec : r.length < a.length := by have := z.shorter; omega
    exact terminal h'
  exact ⟨a,l,t,h,fun i hi q => yes ⟨i,hi,q⟩⟩
termination_by a.length

end Phase2M.Coverage
