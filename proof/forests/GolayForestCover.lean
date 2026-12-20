import Proof.GolayTreeCollapse

/-! EXP-088. Actual centroid trees plus one unrestricted remainder.
Every occurrence of every unit end is accounted for. -/
namespace Phase2M.Coverage
variable {goal credit : Nat}
open Golay Bound Bound.Short
variable {g a : Net} {l : Block} {t : Slots}

def costOf (r : List Limb) := Bound.Check.cost (leaves r)
def combined (rs : List (List Limb)) (i : V) := sum rs fun r => bag r i

structure Forest (goal credit : Nat) (g : Net) (rs : List (List Limb)) (rest : V → Nat) : Prop where
  count : rs.length = goal
  rooted : ∀ r ∈ rs, Root g r ∧ Centered r
  charge : sum rs costOf ≤ credit
  remaining : Shown g 0 rest
  cover : ∀ j, combined rs j + rest j = deg (ones g) j

theorem choose_trees (h : Pool goal credit g a l t) (stop : ∀ i ∈ l, deg a i ≠ 1) :
    ∃ u v : Block, (u++v).Perm l ∧ u.length = goal ∧ ∀ x ∈ u, deg a x = 0 := by
  let f (x : V) := decide (deg a x = 0)
  let w := l.filter f
  let b := l.filter (fun i => !f i)
  have perm : (w++b).Perm l := List.filter_append_perm f l
  have count : sum l (deg a) = 2*a.length := by
    have e := exchange l a (fun _ _ => 1) h.nd h.ep
    simp only [constant_sum,port_deg,Nat.one_mul] at e
    exact e
  have ge : 2*b.length ≤ sum b (deg a) := by
    rw [← constant_sum]
    apply sum_le
    intro i hi
    obtain ⟨m,e⟩ := List.mem_filter.mp hi
    have := stop i m
    simp [f] at e
    omega
  have len := perm.length_eq
  rw [List.length_append] at len
  rw [← sum_perm perm,app] at count
  have := h.balance
  have large : goal ≤ w.length := by omega
  refine ⟨w.take goal,w.drop goal ++ b,?_,by rw [List.length_take,Nat.min_eq_left large],?_⟩
  · rw [← List.append_assoc,List.take_append_drop]; exact perm
  intro i hi
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hi : i ∈ w)).2

theorem root_list (h : Pool goal credit g a l t) (u : Block) (sub : u ⊆ l)
    (iso : ∀ i ∈ u, deg a i = 0) :
    ∃ rs, rs.length = u.length ∧ (∀ r ∈ rs, Root g r ∧ Centered r) ∧
      sum rs costOf = sum u (fee a t) ∧
      ∀ j, combined rs j = sum u (fun i => bag (t i) j) := by
  induction u with
  | nil => exact ⟨[],rfl,by simp,rfl,fun _ => rfl⟩
  | cons i u ih =>
    have m := sub List.mem_cons_self
    have z := iso i List.mem_cons_self
    have root : Root g (t i) := by
      have e := vertex_paint h m
      rw [z] at e
      refine ⟨h.tip i m,e,?_⟩
      have := h.arity i m
      omega
    obtain ⟨d,q,c,p,w⟩ := center root
    obtain ⟨rs,sz,ok,cost,b⟩ := ih (fun _ hi => sub (List.mem_cons_of_mem _ hi))
      (fun j hj => iso _ (List.mem_cons_of_mem _ hj))
    refine ⟨d::rs,by simp [sz],?_,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|e
      · exact ⟨q,c⟩
      exact ok x e
    · rw [sum_cons,sum_cons,cost,costOf,w,fee,ite_eq_left z]
    intro j
    have u := b j
    unfold combined at *
    rw [sum_cons,sum_cons,u,p]

theorem extract (G : Board goal credit g l) : ∃ rs rest, Forest goal credit g rs rest := by
  obtain ⟨a,m,u,h,stop⟩ := terminal (initial_pool G)
  obtain ⟨v,w,p,n,iso⟩ := choose_trees h stop
  have sub : v ⊆ m := fun _ hi => p.subset (List.mem_append_left _ hi)
  obtain ⟨rs,eq,r,b,e⟩ := root_list h v sub iso
  let rest (j) := sum w (fun i => bag (u i) j)
  refine ⟨rs,rest,eq.trans n,r,?_,?_,?_⟩
  · have k := h.price
    rw [← sum_perm p,app] at k
    omega
  · let f : Paint := fun i => !sel v i
    have outside (x) (hx : x ∈ w) : x ∉ v := by
      intro hh
      exact (List.nodup_append.mp (p.nodup_iff.mpr h.nd)).2.2 x hh x hx rfl
    have non (x) (hx : 0 < deg a x) : f x = true := by
      have ne : x ∉ v := by intro m; rw [iso _ m] at hx; omega
      simp [f,sel,ne]
    have zero : cut a f = 0 := by
      rw [← sum0 a]
      apply sum_eq
      intro z hz
      rw [non _ (ends_pos hz).1,non _ (ends_pos hz).2]
      rfl
    have same : marked m u f = rest := by
      funext j
      unfold marked
      rw [← sum_perm p,app]
      have a0 : sum v (fun i => if f i then bag (u i) j else 0) = 0 := by
        refine Eq.trans ?_ (sum0 v)
        apply sum_eq
        intro i hi
        simp [f,sel,hi]
      rw [a0,Nat.zero_add]
      apply sum_eq
      intro i hi
      simp [f,sel,outside _ hi]
    have k := h.lift f
    rw [zero,same] at k
    exact k
  intro j
  have k := h.full j
  unfold marked at k
  rw [← sum_perm p,app] at k
  rw [e j]
  exact k

theorem circuit_forest (c : Circuit) (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) (b : totalCNOTs c ≤ 37) :
    ∃ g l rs rest, Diagram g l ∧ Forest 9 17 g rs rest := by
  obtain ⟨g,l,h⟩ := of_circuit c hc v b
  obtain ⟨rs,r,k⟩ := extract h
  exact ⟨g,l,rs,r,h,k⟩

end Phase2M.Coverage
