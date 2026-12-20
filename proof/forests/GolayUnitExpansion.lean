import Proof.GolayFiniteDecision

/-! EXP-083. Simultaneous routed cuts on a unit expansion. We keep
Kuprel's definitions of routes and prices but allow any network order.
A subdivision adds a degree-two vertex with no unmarked edges. -/

namespace Phase2M.Components
open Golay Bound Bound.Short
variable {g : Net} {l : List V} {F : Family}

structure Routed (F : Family) (g : Net) (l : List V) : Prop where
  distinct : l.Nodup
  endpoints : ∀ e ∈ g, e.u ∈ l ∧ e.v ∈ l
  allCuts : Routes F g []
  weights : ∀ e ∈ g, e.w ≤ 2
  marks : Bound.mass g = 23
  arity : ∀ x ∈ l, deg g x = 3 ∨ (deg g x = 2 ∧ plainEnds g x = 0)

theorem Routed.permute (H : Routed F g l) {t : Net} (p : g.Perm t) : Routed F t l := by
  have s := samePerm p
  refine ⟨H.distinct,fun e he => H.endpoints e (p.mem_iff.mpr he),
    fun f b a => H.allCuts f b (a.perm p),s.maxW.mp H.weights,s.wt.symm.trans H.marks,?_⟩
  intro x hx
  have hz : plainEnds g x = plainEnds t x := sum_perm p _
  rw [← s.d, ← hz]
  exact H.arity _ hx

theorem Routed.subdivision {x y z : V} (h : Routed F (⟨x,y,2⟩::g) l) (fresh : z ∉ l) :
    Routed F (⟨x,z,1⟩::⟨z,y,1⟩::g) (z::l) := by
  have ep := h.endpoints _ List.mem_cons_self
  have xz : z ≠ x := fun a => fresh (a.symm ▸ ep.1)
  have yz : z ≠ y := fun a => fresh (a.symm ▸ ep.2)
  have ep' (e) (he : e ∈ g) := h.endpoints e (List.mem_cons_of_mem _ he)
  refine ⟨List.nodup_cons.mpr ⟨fresh,h.distinct⟩,?_,split_routes h.allCuts z,?_,?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨List.mem_cons_of_mem _ ep.1,List.mem_cons_self⟩
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ ep.2⟩
    exact ⟨List.mem_cons_of_mem _ (ep' e he).1,List.mem_cons_of_mem _ (ep' e he).2⟩
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|he
    · exact (by decide : 1 ≤ 2)
    · exact (by decide : 1 ≤ 2)
    exact h.weights e (List.mem_cons_of_mem _ he)
  · have := h.marks
    simp only [mass_cons] at this ⊢
    omega
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · have absent (e) (he : e ∈ g) : hit i e.u = 0 ∧ hit i e.v = 0 :=
        ⟨hit_ne (fun a => fresh (a.symm ▸ (ep' e he).1)),
         hit_ne (fun a => fresh (a.symm ▸ (ep' e he).2))⟩
      have dz : deg g i = 0 := by
        rw [← sum0 g]; apply sum_eq; intro e he; rw [(absent e he).1,(absent e he).2]
      have pz : plainEnds g i = 0 := by
        rw [← sum0 g]; apply sum_eq; intro e he; simp [(absent e he).1,(absent e he).2]
      right
      simp [plainEnds,hit_ne xz,hit_ne yz,dz] at pz ⊢
      exact pz
    have iz : i ≠ z := fun a => fresh (a ▸ hi)
    have a := h.arity i hi
    simp [hit_ne iz,plainEnds] at a ⊢
    omega

theorem subdivision_price {x y z : V} (h : Routed F (⟨x,y,2⟩::g) l) (fresh : z ∉ l) :
    sum (z::l) (smallWeight (⟨x,z,1⟩::⟨z,y,1⟩::g)) =
      sum l (smallWeight (⟨x,y,2⟩::g)) + 3 := by
  have ep := h.endpoints _ List.mem_cons_self
  have xz : z ≠ x := fun a => fresh (a.symm ▸ ep.1)
  have yz : z ≠ y := fun a => fresh (a.symm ▸ ep.2)
  have agree : sum l (smallWeight (⟨x,z,1⟩::⟨z,y,1⟩::g)) =
      sum l (smallWeight (⟨x,y,2⟩::g)) := by
    apply sum_eq
    intro i hi
    have iz : i ≠ z := fun a => fresh (a ▸ hi)
    simp [smallWeight,plainEnds,hit_ne iz,Nat.add_assoc]
  have dz : deg g z = 0 := by
    rw [← sum0 g]
    apply sum_eq
    intro e he
    have v := h.endpoints _ (List.mem_cons_of_mem _ he)
    rw [hit_ne (show z ≠ e.u from fun a => fresh (a.symm ▸ v.1)),
        hit_ne (show z ≠ e.v from fun a => fresh (a.symm ▸ v.2))]
  have pz : plainEnds g z = 0 := by
    have a := deg_both g z
    rw [zero_deg] at a
    omega
  rw [sum_cons,agree,Nat.add_comm]
  simp [smallWeight,plainEnds,hit_ne xz,hit_ne yz,dz] at pz ⊢
  exact pz

theorem Routed.expand_all {g : Net} {l : List V} (h : Routed F g l) :
    ∃ t v, Routed F t v ∧ (∀ e ∈ t, e.w ≤ 1) ∧
      v.length = l.length + doubles g ∧ t.length = g.length + doubles g ∧
      sum v (smallWeight t) = sum l (smallWeight g) + 3*doubles g := by
  by_cases any : ∃ e ∈ g, e.w = 2
  · obtain ⟨⟨x,y,w⟩,mem,eq⟩ := any
    change w = 2 at eq
    subst w
    have p := List.perm_cons_erase mem
    obtain ⟨z,fresh⟩ := newVertex l
    have next := (h.permute p).subdivision fresh
    have drop : doubles (⟨x,z,1⟩::⟨z,y,1⟩::g.erase ⟨x,y,2⟩) + 1 = doubles g := by
      conv => rhs; unfold doubles; rw [sum_perm p]
      simp [doubles,twiceW,Nat.add_comm]
    have smaller : doubles (⟨x,z,1⟩::⟨z,y,1⟩::g.erase ⟨x,y,2⟩) < doubles g := by omega
    obtain ⟨t,v,r,u,a,b,d⟩ := next.expand_all
    rw [subdivision_price (h.permute p) fresh] at d
    have eq : smallWeight (⟨x,y,2⟩::g.erase ⟨x,y,2⟩) = smallWeight g := by
      funext i
      have z : plainEnds g i = plainEnds (⟨x,y,2⟩::g.erase ⟨x,y,2⟩) i := sum_perm p _
      simp only [smallWeight,z,(samePerm p).d]
    rw [eq] at d
    have len := p.length_eq
    simp only [List.length_cons] at a b len
    exact ⟨t,v,r,u,by omega,by omega,by omega⟩
  have zero : doubles g = 0 := by
    rw [← sum0 g]; apply sum_eq; intro e he
    simp [twiceW, show e.w ≠ 2 from fun hw => any ⟨e,he,hw⟩]
  refine ⟨g,l,h,?_,by omega,by omega,by omega⟩
  intro e he
  have := h.weights e he
  have ne : e.w ≠ 2 := fun hw => any ⟨e,he,hw⟩
  omega
termination_by doubles g

theorem partition_size (unit : ∀ e ∈ g, e.w ≤ 1) :
    (ones g).length = Bound.mass g ∧ (zeros g).length + (ones g).length = g.length := by
  have s := (zero_perm g).length_eq
  rw [List.length_append] at s
  refine ⟨?_,s⟩
  clear s
  induction g with
  | nil => rfl
  | cons e t ih =>
    have y := ih (fun a ha => unit a (List.mem_cons_of_mem _ ha))
    have k := unit e List.mem_cons_self
    have : e.w = 0 ∨ e.w = 1 := by omega
    rcases this with a|a <;> simp [ones,a,Nat.add_comm] at y ⊢ <;> omega

theorem general_price (G : Graph g l) (wt : Bound.mass g = 23) :
    736 + 6 * (3 * doubles g + sum l (smallWeight g)) ≤ 30 * l.length := by
  have combined := sum_le (l:=l) (fun x hx => vertex G x hx)
  simp only [linear,factor,constant_sum] at combined
  have flow : sum l (fun x => sum (ports g x) (incomingPrice G x)) =
      sum l (fun x => sum (ports g x) (outgoingPrice G x)) := by
    rw [exchange _ _ _ G.nd G.ends,exchange _ _ _ G.nd G.ends]
    exact sum_eq fun _ _ => Nat.add_comm _ _
  have marked : sum l (Bound.load g) = 46 := by
    have a := exchange l g (fun _ p => p.2) G.nd G.ends
    simp only [port_load,linear] at a
    rw [a]
    change Bound.mass g + Bound.mass g = 46
    omega
  rw [marked, flow, exchange _ _ (fun _ p => twiceW p.2) G.nd G.ends,linear] at combined
  simp only at combined
  unfold doubles
  omega

def At28 (F : Family) : Prop :=
  ∃ g l t, Routed F g l ∧ (∀ e ∈ g, e.w ≤ 1) ∧ l.length = 28 + t ∧
    (zeros g).length = 19 + t ∧ (ones g).length = 23 ∧ t ≤ 5 ∧
    sum l (smallWeight g) ≤ 17

theorem budget37_routed {ψ : Wave} (s : Strong ψ F) (e : exactRay ψ)
    (v : Realized F 37) : At28 F := by
  obtain ⟨a,q,w,frame,rigid,len⟩ := prepare_frame v s e
  obtain ⟨c,h,r,t,m,edges⟩ := Bound.Short.reduce frame rigid (Bound.Short.start q w.plain w.cutBound)
  obtain ⟨b,G⟩ := graph h r s e t
  have nq : (wires.map q).length = 23 := by simp [wires]
  have mass23 : Bound.mass c = 23 := by rw [m,(no_marks w.plain (fun _ => false) 0).2.2.2,nq]
  have ns := sizes G
  have price := general_price G mass23
  have H : Routed F c b :=
    ⟨G.nd,G.ends,t,h.maxW,mass23,fun x hx => .inl (G.deg3 x hx)⟩
  obtain ⟨u,l,z,o,n,wlen,charges⟩ := H.expand_all
  obtain ⟨marks,count⟩ := partition_size o
  rw [z.marks] at marks
  exact ⟨u,l,doubles c,z,o,by omega,by omega,marks,by omega,by omega⟩

theorem physical37 {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (hg : totalCNOTs c ≤ 37) : ∃ F, Strong (output c) F ∧ At28 F := by
  have eq := Nat.le_antisymm hg (A50.count_lower c hc v)
  obtain ⟨K,s,r⟩ := represent c.before c.layers hc
  change Realized K (totalCNOTs c) at r
  rw [eq] at r
  exact ⟨K,s,budget37_routed s v r⟩

theorem minimum28 {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) {L : LabeledCore 28}
    (o : Tensor.Obtained (Tensor.finalRows c) L) : At28 (NetworkCapacity.rows c) := by
  obtain ⟨_,_,m,len,_⟩ := o
  exact budget37_routed (NetworkCapacity.strong c hc) v
    (NetworkCapacity.realized hc v m (by omega))

end Phase2M.Components
