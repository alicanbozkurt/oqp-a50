import Proof.GolayForestEnumeration
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! Matching implications for physical circuits and minimum diagrams.
'possible n' asks for an accepted forest. It is only a necessary test. -/
def possible (n : Nat) : Bool := searchAt (46-n) (10*n-353)

theorem general_board {n : Nat} (u : n ≤ 46) {ψ : Wave} {F : Family}
    (s : Strong ψ F) (e : exactRay ψ) (v : Realized F n) :
    ∃ g l, Board (46-n) (10*n-353) g l := by
  obtain ⟨a,q,w,frame,rigid,len⟩ := prepare_frame v s e
  obtain ⟨c,h,r,t,m,edges⟩ := Bound.Short.reduce frame rigid (Bound.Short.start q w.plain w.cutBound)
  obtain ⟨b,G⟩ := graph h r s e t
  have nq : (wires.map q).length = 23 := by simp [wires]
  have mass23 : Bound.mass c = 23 := by rw [m,(no_marks w.plain (fun _ => false) 0).2.2.2,nq]
  have ns := sizes G
  have price := general_price G mass23
  have H : Routed F c b :=
    ⟨G.nd,G.ends,t,h.maxW,mass23,fun x hx => .inl (G.deg3 x hx)⟩
  obtain ⟨p,l,z,o,k,wlen,charges⟩ := H.expand_all
  obtain ⟨marks,count⟩ := partition_size o
  rw [z.marks] at marks
  exact ⟨p,l,z.distinct,z.endpoints,z.arity,o,marks,by omega,by omega,
    route_to_rank s e z.allCuts o⟩

theorem general_branch {n : Nat} (u : n ≤ 46) {ψ : Wave} {F : Family}
    (s : Strong ψ F) (e : exactRay ψ) (v : Realized F n) : possible n = true := by
  obtain ⟨_,_,h⟩ := general_board u s e v
  exact search_iff.mpr (diagram_model h)

theorem circuit_branch {c : Circuit} (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) (b : totalCNOTs c ≤ 46) : possible (totalCNOTs c) = true := by
  obtain ⟨_,s,r⟩ := represent c.before c.layers hc
  exact general_branch b s v r

theorem minimum_branch {c : Circuit} (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) {B n : Nat} {L : LabeledCore B}
    (o : Tensor.Obtained (Tensor.finalRows c) L) (k : B+46 = 2*n) (b : n ≤ 46) :
    possible n = true := by
  obtain ⟨_,_,m,len,_⟩ := o
  exact general_branch b (NetworkCapacity.strong c hc) v
    (NetworkCapacity.realized hc v m (by omega))

theorem direct_case37 (c : Circuit) (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) (b : totalCNOTs c ≤ 37) : search = true :=
  search_iff.mpr (physical_model c hc v b)

theorem order28_case {c : Circuit} (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) {L : LabeledCore 28} (o : Tensor.Obtained (Tensor.finalRows c) L) :
    search = true := search_iff.mpr (minimum_model hc v o)

theorem signed_case {V D} (a : Tensor.SignedMinimum V D) (k : V.length = 51) :
    search = true := search_iff.mpr (signed_model a k)

theorem direct_case38 {c : Circuit} (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) (b : totalCNOTs c = 38) : searchAt 8 27 = true := by
  have w := circuit_branch hc v (by omega)
  rw [b] at w
  exact w

theorem order30_case {c : Circuit} (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) {L : LabeledCore 30} (o : Tensor.Obtained (Tensor.finalRows c) L) :
    searchAt 8 27 = true := minimum_branch (n:=38) hc v o rfl (by decide)

theorem order28_of_check (cert : search = false) {c : Circuit} (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) {L : LabeledCore 28} : ¬ Tensor.Obtained (Tensor.finalRows c) L :=
  fun o => Bool.noConfusion (cert.symm.trans (order28_case hc v o))

theorem ge38_of_check (cert : search = false) (c : Circuit) (hc : ∀ u ∈ c.layers, u.valid)
    (v : exactRay (output c)) : 38 ≤ totalCNOTs c := by
  apply Nat.le_of_not_gt
  intro h
  exact Bool.noConfusion (cert.symm.trans (direct_case37 c hc v (by omega)))

theorem ge39_direct (h : search = false) (k : searchAt 8 27 = false)
    (c : Circuit) (hc : ∀ u ∈ c.layers, u.valid) (v : exactRay (output c)) : 39 ≤ totalCNOTs c := by
  have := ge38_of_check h c hc v
  apply Nat.le_of_not_gt
  intro u
  exact Bool.noConfusion (k.symm.trans (direct_case38 hc v (by omega)))

theorem ge39_minimum (h : search = false) (k : searchAt 8 27 = false)
    (c : Circuit) (hc : ∀ u ∈ c.layers, u.valid) (v : exactRay (output c)) : 39 ≤ totalCNOTs c := by
  obtain ⟨B,L,_,o,ev,lo,hi⟩ := circuit_to_minimum_core c hc v
  have := Tensor.obtained_ge28 hc v o
  by_cases z : B = 28
  · subst B
    exact False.elim (order28_of_check h hc v o)
  by_cases e : B = 30
  · subst B
    exact Bool.noConfusion (k.symm.trans (order30_case hc v o))
  omega

theorem record_necessary {d b} (up : b ≤ 46) (h : A50.Search d b) :
    ∃ n, 37 ≤ n ∧ n ≤ b ∧ possible n = true := by
  obtain ⟨c,_,cost,hc,v⟩ := (A50.finite_search d b).mpr h
  exact ⟨_,circuit_minimum_ge37 c hc v,cost,circuit_branch hc v (Nat.le_trans cost up)⟩

end Phase2M.Coverage
