import Proof.GolayTensorSurgery

/-! EXP-082. Minimality is over stabilizer diagrams, with no circuit timing.
Only this relaxed minimum is asserted to have a simple 3-edge-connected core. -/
namespace Golay.Tensor
open Cut Cut.Site TerminalCore

def order {B : Nat} (U : Fin B → Bool) := ((List.finRange B).filter U).length
def proper {B : Nat} (U : Fin B → Bool) :=
  (∃ u, U u = true) ∧ (∃ v, U v = false)
def Three {B : Nat} (C : TerminalCore B) :=
  ∀ U, proper U → 3 ≤ C.boundaryCap U
def Simple {B : Nat} (C : TerminalCore B) :=
  (∀ x, C.oppV x ≠ vOf x) ∧
  ∀ x y, vOf x = vOf y → C.oppV x = C.oppV y → x = y

theorem small_set {B : Nat} (S : List (Fin B))
    (nz : 0 < S.length) (lt : S.length < B) : proper (LabeledCore.memBool S) := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp nz
  refine ⟨⟨x,decide_eq_true hx⟩,?_⟩
  apply Classical.byContradiction
  intro h
  have sub (v : Fin B) (_ : v ∈ List.finRange B) : v ∈ S := by
    by_cases hv : v ∈ S
    · exact hv
    exact False.elim (h ⟨v,by simp [LabeledCore.memBool,hv]⟩)
  have := nodup_subset_len_le (List.nodup_finRange B) sub
  rw [List.length_finRange] at this
  omega

theorem simple_of_three {B : Nat} (C : TerminalCore B) (hB : 3 ≤ B) (h : Three C) :
    Simple C := by
  have edges (S : List (Fin B)) (nd : S.Nodup) (P : List (Fin (3*B))) (np : P.Nodup)
      (inside : ∀ x ∈ P, vOf x ∈ S ∧ C.oppV x ∈ S)
      (nz : 0 < S.length) (lt : S.length < B) : P.length + 3 ≤ 3 * S.length := by
    let U := LabeledCore.memBool S
    have conn := h U (small_set S nz lt)
    have size := C.three_sz_eq_internal_plus_boundary U
    have len : ((List.finRange B).filter U).length = S.length := LabeledCore.filter_memBool_len nd
    have le : P.length ≤ C.twiceInternalEdges U := by
      apply nodup_subset_len_le np
      intro x hx
      exact List.mem_filter.mpr ⟨List.mem_finRange _,by
        simp [isInternalHalf,U,LabeledCore.memBool,(inside _ hx).1,(inside _ hx).2]⟩
    omega
  have no (x) : C.oppV x ≠ vOf x := by
    intro e
    have k := edges [vOf x] (by simp) [x,C.mate x] (by simp [Ne.symm (C.mate_ne _)])
      (by simp [oppV,C.mate_inv,show vOf (C.mate x) = vOf x from e]) (by simp) (by simp; omega)
    simp at k
  refine ⟨no,?_⟩
  intro x y xy ends
  apply Classical.byContradiction
  intro ne
  have mx : vOf (C.mate x) = C.oppV x := rfl
  have my : vOf (C.mate y) = C.oppV x := ends.symm
  have diff (a b : Fin (3*B)) (ha : vOf a = vOf x) (hb : vOf b = C.oppV x) : a ≠ b :=
    fun e => no x (hb.symm.trans ((congrArg vOf e.symm).trans ha))
  have n : C.mate x ≠ C.mate y := by
    intro e
    have := congrArg C.mate e
    rw [C.mate_inv,C.mate_inv] at this
    exact ne this
  have np : [x,y,C.mate x,C.mate y].Nodup := by
    simp [ne,n,diff x _ rfl mx,diff x _ rfl my,diff y _ xy.symm mx,diff y _ xy.symm my]
  have k := edges [vOf x,C.oppV x] (by simp [Ne.symm (no x)]) _ np
    (by simp [oppV,C.mate_inv,show vOf (C.mate y) = vOf (C.mate x) from my,← xy])
    (by simp) (by simp; omega)
  simp at k

theorem pairs_even {B : Nat} (C : TerminalCore B) (l : List (Fin (3*B))) (nd : l.Nodup)
    (closed : ∀ x ∈ l, C.mate x ∈ l) : l.length % 2 = 0 := by
  match l with
  | [] => rfl
  | x::xs =>
    obtain ⟨nx,nt⟩ := List.nodup_cons.mp nd
    have hm := (List.mem_cons.mp (closed x List.mem_cons_self)).resolve_left (C.mate_ne x)
    have rec_lt : (xs.erase (C.mate x)).length < (x::xs).length := by
      rw [List.length_erase_of_mem hm,List.length_cons]; omega
    have keep (y) (hy : y ∈ xs.erase (C.mate x)) : C.mate y ∈ xs.erase (C.mate x) := by
      have hh := List.mem_of_mem_erase hy
      have ne : C.mate y ≠ C.mate x := by
        intro h
        have e := congrArg C.mate h
        rw [C.mate_inv,C.mate_inv] at e
        exact nx (e ▸ hh)
      rw [List.mem_erase_of_ne ne]
      apply (List.mem_cons.mp (closed y (List.mem_cons_of_mem _ hh))).resolve_left
      intro e
      have eq := congrArg C.mate e
      rw [C.mate_inv] at eq
      exact not_mem_erase_self_of_nodup nt (eq ▸ hy)
    have h := pairs_even C _ (nt.erase _) keep
    rw [List.length_erase_of_mem hm] at h
    have := List.length_pos_of_mem hm
    rw [List.length_cons]
    omega
termination_by l.length

theorem even_cut {B : Nat} (C : TerminalCore B) (U : Fin B → Bool) :
    C.boundaryCap U % 2 = order U % 2 := by
  have h : C.twiceInternalEdges U % 2 = 0 := by
    apply pairs_even C _ (List.filter_sublist.nodup (List.nodup_finRange _))
    intro x hx
    have p := (List.mem_filter.mp hx).2
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by
      simpa [isInternalHalf,oppV,C.mate_inv,and_comm] using p⟩
  have := C.three_sz_eq_internal_plus_boundary U
  unfold order
  omega

/-- An internal output is a mark selected with zero prefix on every crossing edge. -/
def internal {B} (H : LabeledCore B) (U : Fin B → Bool) :=
  subsetCard (H.cutTerminals U (fun _ => 0))

structure Reduced {B : Nat} (H : LabeledCore B) : Prop where
  three : Three H.core
  simple : Simple H.core
  even_side : ∀ U, proper U → order U % 2 = 0 → 4 ≤ H.core.boundaryCap U
  short_region : ∀ U, H.core.boundaryCap U + internal H U ≤ 4 →
    order U + internal H U ≤ H.core.boundaryCap U + internal H U - 2

theorem cap_flip (E : Net) (f : Paint) : cap E (fun x => !f x) = cap E f := by
  have per (a b : Site) (s : List Wire) : trail (fun x => !f x) a s b = trail f a s b := by
    have flip (x y : Bool) : delta (!x) (!y) = delta x y := by cases x <;> cases y <;> rfl
    induction s generalizing a with
    | nil => exact flip _ _
    | cons i l ih => rw [trail,trail,ih]; exact congrArg (· + _) (flip _ _)
  unfold cap
  rw [List.map_congr_left (fun e _ => per e.a e.b e.m)]

theorem volume_eq {n W E} (h : Live n W E) (done : ∀ i, deg E (leaf i) = 0)
    (U : Fin W.length → Bool) (f : Paint) (eq : ∀ i, f (node (W.get i)) = U i) :
    volume W E f = order U + subsetCard (out f) := by
  have perm : (labels E).Perm wires := by
    apply List.perm_iff_count.mpr
    intro i
    have := h.once i
    rw [occ,done,Nat.zero_add] at this
    rw [this,wires,count_one (List.nodup_finRange 23) (List.mem_finRange i)]
  unfold volume order subsetCard
  rw [(perm.filter _).length_eq]
  have hh (l : List Nat) (k : Fin l.length → Bool) (e : ∀ i, f (node (l.get i)) = k i) :
      (l.filter fun v => f (node v)).length = ((List.finRange l.length).filter k).length := by
    have h1 := congrArg (fun t => (t.filter (fun v => f (node v))).length) (enumerate l)
    rw [List.filter_map,List.length_map] at h1
    rw [← h1,show ((fun v => f (node v)) ∘ l.get) = k from funext e]
  rw [hh W U eq]

theorem Minimum.reduced {r V D n W E} (H : Minimum r V D)
    (h : Live n W E) (done : ∀ i, deg E (leaf i) = 0)
    (proj : Projects V (bare D) W E) (I : Indexing W E) : Reduced (I.labeled h done) := by
  let L := I.labeled h done
  have side (U : Fin W.length → Bool) (f : Paint)
      (eq : ∀ i, f (node (W.get i)) = U i) (hc : cap E f + subsetCard (out f) ≤ 4) :
      order U + subsetCard (out f) ≤ cap E f + subsetCard (out f) - 2 := by
    rw [← volume_eq h done U f eq]
    exact H.region proj f hc
  have three : Three L.core := by
    intro U properU
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := properU
    let A := I.terminal U (fun _ => 0)
    let f := colors W U A
    have eq (i) : f (node (W.get i)) = U i := painted h.nd U A i
    have he : cap E f = L.core.boundaryCap U := I.capacity h done U _
    have floor := (h.demand f).1
    have := entropyFloor_le_exactSizeFloor (subsetCard (out f))
    unfold entropyFloor at this
    apply Nat.le_of_not_gt
    intro small
    by_cases hs : subsetCard (out f) ≤ 2
    · have nz : 0 < order U := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange u,hu⟩)
      have := side U f eq (by omega)
      omega
    let g := fun x => !f x
    let T := fun i => !U i
    have cost : cap E g = cap E f := cap_flip E f
    have card : subsetCard (out g) + subsetCard (out f) = 23 := card_compl _
    have nz : 0 < order T := List.length_pos_of_mem (List.mem_filter.mpr
      ⟨List.mem_finRange v,by simp [T,hv]⟩)
    have := side T g (fun i => congrArg Bool.not (eq i)) (by omega)
    omega
  refine ⟨three,simple_of_three _ (Nat.le_trans (by decide : 3 ≤ 23) L.core_ge_23) three,?_,?_⟩
  · intro U hu even
    have := three U hu
    have e := even_cut L.core U
    change 4 ≤ L.core.boundaryCap U
    omega
  intro U hk
  let A := I.terminal U (fun _ => 0)
  let f := colors W U A
  have he : cap E f = L.core.boundaryCap U := I.capacity h done U _
  change L.core.boundaryCap U + subsetCard (out f) ≤ 4 at hk
  have z := side U f (painted h.nd U A) (by omega)
  rw [he] at z
  exact z

/-- Bind the reduced object to its actual minimum and to all its lifted cuts.
The order parameter n in Live is accounting only, not a circuit synthesis. -/
def Obtained {B : Nat} (r : Readout) (L : LabeledCore B) : Prop :=
  ∃ V D, Minimum r V D ∧ V.length = B + 23 ∧
    ∃ (n : Nat) (W : List Nat) (E : Net) (h : Live n W E)
      (done : ∀ i, deg E (leaf i) = 0) (I : Indexing W E),
      Projects V (bare D) W E ∧ W.length = B ∧ HEq (I.labeled h done) L

theorem minimum_core {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {V D} (H : Minimum (finalRows c) V D) :
    ∃ B, ∃ L : LabeledCore B, Reduced L ∧ Obtained (finalRows c) L ∧
      V.length = B + 23 ∧ B % 2 = 0 ∧ 26 ≤ B := by
  obtain ⟨n,start⟩ := H.live hc v
  obtain ⟨W,E,h,done,sz,proj⟩ := compress_project start
  obtain ⟨I⟩ := indexing h done
  have len := start.size
  rw [bare_labels,List.length_nil] at len
  refine ⟨_, I.labeled h done, H.reduced h done proj I,
    ⟨V,D,H,by omega,n,W,E,h,done,I,proj,rfl,HEq.rfl⟩,by omega,by omega,?_⟩
  exact (LabeledCore.heptad_terminal_core_cnot_ge_36 sz (I.labeled h done)).1

end Golay.Tensor
namespace Golay
open Tensor

/-- Minimum stabilizer tensor relaxation. Starting from the original
circuit, both the minimum network and its reduced core are constructed.
No simplicity or time order is assumed for the physical preparation. -/
theorem circuit_to_minimum_core (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) :
    ∃ B, ∃ L : LabeledCore B, Reduced L ∧ Obtained (finalRows c) L ∧
      26 ≤ B ∧ B % 2 = 0 ∧ B + 46 ≤ 2 * totalCNOTs c := by
  obtain ⟨V,D,h,hs⟩ := circuit_network c hc v
  obtain ⟨W,E,m⟩ := minimize h
  obtain ⟨B,L,red,proj,len,even,lower⟩ := minimum_core hc v m
  have := m.least _ _ h
  exact ⟨B,L,red,proj,lower,even,by omega⟩

theorem reduced_orders_42 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) (hg : totalCNOTs c ≤ 42) :
    ∃ B, ∃ L : LabeledCore B, Reduced L ∧ Obtained (finalRows c) L ∧
      B ∈ [26,28,30,32,34,36,38] := by
  obtain ⟨B,L,h,p,l,e,k⟩ := circuit_to_minimum_core c hc v
  exact ⟨B,L,h,p,by simp; omega⟩

end Golay
