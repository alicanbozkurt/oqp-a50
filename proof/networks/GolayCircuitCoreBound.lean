import Proof.GolayCorePorts

/-! EXP-082. Lift every ordered boundary prefix to a spacetime cut.
The public theorems quantify over Ye's original Circuit and output semantics
(Anson Ye, CC BY 4.0). Neither a topology nor an entropy oracle is an input. -/
namespace Golay.Cut
open Site TerminalCore

theorem interval (f : Paint) (a b : Site) (s t : List Wire)
    (hs : ∀ q ∈ s, out f q = f a) (ht : ∀ q ∈ t, out f q = f b) :
    trail f a (s ++ t) b = delta (f a) (f b) := by
  have last (l : List Wire) (x : Site) (hl : ∀ q ∈ l, out f q = f b) :
      trail f x l b = delta (f x) (f b) := by
    induction l generalizing x with
    | nil => rfl
    | cons i l ih =>
      have hi := hl i List.mem_cons_self
      rw [trail,ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)),hi]
      change _ + delta (out f i) _ = _
      rw [hi]; simp [delta]
  induction s generalizing a with
  | nil => exact last t a ht
  | cons i s ih =>
    have hi := hs i List.mem_cons_self
    have h' : f (leaf i) = f a := hi
    rw [List.cons_append,trail,ih (leaf i) (fun q hq =>
      (hs q (List.mem_cons_of_mem _ hq)).trans hi.symm),hi,h']
    simp [delta]

def colors (V : List Nat) (U : Fin V.length → Bool) (A : Bits) : Paint
  | leaf i => A i
  | node v => (List.finRange V.length).any (fun x => decide (V.get x = v) && U x)

theorem painted {V : List Nat} (hd : V.Nodup) (U : Fin V.length → Bool) (A : Bits)
    (x : Fin V.length) : colors V U A (node (V.get x)) = U x := by
  apply Bool.eq_iff_iff.mpr
  simp only [colors,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,hi,hu⟩
    rw [← get_inj hd hi]; exact hu
  · intro h; exact ⟨x,List.mem_finRange _,rfl,h⟩

def crossing (a b : Bool) : Nat := if a && !b then 1 else 0

theorem sum_filter {α : Type} (l : List α) (p : α → Bool) :
    (l.map fun x => if p x then 1 else 0).sum = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,ih]
    cases p x <;> simp [Nat.add_comm]

namespace Indexing
variable {V : List Nat} {E : Net} (I : Indexing V E)

def terminal (U : Fin V.length → Bool) (k : Port V → Nat) (w : Wire) : Bool :=
  (List.finRange (3*V.length)).any (fun x =>
    if U (vOf x) && U (vOf (I.mate x)) then decide (w ∈ I.seq x)
    else if U (vOf x) && !U (vOf (I.mate x)) then decide (w ∈ (I.seq x).take (k x))
    else false)

theorem chosen {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0)
    (U : Fin V.length → Bool) (k : Port V → Nat) (x : Port V)
    (hb : U (vOf (I.mate x)) = false) (w : Wire) (hw : w ∈ I.seq x) :
    I.terminal U k w = true ↔ U (vOf x) = true ∧ w ∈ (I.seq x).take (k x) := by
  unfold terminal
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y,_,hy⟩
    have hy' : w ∈ I.seq y := by
      split at hy
      · exact of_decide_eq_true hy
      · split at hy
        · exact List.mem_of_mem_take (of_decide_eq_true hy)
        · contradiction
    rcases I.disjoint h done y x w hy' hw with rfl | he
    · cases ha : U (vOf y) <;> simp [ha,hb] at hy ⊢
      exact hy
    · rw [he,hb] at hy; simp at hy
  · rintro ⟨ha,hm⟩
    exact ⟨x,List.mem_finRange _,by simp [ha,hb,hm]⟩

/-- An internal path has one color. On a boundary path, the selected
prefix and remaining suffix give exactly one color change. -/
theorem trace_edge {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0)
    (U : Fin V.length → Bool) (k : Port V → Nat) (x : Port V) :
    let f := colors V U (I.terminal U k)
    let e := I.edge x
    trail f e.a e.m e.b = delta (f e.a) (f e.b) := by
  intro f e
  have init (y : Port V) : f (I.edge y).a = U (vOf y) := by
    rw [show (I.edge y).a = vertex V y from I.source _]
    exact painted h.nd _ _ _
  have dest (y : Port V) : f (I.edge y).b = U (vOf (I.mate y)) := by
    rw [I.destination]; exact painted h.nd _ _ _
  have low (y : Port V) (hb : U (vOf (I.mate y)) = false) :
      trail f (I.edge y).a (I.seq y) (I.edge y).b = delta (f (I.edge y).a) (f (I.edge y).b) := by
    let s := (I.seq y).take (k y)
    let t := (I.seq y).drop (k y)
    have eq : s ++ t = I.seq y := List.take_append_drop _ _
    have nd : (s ++ t).Nodup := eq.symm ▸ I.nodup h done y
    rw [← eq]
    apply interval
    · intro i hi
      rw [init]
      apply Bool.eq_iff_iff.mpr
      change I.terminal U k i = true ↔ _
      rw [I.chosen h done U k y hb i (List.mem_of_mem_take hi)]
      exact ⟨And.left,fun ha => ⟨ha,hi⟩⟩
    · intro i hi
      rw [dest,hb]
      apply Bool.eq_false_iff.mpr
      intro hi'
      have hs := ((I.chosen h done U k y hb i (List.mem_of_mem_drop hi)).mp hi').2
      exact (List.nodup_append.mp nd).2.2 i hs i hi rfl
  cases hb : U (vOf (I.mate x)) with
  | false => exact low x hb
  | true =>
    cases ha : U (vOf x) with
    | false =>
      have hm := low (I.mate x) (by rw [I.inverse,ha])
      rw [I.seq_rev,I.reversed] at hm
      simp only [Link.rev,seq,trail_rev] at hm
      exact hm.trans (delta_symm _ _)
    | true =>
      have hall (w : Wire) (hw : w ∈ I.seq x) : out f w = f (I.edge x).a := by
        rw [init,ha]
        exact List.any_eq_true.mpr ⟨x,List.mem_finRange _,by simp [ha,hb,hw]⟩
      simpa only [List.append_nil,seq] using
        interval f (I.edge x).a (I.edge x).b (I.seq x) [] hall (by simp)

theorem capacity {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0)
    (U : Fin V.length → Bool) (k : Port V → Nat) :
    cap E (colors V U (I.terminal U k)) = (I.core h done).boundaryCap U := by
  let f := colors V U (I.terminal U k)
  let C (e : Link) := crossing (f e.a) (f e.b)
  have per (e : Link) (he : e ∈ E) : trail f e.a e.m e.b = C e + C e.rev := by
    obtain ⟨i,rfl⟩ := List.get_of_mem he
    have hh := I.trace_edge h done U k (I.back (i,false))
    have heq : I.edge (I.back (i,false)) = E.get i := by rw [edge,I.fg]; rfl
    dsimp only at hh
    rw [heq] at hh
    refine hh.trans ?_
    change delta (f (E.get i).a) (f (E.get i).b) =
      crossing (f (E.get i).a) (f (E.get i).b) + crossing (f (E.get i).b) (f (E.get i).a)
    cases f (E.get i).a <;> cases f (E.get i).b <;> rfl
  change cap E f = _
  unfold cap boundaryCap
  rw [List.map_congr_left per, ← I.total C, ← sum_filter]
  congr 1
  apply List.map_congr_left
  intro x _
  have src : (I.edge x).a = vertex V x := I.source x
  unfold C
  rw [src,I.destination]
  unfold f vertex
  rw [painted h.nd,painted h.nd]
  rfl

theorem prefix_demand {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0)
    (U : Fin V.length → Bool) (k : Port V → Nat) :
    Needs (I.terminal U k) ((I.core h done).boundaryCap U) := by
  rw [← I.capacity h done U k]
  exact h.demand (colors V U (I.terminal U k))

theorem connected {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0)
    (U : Fin V.length → Bool) (hu : ∃ u, U u = true) (hv : ∃ v, U v = false) :
    1 ≤ (I.core h done).boundaryCap U := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  by_cases he : (I.core h done).boundaryCap U = 0
  · let A := I.terminal U (fun _ => 0)
    have hz : cap E (colors V U A) = 0 := (I.capacity h done U _).trans he
    have hf := (h.demand (colors V U A)).1
    rw [hz] at hf
    obtain ⟨b,hb⟩ := card_extreme _ hf
    have hh (x : Fin V.length) : U x = b :=
      (painted h.nd U A x).symm.trans (h.root _ hz b hb _ (List.get_mem V x))
    have eq := (hh u).trans (hh v).symm
    rw [hu,hv] at eq; contradiction
  · omega

def labeled {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0) : LabeledCore V.length where
  core := I.core h done
  edgeMarks := I.seq
  edgeMarks_len _ := rfl
  edgeMarks_rev := I.seq_rev
  edgeMarks_nodup := I.nodup h done
  edgeMarks_disjoint := I.disjoint h done
  connected := I.connected h done
  ordered_prefix_floor U k _ := (I.prefix_demand h done U k).1
  ordered_prefix_card7 U k _ := (I.prefix_demand h done U k).2.1
  ordered_prefix_card8 U k _ := (I.prefix_demand h done U k).2.2

end Indexing
end Golay.Cut

namespace Golay

/-- Every exact valid circuit yields a labeled cubic core of the stated order.
There is no assumption about depth, first-layer form, or local gate placement. -/
theorem circuit_to_labeled_core (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) :
    ∃ B : Nat, B + 46 = 2 * totalCNOTs c ∧ Nonempty (LabeledCore B) := by
  obtain ⟨_,_,h⟩ := Cut.open_graph c hc v
  obtain ⟨V,E,live,done,sz⟩ := Cut.compress h
  obtain ⟨I⟩ := Cut.indexing live done
  exact ⟨V.length,sz,⟨I.labeled live done⟩⟩

/-- EXP-065 with all core hypotheses discharged, using its own 73-type bound. -/
theorem circuit_cnot_ge_35 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) : 35 ≤ totalCNOTs c := by
  obtain ⟨B,eq,⟨H⟩⟩ := circuit_to_labeled_core c hc v
  exact (TerminalCore.terminal_core_cnot_ge_35 eq H.core H.small_cluster_cuts).2

/-- EXP-071 with all labeled core hypotheses discharged. -/
theorem circuit_cnot_ge_36 (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) : 36 ≤ totalCNOTs c := by
  obtain ⟨B,eq,⟨H⟩⟩ := circuit_to_labeled_core c hc v
  exact (LabeledCore.heptad_terminal_core_cnot_ge_36 eq H).2

end Golay
