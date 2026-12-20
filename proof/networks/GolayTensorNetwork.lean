import Proof.GolayIsotropic

/-! EXP-082. Construct a stabilizer network from the actual Clifford word.
An edge carries the two Pauli bits on its shared bond for each input Z row.
Kirchhoff's law for the binary commutator is imposed for every coloring
(equivalently, separately on each tensor). This permits free local bases.
-/
namespace Golay.Tensor
open Cut Cut.Site
abbrev Row := {p // p ∈ pool wires}
abbrev Column := Leg Row
abbrev Readout := Row → Pa
structure Bond where
  a : Site
  b : Site
  leg : Column
abbrev Diagram := List Bond

def load (D : Diagram) (a : Site → Nat) :=
  (D.map fun e => a e.a + a e.b).sum
def crossing (e : Bond) (f : Paint) := f e.a ^^ f e.b
def flux (D : Diagram) (f : Paint) (p q : Row) :=
  paritySum (fun e => crossing e f && form e.leg p q) D
def source (r : Readout) (f : Paint) (p q : Row) :=
  paritySum (fun i => out f i && sym (r p i) (r q i)) wires
def Across (D : Diagram) (r : Readout) := ∀ f p q, flux D f p q = source r f p q
def trace (D : Diagram) : Raw := D.map fun e => (e.a,e.b)

@[simp] theorem load_cons (a b : Site) (x : Column) (D : Diagram) (w : Site → Nat) :
    load (⟨a,b,x⟩::D) w = w a + w b + load D w := rfl
@[simp] theorem flux_cons (a b : Site) (x : Column) (D : Diagram) (f : Paint) (p q : Row) :
    flux (⟨a,b,x⟩::D) f p q =
      (((f a ^^ f b) && form x p q) ^^ flux D f p q) := rfl
theorem load_append (D E : Diagram) (a : Site → Nat) :
    load (D ++ E) a = load D a + load E a := by simp [load]
theorem flux_append (D E : Diagram) (f : Paint) (p q : Row) :
    flux (D ++ E) f p q = (flux D f p q ^^ flux E f p q) := parity_append _ _ _

theorem filtered {α : Type} (l : List α) (f g : α → Bool) :
    paritySum g (l.filter f) = paritySum (fun x => f x && g x) l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h,paritySum,ih]

theorem limited {D : Diagram} {r : Readout} (h : Across D r)
    (L : List Pa) (cover : ∀ p ∈ L, ∃ i, r i = p) (f : Paint) :
    Limited L (out f) (cost (trace D) f) := by
  let b := fun e : Bond => crossing e f
  have count : cost (trace D) f = ((D.filter b).map Bond.leg).length := by
    simp only [trace,cost,List.map_map,List.length_map,← sum_filter]
    congr 1
    apply List.map_congr_left
    intro e _
    simp only [b,crossing,Function.comp_apply,delta]
    exact (show ∀ a b : Bool, (if a = b then 0 else 1) = (if a ^^ b then 1 else 0) by decide) _ _
  rw [count]
  apply rank_bound _ r cover
  intro p q
  unfold pairing outer
  rw [parity_map,parity_map,filtered,filtered]
  exact (h f p q).symm

def finalRows (c : Circuit) : Readout := fun p => (flattenCircuit c).foldl applyAtomicP p.val

theorem needs {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {D : Diagram} (h : Across D (finalRows c)) (f : Paint) :
    Needs (out f) (cost (trace D) f) := by
  have hh (g) := limited h (outputList (flattenCircuit c)) (by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact ⟨⟨p,hp⟩, rfl⟩) g
  apply demand c hc v _ _ (hh f)
  have eq : cost (trace D) (fun x => !f x) = cost (trace D) f := by
    unfold cost
    congr 1
    apply List.map_congr_left
    intro e _
    change delta (!f e.1) (!f e.2) = _
    cases f e.1 <;> cases f e.2 <;> rfl
  rw [← eq]
  exact hh (fun x => !f x)


theorem one_change {l : List Wire} (nd : l.Nodup) {i : Wire} (hi : i ∈ l)
    (a b : Wire → Bool) (same : ∀ j, j ≠ i → a j = b j) :
    (paritySum a l ^^ paritySum b l) = (a i ^^ b i) := by
  rw [← parity_xor]
  induction l with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
    rw [paritySum]
    by_cases hj : j = i
    · subst j
      rw [parity_zero (fun k hk => (xor_zero _ _).mpr (same k fun e => hn (e ▸ hk))),Bool.xor_false]
    rw [same j hj,Bool.xor_self,Bool.false_xor]
    exact ih nd ((List.mem_cons.mp hi).resolve_left (Ne.symm hj))

/-- One exposed CNOT half, with optional pending socket from the other half.
The temporal edge is needed only after the first use of the wire. -/
theorem socket (D : Diagram) (V : List Nat) (T : List Wire) (i : Wire)
    (rv : V.Nodup) (rt : T.Nodup) (r s : Readout) (x : Column)
    (same : ∀ p q j, j ≠ i → sym (r p j) (r q j) = sym (s p j) (s q j))
    (diff : ∀ p q, (sym (r p i) (r q i) ^^ sym (s p i) (s q i)) = form x p q)
    (extra : (Site → Nat) → Nat) (pending : Paint → Row → Row → Bool)
    (bal : ∀ a, load D a + extra a = slots V T a)
    (law : ∀ f p q, (flux D f p q ^^ pending f p q) = source r f p q)
    (stable : ∀ a, extra (a ∘ liftAt i V.sum.succ) = extra a)
    (inv : ∀ f, pending (f ∘ liftAt i V.sum.succ) = pending f) :
    ∃ (E : Diagram) (W : List Nat) (S : List Wire) (u : Site),
      W.Nodup ∧ S.Nodup ∧ W.length + S.length = V.length + T.length + 1 ∧
      (∀ a, load E a + extra a + a u = slots W S a) ∧
      (∀ f p q, (flux E f p q ^^ pending f p q ^^ (f u && form x p q)) = source s f p q) ∧
      (∀ j, j ≠ i → u ≠ leaf j) := by
  have change (f g : Paint) (p q : Row) (eq : ∀ j, j ≠ i → out g j = out f j) :
      (source r g p q ^^ source s f p q) =
        ((out g i && sym (r p i) (r q i)) ^^ (out f i && sym (s p i) (s q i))) :=
    one_change (List.nodup_finRange 23) (List.mem_finRange i) _ _
      (fun j hj => by rw [eq j hj,same p q j hj])
  by_cases h : i ∈ T
  · let v := V.sum.succ
    let R := liftAt i v
    let F := D.map fun e => Bond.mk (R e.a) (R e.b) e.leg
    refine ⟨⟨node v,leaf i,fun p => s p i⟩::F,v::V,T,node v,
      List.nodup_cons.mpr ⟨fresh _, rv⟩,rt,by simp [Nat.add_right_comm],?_,?_,by simp⟩
    · intro a
      have he : load F a = load D (a ∘ R) := by simp [F,load,Function.comp_def]
      have hh : slots V (T.erase i) (a ∘ R) = slots V (T.erase i) a := by
        have eq : (T.erase i).map (fun j => (a ∘ R) (leaf j)) = (T.erase i).map (fun j => a (leaf j)) := by
          apply List.map_congr_left
          intro j hj
          have ne : j ≠ i := fun e => not_mem_erase_self_of_nodup rt (e ▸ hj)
          simp [R,liftAt,ne]
        unfold slots; rw [eq]; simp [R,liftAt]
      have hb := bal (a ∘ R)
      rw [stable] at hb
      rw [load_cons,he]
      unfold slots at hh hb ⊢
      rw [sum_remove h (fun j => (a ∘ R) (leaf j))] at hb
      rw [sum_remove h (fun j => a (leaf j))]
      have e : (a ∘ R) (leaf i) = a (node v) := by simp [R,liftAt]
      rw [e] at hb
      simp only [List.map_cons,List.sum_cons]
      omega
    intro f p q
    have hf : flux F f p q = flux D (f ∘ R) p q := by
      unfold flux F; rw [parity_map]; rfl
    have he := law (f ∘ R) p q
    rw [inv] at he
    have e := change f (f ∘ R) p q (by intro j hj; simp [out,R,liftAt,hj])
    have hi : out (f ∘ R) i = f (node v) := by simp [out,R,liftAt]
    rw [hi] at e
    rw [flux_cons,hf,Bool.xor_assoc _ (flux D _ _ _) (pending _ _ _),he]
    change ((((f (node v) ^^ out f i) && sym (s p i) (s q i)) ^^ _) ^^ _) = _
    exact (show ∀ a b j k m n t : Bool, (j ^^ k) = t →
      (m ^^ n) = ((a && j) ^^ (b && k)) → (((a ^^ b) && k) ^^ m ^^ (a && t)) = n
      by decide) _ _ _ _ _ _ _ (diff p q) e
  refine ⟨D,V,i::T,leaf i,rv,List.nodup_cons.mpr ⟨h,rt⟩,by simp [Nat.add_assoc],?_,?_,
    by intro j hj; simp [Ne.symm hj]⟩
  · intro a; rw [bal]; unfold slots; simp; omega
  intro f p q
  rw [law]
  exact (show ∀ a j k m n t : Bool, (j ^^ k) = t →
    (m ^^ n) = ((a && j) ^^ (a && k)) → (m ^^ (a && t)) = n
    by decide) _ _ _ _ _ _ (diff p q) (change f f p q (by simp))

structure Prefix (r : Readout) (n : Nat) where
  D : Diagram
  V : List Nat
  T : List Wire
  nd : V.Nodup
  unique : T.Nodup
  count : V.length + T.length = 2*n
  slots_eq : ∀ a, load D a = slots V T a
  law : Across D r

theorem gate {r : Readout} {n : Nat} (P : Prefix r n) (o : AtomicOp) (ok : Legal o) :
    Nonempty (Prefix (fun p => applyAtomicP (r p) o) (n + price o)) := by
  cases o with
  | loc l =>
    refine ⟨⟨P.D,P.V,P.T,P.nd,P.unique,P.count,P.slots_eq,?_⟩⟩
    intro f p q
    rw [P.law]
    apply parity_congr
    intro i _
    have eq : ∀ a b, sym a b = sym (hAxis a) (hAxis b) ∧
        sym a b = sym (sAxis a) (sAxis b) := by decide
    cases l <;> simp only [applyAtomicP,oneP] <;> split <;>
      first | rfl | rw [← (eq _ _).1] | rw [← (eq _ _).2]
  | cx e =>
    obtain ⟨i,j⟩ := e
    change i ≠ j at ok
    let s : Readout := fun p k => if k = i then ctrl (r p i) (r p j) else r p k
    let t : Readout := fun p => cxP (r p) (i,j)
    let x : Column := fun p => ((r p i).1, (r p j).2)
    have hi : ∀ a b c d, (sym a c ^^ sym (ctrl a b) (ctrl c d)) =
        sym (a.1,b.2) (c.1,d.2) := by decide
    have hj : ∀ a b c d, (sym b d ^^ sym (targ a b) (targ c d)) =
        sym (a.1,b.2) (c.1,d.2) := by decide
    obtain ⟨E,W,S,u,nw,ns,len,bal,law,ne⟩ :=
      socket P.D P.V P.T i P.nd P.unique r s x
        (by intro p q k hk; simp [s,hk]) (by intro p q; simp [s,form,x,hi])
        (fun _ => 0) (fun _ _ _ => false) P.slots_eq
        (by intro f p q; rw [P.law,Bool.xor_false]) (fun _ => rfl) (fun _ => rfl)
    have fixed (f : Site → Bool) : (f ∘ liftAt j W.sum.succ) u = f u := by
      simp [liftAt,ne j (Ne.symm ok)]
    obtain ⟨F,U,R,v,nu,nr,len',bal',law',_⟩ :=
      socket E W S j nw ns s t x
        (by intro p q k hk; simp [s,t,cxP,hk])
        (by intro p q; simp [s,t,cxP,Ne.symm ok,form,x,hj])
        (fun a => a u) (fun f p q => f u && form x p q) bal
        (by intro f p q; simpa only [Bool.xor_false] using law f p q)
        (by intro a; simp [liftAt,ne j (Ne.symm ok)]) (by intro f; rw [fixed])
    refine ⟨⟨⟨u,v,x⟩::F,U,R,nu,nr,?_,?_,?_⟩⟩
    · have := P.count; simp only [price]; omega
    · intro a; rw [load_cons]; have := bal' a; omega
    · intro f p q
      rw [flux_cons]
      exact (show ∀ a b c d : Bool, (((a ^^ b) && c) ^^ d) = (d ^^ (a && c) ^^ (b && c))
        by decide) _ _ _ _ |>.trans (law' f p q)

theorem construct (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid) :
    Nonempty (Prefix (finalRows c) (totalCNOTs c)) := by
  have aux (ops : List AtomicOp) (h : ∀ o ∈ ops, Legal o)
      (r : Readout) (n : Nat) (P : Prefix r n) :
      Nonempty (Prefix (fun p => ops.foldl applyAtomicP (r p)) (n + (ops.map price).sum)) := by
    induction ops generalizing r n with
    | nil => simpa using (show Nonempty (Prefix r n) from ⟨P⟩)
    | cons a ops ih =>
      obtain ⟨Q⟩ := gate P a (h _ List.mem_cons_self)
      simpa only [List.map_cons,List.sum_cons,Nat.add_assoc,List.foldl_cons] using
        ih (fun o ho => h _ (List.mem_cons_of_mem _ ho)) _ _ Q
  have start : Prefix (fun p => p.val) 0 := by
    refine ⟨[],[],[],.nil,.nil,rfl,fun _ => rfl,?_⟩
    intro f p q
    symm
    exact parity_zero (fun i _ => by
      have a := ((pool_mem _ _).mp p.property).1 i
      have b := ((pool_mem _ _).mp q.property).1 i
      simp [sym,a,b])
  have hh := aux _ (legal c hc) _ _ start
  rw [Nat.zero_add,prices] at hh
  exact hh

/-- Subcubic networks allow unused sockets. Minimality will force equality. -/
structure Realizes (r : Readout) (V : List Nat) (D : Diagram) : Prop where
  nd : V.Nodup
  budget : ∀ a, load D a ≤ slots V wires a
  law : Across D r

theorem touched {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {D : Diagram} (law : Across D (finalRows c)) (i : Wire) :
    1 ≤ load D (fun z => hit z (leaf i)) := by
  let f := fun z => decide (z = leaf i)
  have cost_le (E : Diagram) : cost (trace E) f ≤ load E (fun z => hit z (leaf i)) := by
    induction E with
    | nil => exact Nat.le_refl _
    | cons e E ih =>
      change delta (f e.a) (f e.b) + cost (trace E) f ≤ hit e.a (leaf i) + hit e.b (leaf i) + _
      apply Nat.add_le_add _ ih
      by_cases ha : e.a = leaf i <;> by_cases hb : e.b = leaf i <;> simp [delta,f,hit,ha,hb]
  have h := (needs hc v law f).1
  apply Nat.le_trans _ (cost_le D)
  by_cases z : cost (trace D) f = 0
  · obtain ⟨b,hb⟩ := card_extreme _ (z ▸ h)
    have he := hb i
    simp [out,f] at he
    have h0 := hb 0
    have h1 := hb 1
    rw [he] at h0 h1
    simp [out,f] at h0 h1
    exact False.elim ((by decide : (0 : Wire) ≠ 1) (h0.trans h1.symm))
  omega

theorem circuit_network (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c)) :
    ∃ V D, Realizes (finalRows c) V D ∧ V.length + 23 = 2 * totalCNOTs c := by
  obtain ⟨P⟩ := construct c hc
  have perm : P.T.Perm wires := by
    apply List.perm_iff_count.mpr
    intro i
    have h := touched hc v P.law i
    rw [P.slots_eq,slot_leaf] at h
    rw [count_one P.unique (List.count_pos_iff.mp h),wires,count_one (List.nodup_finRange 23) (List.mem_finRange _)]
  refine ⟨P.V,P.D,⟨P.nd,fun a => ?_,P.law⟩,?_⟩
  · rw [P.slots_eq,slots,slots,sum_perm perm]
    exact Nat.le_refl _
  have := P.count
  rwa [perm.length_eq,wires,List.length_finRange] at this

end Golay.Tensor
