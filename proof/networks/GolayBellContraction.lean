import Proof.GolayLocalTensors

/-! EXP-082. Bell contraction in signed stabilizer coordinates.
The bra <00|+<11| retains precisely matching binary Pauli labels.
For X^x Z^z the two matched real matrices give sign +1, also at x=z=1.
Thus the contracted tableau is obtained by projecting matched rows.
An identity row with nontrivial phase would make the contraction zero.
-/
namespace Golay.Tensor
open Cut Cut.Site

abbrev Pin (n : Nat) := (Fin n × Bool) ⊕ Wire
def port {n : Nat} (b : Bool) (i : Fin n) : Pin n := .inl (i,b)
def extPin (n : Nat) (i : Wire) : Pin n := .inr i
def pins (n : Nat) : List (Pin n) :=
  ((List.finRange n).map (port false) ++ (List.finRange n).map (port true)) ++ wires.map (extPin n)
def site (D : Diagram) : Pin D.length → Site
  | .inl (i,b) => if b then (D.get i).b else (D.get i).a
  | .inr q => leaf q

theorem pins_all (n : Nat) (p : Pin n) : p ∈ pins n := by
  rcases p with ⟨i,b⟩|q
  · cases b <;> simp [pins,port,List.mem_finRange]
  · simp [pins,extPin,wires,List.mem_finRange]

theorem pins_unique (n : Nat) : (pins n).Nodup := by
  have nd (b) : ((List.finRange n).map (port b)).Nodup :=
    nodup_map_inj (fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)) (List.nodup_finRange n)
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nd _,nd _,?_⟩,
    nodup_map_inj (fun _ _ h => Sum.inr.inj h) (List.nodup_finRange _),?_⟩
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    simp [port]
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with h|h <;>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h <;> simp [port,extPin]

def Matched {n} (x : Word (Pin n)) := ∀ i, x (port false i) = x (port true i)
def visible {n} (x : Word (Pin n)) : Pa := fun i => x (extPin n i)

theorem pair_pins {n} (f : Pin n → Bool) :
    paritySum f (pins n) = (paritySum (fun i => f (port false i) ^^ f (port true i))
      (List.finRange n) ^^ paritySum (fun i => f (extPin n i)) wires) := by
  rw [pins,parity_append,parity_append,parity_map,parity_map,parity_map,parity_xor]

theorem matched_twist {n} {x y : Word (Pin n)} (hx : Matched x) (hy : Matched y) :
    twist (pins n) x y = twist wires (visible x) (visible y) := by
  unfold twist
  rw [pair_pins,parity_zero (fun i _ => by rw [hx i,hy i,Bool.xor_self]),Bool.false_xor]
  rfl

theorem target_twist {x y : Pa} (hx : TargetPa x) (hy : TargetPa y) :
    twist wires x y = false := by
  have eq (l : List Wire) : twist l x y = xorOn l (fun i => Zs x i && Xs y i) := by
    unfold twist
    induction l <;> simp only [paritySum,xorOn_cons,xorOn_nil,Zs,Xs, *]
  rw [eq]
  exact hx.2 _ hy.1

theorem clamped {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    (p : Row) : TargetPa (finalRows c p) :=
  target _ hc v _ (List.mem_map.mpr ⟨p.val,p.property,rfl⟩)

/-- The 2^23 propagated rows exhaust the centralizer. -/
theorem exhausted {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    (x : Pa) (ok : ∀ p, Comm wires x (finalRows c p)) : ∃ p, finalRows c p = x := by
  let L := outputList (flattenCircuit c)
  have hx (y) (hy : y ∈ L) : Comm wires x y := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact ok ⟨p,hp⟩
  suffices x ∈ L by
    obtain ⟨p,hp,e⟩ := List.mem_map.mp this
    exact ⟨⟨p,hp⟩,e⟩
  apply Classical.byContradiction
  intro outside
  have nd : (x::L).Nodup := List.nodup_cons.mpr ⟨outside,
    nodup_map_inj (injective _ (legal c hc)) (pool_unique (List.nodup_finRange 23))⟩
  have co (a) (ha : a ∈ x::L) (b) (hb : b ∈ x::L) :
      paritySum (fun i => sym (a i) (b i)) wires = false := by
    rw [← comm_iff]
    have ha' := List.mem_cons.mp ha
    have hb' := List.mem_cons.mp hb
    rcases ha' with ha'|ha' <;> rcases hb' with hb'|hb'
    · rw [ha',hb']; exact Eq.refl _
    · rw [ha']; exact hx _ hb'
    · rw [hb']; exact Eq.symm (hx _ ha')
    unfold Comm
    rw [target_twist (target _ hc v _ ha') (target _ hc v _ hb'),
        target_twist (target _ hc v _ hb') (target _ hc v _ ha')]
  let cols : List (Leg Pa) := wires.map fun i p => p i
  have sep (a : Pa) (_ : a ∈ x::L) (b : Pa) (_ : b ∈ x::L)
      (e : ∀ y ∈ cols, y (id a) = y (id b)) : a = b := by
    funext i
    exact e (fun p => p i) (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  have h := isotropic_size cols _ id nd sep (by
    intro a ha b hb d hd
    have tri : ∀ u v w : Axis, triangle u v w = (sym u v ^^ (sym u w ^^ sym v w)) := by decide
    unfold cols
    rw [parity_map]
    simp only [id_eq,tri,parity_xor,co a ha b hb,co a ha d hd,co b hb d hd]
    rfl)
  simp only [cols,L,List.length_cons,outputList,List.length_map,pool_length,wires,List.length_finRange] at h
  omega

theorem target_rows {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    (x : Pa) (tx : TargetPa x) : ∃ p, finalRows c p = x := by
  apply exhausted hc v
  intro p
  unfold Comm
  rw [target_twist tx (clamped hc v p),target_twist (clamped hc v p) tx]

def liftRow (D : Diagram) (r : Readout) (p : Row) : Word (Pin D.length)
  | .inl (i,_) => (D.get i).leg p
  | .inr q => r p q

theorem lift_compatible {D r} (h : Across D r) (p q : Row) :
    Compatible (pins D.length) (site D) (liftRow D r p) (liftRow D r q) := by
  intro f
  rw [pair_pins,xor_zero]
  change paritySum (fun i => (f (D.get i).a && form (D.get i).leg p q) ^^
    (f (D.get i).b && form (D.get i).leg p q)) (List.finRange D.length) = source r f p q
  rw [← h f p q]
  unfold flux
  conv => rhs; arg 2; rw [← enumerate D]
  rw [parity_map]
  exact parity_congr (fun i _ => (Bool.and_xor_distrib_right _ _ _).symm)

/-- Exact signed Bell contraction. The relation includes every matching row,
including those with zero external word. This enforces nonzero contraction
and fixes all output signs in the canonical cyclic coordinates. -/
def Contract (D : Diagram) (M : Word (Pin D.length) → Prop)
    (s : Word (Pin D.length) → Phase) :=
  ∀ p : Pa, ∀ z : Phase, (∃ x, M x ∧ Matched x ∧ visible x = p ∧ s x = z) ↔
    TargetPa p ∧ z = unitPhase

def ExactNetwork (D : Diagram) :=
  ∃ M s, ProductTableau (pins D.length) (site D) M s ∧ Contract D M s

theorem signed_contraction {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {D : Diagram} (h : Across D (finalRows c)) : ExactNetwork D := by
  obtain ⟨M,co,inc⟩ := complete_local _ (pins_all D.length) (site D) _ (lift_compatible h)
  let N := fun x => M x ∧ Matched x
  have tgt (x) (hx : N x) : TargetPa (visible x) := by
    have comm (p) : Comm wires (visible x) (finalRows c p) := by
      have hh := compatible_comm (co.commute _ _ hx.1 (inc p))
      have hb : Matched (liftRow D (finalRows c) p) := fun _ => rfl
      unfold Comm at hh
      rw [matched_twist hx.2 hb,matched_twist hb hx.2] at hh
      exact hh
    obtain ⟨p,hp⟩ := exhausted hc v _ comm
    rw [← hp]; exact clamped hc v p
  have cn : Closed N := by
    intro x y hx hy
    exact ⟨co.closed _ _ hx.1 hy.1, fun i => by simp only [addW,hx.2 i,hy.2 i]⟩
  have ne : N zeroW := by
    refine ⟨co.saturated _ ?_,fun _ => rfl⟩
    intro y _ f
    exact parity_zero (by simp [zeroW])
  have pos (x y) (hx : N x) (hy : N y) : twist (pins D.length) x y = false := by
    rw [matched_twist hx.2 hy.2,target_twist (tgt _ hx) (tgt _ hy)]
  obtain ⟨s,sg,eq⟩ := lift_signs _ (pins_all D.length) co.closed
    (fun x y hx hy => compatible_comm (co.commute _ _ hx hy)) (fun _ p => p.1) cn ne
    (fun _ => unitPhase) (by intro x y hx hy; rw [pos _ _ hx hy]; rfl)
  refine ⟨M,s,co.product sg ⟨ne.1,eq _ ne⟩,?_⟩
  intro p z
  constructor
  · rintro ⟨x,hx,mx,rfl,rfl⟩
    exact ⟨tgt _ ⟨hx,mx⟩,eq _ ⟨hx,mx⟩⟩
  rintro ⟨tp,rfl⟩
  obtain ⟨p,hp⟩ := target_rows hc v _ tp
  exact ⟨_,inc p,fun _ => rfl,hp,eq _ ⟨inc p,fun _ => rfl⟩⟩

/-- Conversely every exact signed network admits the commutator labelling,
without changing a vertex, endpoint or edge multiplicity. -/
theorem label_network {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {D : Diagram} (ex : ExactNetwork D) :
    ∃ E, Across E (finalRows c) ∧ trace E = trace D := by
  classical
  obtain ⟨M,s,localT,contract⟩ := ex
  have rows (p : Row) := (contract _ unitPhase).mpr ⟨clamped hc v p,rfl⟩
  let t (p) := Classical.choose (rows p)
  have row (p) : M (t p) ∧ Matched (t p) ∧ visible (t p) = finalRows c p ∧ s (t p) = unitPhase :=
    Classical.choose_spec (rows p)
  let F (i : Fin D.length) : Bond := ⟨(D.get i).a,(D.get i).b,fun p => t p (port false i)⟩
  let E := (List.finRange D.length).map F
  refine ⟨E,?_,?_⟩
  · intro f p q
    have he := localT.local_commute _ _ (row p).1 (row q).1 f
    rw [pair_pins,xor_zero] at he
    unfold flux E
    rw [parity_map]
    refine Eq.trans ?_ (he.trans ?_)
    · apply parity_congr
      intro i _
      simp only [F,crossing,form,port,site]
      have eq (r : Row) := (row r).2.1 i
      unfold port at eq
      rw [← eq p,← eq q]
      exact Bool.and_xor_distrib_right _ _ _
    apply parity_congr
    intro i _
    change (out f i && sym (visible (t p) i) (visible (t q) i)) = _
    rw [(row p).2.2.1,(row q).2.2.1]
  · unfold trace E
    conv => rhs; arg 2; rw [← enumerate D]
    rw [List.map_map,List.map_map]
    rfl

/-- Physical topology in the stabilizer relaxation. The two-legged leaf
tensors absorb local Cliffords. Every internal site is trivalent at minimum. -/
structure SignedMinimum (V : List Nat) (D : Diagram) : Prop where
  diagram : ExactNetwork D
  nodes_distinct : V.Nodup
  trivalent : ∀ u, load D (fun z => hit z (node u)) = 3 * V.count u
  outputs : ∀ i, load D (fun z => hit z (leaf i)) = 1
  least : ∀ W E, W.Nodup → (∀ a, load E a ≤ slots W wires a) → ExactNetwork E →
    V.length ≤ W.length

theorem Minimum.signed {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {V D} (H : Minimum (finalRows c) V D) : SignedMinimum V D := by
  refine ⟨signed_contraction hc v H.law,H.nd,H.cubic,H.terminals hc v,?_⟩
  intro W E nd budget ex
  obtain ⟨F,hf,e⟩ := label_network hc v ex
  apply H.least W F
  refine ⟨nd,fun a => ?_,hf⟩
  have he (L : Diagram) : load L a = weight (trace L) a := by
    simp [load,weight,trace,Function.comp_def]
  rw [he,e,← he]
  exact budget a

theorem minimum_signed_core {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {B : Nat} {L : LabeledCore B} (h : Obtained (finalRows c) L) :
    ∃ V D, SignedMinimum V D ∧ V.length = B + 23 ∧
      ∃ (n : Nat) (W : List Nat) (E : Net) (hl : Live n W E)
        (done : ∀ i, deg E (leaf i) = 0) (I : Indexing W E),
        Projects V (bare D) W E ∧ W.length = B ∧ HEq (I.labeled hl done) L := by
  obtain ⟨V,D,m,len,proj⟩ := h
  exact ⟨V,D,m.signed hc v,len,proj⟩

end Golay.Tensor
namespace Golay
open Tensor Cut Cut.Site

/-- End-to-end reduction for the exact signed stabilizer network. -/
theorem circuit_minimum_stabilizer_network (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid)
    (v : exactRay (output c)) :
    ∃ (B : Nat) (L : LabeledCore B) (V : List Nat) (D : Diagram),
      SignedMinimum V D ∧ V.length = B + 23 ∧
      Reduced L ∧ 26 ≤ B ∧ B % 2 = 0 ∧ B + 46 ≤ 2 * totalCNOTs c ∧
      ∃ (n : Nat) (W : List Nat) (E : Net) (hl : Live n W E)
        (done : ∀ i, deg E (leaf i) = 0) (I : Indexing W E),
        Projects V (bare D) W E ∧ W.length = B ∧ HEq (I.labeled hl done) L := by
  obtain ⟨B,L,red,orig,lo,ev,hi⟩ := circuit_to_minimum_core c hc v
  obtain ⟨V,D,sg,len,proj⟩ := minimum_signed_core hc v orig
  exact ⟨B,L,V,D,sg,len,red,lo,ev,hi,proj⟩

end Golay
