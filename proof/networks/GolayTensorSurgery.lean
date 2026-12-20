import Proof.GolayTensorNetwork

/-! EXP-082. Actual graph surgery, including zero- and one-leg regions.
The open ends are a list, so parallel bonds and repeated outside sites
retain their multiplicity. No connectedness assumption on a region. -/
namespace Golay.Tensor
open Cut Cut.Site
abbrev Socket := Site × Column

def sockets (L : List Socket) (a : Site → Nat) := (L.map fun x => a x.1).sum
def signal (L : List Socket) (f : Paint) (p q : Row) :=
  paritySum (fun e => f e.1 && form e.2 p q) L
def boundary (L : List Socket) (p q : Row) := paritySum (fun e => form e.2 p q) L

theorem detach (D : Diagram) (f : Paint) :
    ∃ E : Diagram, ∃ L : List Socket,
      L.length = cost (trace D) f ∧
      (∀ a, load E a + sockets L a = load D (fun z => if f z then 0 else a z)) ∧
      (∀ g p q, (flux E g p q ^^ signal L g p q) =
        flux D (fun z => !f z && g z) p q) ∧
      (∀ p q, boundary L p q = flux D f p q) := by
  induction D with
  | nil => exact ⟨[],[],rfl,fun _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩
  | cons e D ih =>
    obtain ⟨a,b,x⟩ := e
    obtain ⟨E,L,hl,hw,hg,hp⟩ := ih
    have co : cost (trace (⟨a,b,x⟩::D)) f = delta (f a) (f b) + cost (trace D) f := rfl
    have ss (u : Site) (g : Paint) (p q : Row) : signal ((u,x)::L) g p q =
        ((g u && form x p q) ^^ signal L g p q) := rfl
    have sw (u : Site) (a : Site → Nat) : sockets ((u,x)::L) a = a u + sockets L a := rfl
    have sb (u : Site) (p q : Row) : boundary ((u,x)::L) p q = (form x p q ^^ boundary L p q) := rfl
    cases ha : f a <;> cases hb : f b
    · refine ⟨⟨a,b,x⟩::E,L,by simp [co,delta,ha,hb,hl],?_,?_,?_⟩
      · intro w; simp [ha,hb,← hw,Nat.add_assoc]
      · intro g p q; simp [ha,hb,← hg]
      · intro p q; simp [ha,hb,hp]
    · refine ⟨E,(a,x)::L,by simp [co,delta,ha,hb,hl,Nat.add_comm],?_,?_,?_⟩
      · intro w; simp [sw,ha,hb,← hw]; omega
      · intro g p q; rw [ss,Bool.xor_left_comm, hg,flux_cons]; simp [ha,hb]
      · intro p q; simp [sb,ha,hb,hp]
    · refine ⟨E,(b,x)::L,by simp [co,delta,ha,hb,hl,Nat.add_comm],?_,?_,?_⟩
      · intro w; simp [sw,ha,hb,← hw]; omega
      · intro g p q; rw [ss,Bool.xor_left_comm, hg,flux_cons]; simp [ha,hb]
      · intro p q; simp [sb,ha,hb,hp]
    · refine ⟨E,L,by simp [co,delta,ha,hb,hl],?_,?_,?_⟩
      · intro w; simp [ha,hb,hw]
      · intro g p q; simp [ha,hb,hg]
      · intro p q; simp [ha,hb,hp]

def Patch (R : List Nat) (L : List Socket) : Prop :=
  ∃ W : List Nat, ∃ D : Diagram, W.Nodup ∧ W.length = R.length + (L.length - 2) ∧
    (∀ a, load D a + slots R wires a ≤ sockets L a + slots W wires a) ∧
    (∀ f p q, flux D f p q = signal L f p q)

theorem patch_four (R : List Nat) (nd : R.Nodup) (a b c d : Socket)
    (k : Single a.2 b.2) (eq : ∀ p q, (form a.2 p q ^^ form b.2 p q) =
      (form c.2 p q ^^ form d.2 p q)) : Patch R [a,b,c,d] := by
  let u := R.sum.succ
  let v := (u::R).sum.succ
  obtain ⟨x,hx⟩ := k
  refine ⟨v::u::R,[⟨a.1,node u,a.2⟩,⟨b.1,node u,b.2⟩,⟨c.1,node v,c.2⟩,
    ⟨d.1,node v,d.2⟩,⟨node u,node v,x⟩],
    List.nodup_cons.mpr ⟨fresh _,List.nodup_cons.mpr ⟨fresh _,nd⟩⟩,rfl,?_,?_⟩
  · intro w; simp [load,slots,sockets]; omega
  intro f p q
  have pair : ∀ a b u x y : Bool, (((a ^^ u) && x) ^^ ((b ^^ u) && y)) =
      ((a && x) ^^ (b && y) ^^ (u && (x ^^ y))) := by decide
  have finish : ∀ a b u v x : Bool, ((a ^^ (u && x)) ^^ ((b ^^ (v && x)) ^^ ((u ^^ v) && x))) =
    (a ^^ b) := by decide
  simp only [flux_cons,show flux [] f p q = false from rfl,Bool.xor_false]
  rw [← Bool.xor_assoc,← Bool.xor_assoc ((f c.1 ^^ _) && _),pair,pair,← hx,← eq,finish]
  simp [signal,paritySum]

theorem patch (R : List Nat) (nd : R.Nodup) (L : List Socket)
    (small : L.length ≤ 4) (h : ∀ p q, boundary L p q = false) : Patch R L := by
  match L with
  | [] => exact ⟨R,[],nd,rfl,by intro w; simp [load,sockets],fun _ _ _ => rfl⟩
  | [a] =>
    refine ⟨R,[],nd,rfl,by intro w; simp [load,sockets],?_⟩
    intro f p q
    have hh := h p q
    simp [boundary,paritySum] at hh
    simp [signal,paritySum,hh,flux]
  | [a,b] =>
    refine ⟨R,[⟨a.1,b.1,a.2⟩],nd,rfl,by intro w; simp [load,sockets],?_⟩
    intro f p q
    have hh := h p q
    simp only [boundary,paritySum,Bool.xor_false,xor_zero] at hh
    simp only [flux_cons,show flux [] f p q = false from rfl,signal,paritySum,Bool.xor_false,hh]
    exact (show ∀ a b c : Bool, ((a ^^ b) && c) = (a && c ^^ b && c) by decide) _ _ _
  | [a,b,c] =>
    let v := R.sum.succ
    refine ⟨v::R,[⟨a.1,node v,a.2⟩,⟨b.1,node v,b.2⟩,⟨c.1,node v,c.2⟩],
      List.nodup_cons.mpr ⟨fresh _,nd⟩,rfl,?_,?_⟩
    · intro w; simp [load,slots,sockets]; omega
    intro f p q
    have hh := h p q
    simp only [boundary,paritySum,Bool.xor_false] at hh
    simp only [flux_cons,show flux [] f p q = false from rfl,signal,paritySum,Bool.xor_false]
    exact (show ∀ i j k u x y z : Bool, (x ^^ (y ^^ z)) = false →
      (((i ^^ u) && x) ^^ (((j ^^ u) && y) ^^ ((k ^^ u) && z))) =
      ((i && x) ^^ ((j && y) ^^ (k && z))) by decide) _ _ _ _ _ _ _ hh
  | [a,b,c,d] =>
    have eq (p q) : (form a.2 p q ^^ form b.2 p q) = (form c.2 p q ^^ form d.2 p q) := by
      have e := h p q
      simp only [boundary,paritySum,Bool.xor_false,← Bool.xor_assoc (form a.2 p q),xor_zero] at e
      exact e
    rcases four_leg _ _ _ _ eq with k|k|k
    · exact patch_four R nd a b c d k eq
    · have eq' (p q) : (form a.2 p q ^^ form c.2 p q) = (form b.2 p q ^^ form d.2 p q) :=
        (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) by decide) _ _ _ _ (eq p q)
      obtain ⟨W,D,nw,len,bal,sig⟩ := patch_four R nd a c b d k eq'
      refine ⟨W,D,nw,len,?_,?_⟩
      · intro w; rw [show sockets [a,b,c,d] w = sockets [a,c,b,d] w by simp [sockets]; omega]; exact bal w
      intro f p q; rw [sig]; simp only [signal,paritySum,Bool.xor_false]; rw [Bool.xor_left_comm (f c.1 && _)]
    · have eq' (p q) : (form a.2 p q ^^ form d.2 p q) = (form c.2 p q ^^ form b.2 p q) :=
        (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ d) = (c ^^ b) by decide) _ _ _ _ (eq p q)
      obtain ⟨W,D,nw,len,bal,sig⟩ := patch_four R nd a d c b k eq'
      refine ⟨W,D,nw,len,?_,?_⟩
      · intro w; rw [show sockets [a,b,c,d] w = sockets [a,d,c,b] w by simp [sockets]; omega]; exact bal w
      intro f p q; rw [sig]; simp only [signal,paritySum,Bool.xor_false]
      exact (show ∀ a b c d : Bool, (a ^^ (d ^^ (c ^^ b))) = (a ^^ (b ^^ (c ^^ d))) by decide) _ _ _ _
  | _::_::_::_::_::_ => simp at small

structure Minimum (r : Readout) (V : List Nat) (D : Diagram) : Prop extends Realizes r V D where
  least : ∀ W E, Realizes r W E → V.length ≤ W.length

theorem minimize {r V D} (h : Realizes r V D) : ∃ W E, Minimum r W E := by
  by_cases lt : ∃ W E, Realizes r W E ∧ W.length < V.length
  · obtain ⟨W,E,e,dec⟩ := lt
    exact minimize e
  exact ⟨V,D,h,fun W E e => Nat.le_of_not_lt (fun hlt => lt ⟨W,E,e,hlt⟩)⟩
termination_by V.length

def selected (V : List Nat) (f : Paint) := (V.filter (fun v => f (node v))).length

theorem Minimum.replace {r V D} (H : Minimum r V D) (f : Paint)
    (leaves : ∀ i, f (leaf i) = false) (small : cost (trace D) f ≤ 4) :
    selected V f ≤ cost (trace D) f - 2 := by
  let R := V.filter (fun v => !f (node v))
  obtain ⟨E,L,len,deg,signal',border⟩ := detach D f
  have h (p q) : boundary L p q = false := by
    rw [border,H.law]
    exact parity_zero (by intro i _; simp [out,leaves])
  obtain ⟨W,J,nw,size,budget,law⟩ :=
    patch R (H.nd.sublist List.filter_sublist) L (by omega) h
  have realizable : Realizes r W (E ++ J) := by
    refine ⟨nw,?_,?_⟩
    · intro a
      let w := fun z => if f z then 0 else a z
      have hh : slots V wires w = slots R wires a := by
        have eq (T : List Nat) : (T.map (fun i => w (node i))).sum =
            ((T.filter fun i => !f (node i)).map fun i => a (node i)).sum := by
          induction T with
          | nil => rfl
          | cons v l ih => cases e : f (node v) <;> simp [w,e] at ih ⊢ <;> exact ih
        have eq' : (wires.map fun i => w (leaf i)) = (wires.map fun i => a (leaf i)) := by
          simp [w,leaves]
        unfold slots R; rw [eq,eq']
      have hu := H.budget w
      rw [hh] at hu
      have hd : load E a + sockets L a = load D w := deg a
      rw [load_append]
      have := budget a
      omega
    · intro g p q
      rw [flux_append,law,signal',H.law]
      exact parity_congr (by intro i _; simp [out,leaves])
  have b := H.least _ _ realizable
  have e : selected V f + R.length = V.length := partition _ _
  omega

theorem single_cost (D : Diagram) (x : Site) :
    cost (trace D) (fun z => decide (z = x)) ≤ load D (fun z => hit z x) := by
  induction D with
  | nil => exact Nat.le_refl _
  | cons e D ih =>
    change delta (decide (e.a = x)) (decide (e.b = x)) + cost (trace D) (fun z => decide (z = x)) ≤
      hit e.a x + hit e.b x + load D (fun z => hit z x)
    apply Nat.add_le_add _ ih
    by_cases ha : e.a = x <;> by_cases hb : e.b = x <;> simp [delta,hit,ha,hb]

theorem Minimum.cubic {r V D} (H : Minimum r V D) (v : Nat) :
    load D (fun z => hit z (node v)) = 3 * V.count v := by
  have h := H.budget (fun z => hit z (node v))
  rw [slot_node] at h
  by_cases hv : v ∈ V
  · rw [count_one H.nd hv] at h ⊢
    have hh := single_cost D (node v)
    have hs := H.replace (fun z => decide (z = node v)) (by simp) (by omega)
    have hl : 0 < selected V (fun z => decide (z = node v)) :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hv,by simp⟩)
    omega
  rw [List.count_eq_zero.mpr hv] at h ⊢
  omega

theorem Minimum.terminals {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {V D} (H : Minimum (finalRows c) V D) (i : Wire) :
    load D (fun z => hit z (leaf i)) = 1 := by
  have h := H.budget (fun z => hit z (leaf i))
  rw [slot_leaf,wires,count_one (List.nodup_finRange 23) (List.mem_finRange i)] at h
  exact Nat.le_antisymm h (touched hc v H.law i)

theorem load_sum {α : Type} (D : Diagram) (l : List α) (w : α → Site → Nat) :
    load D (fun z => (l.map (fun i => w i z)).sum) = (l.map (fun i => load D (w i))).sum := by
  have add (u v : Site → Nat) : load D (fun z => u z + v z) = load D u + load D v := by
    induction D with
    | nil => rfl
    | cons e l ih => cases e; simp only [load_cons,ih]; omega
  induction l with
  | nil => simp [load,sum_zero]
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [add,ih]

def nodes (V : List Nat) := V.map Site.node ++ wires.map Site.leaf
theorem sum_const {α : Type} (l : List α) (k : Nat) :
    (l.map fun _ => k).sum = k * l.length := by
  induction l <;> simp [ *,Nat.mul_succ,Nat.add_comm]

theorem Minimum.handshake {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {V D} (H : Minimum (finalRows c) V D) : 2 * D.length = 3 * V.length + 23 := by
  have total : load D (fun _ => 1) = 2 * D.length := by
    unfold load; exact sum_const _ 2
  have hh := H.budget (fun _ => 1)
  rw [total,slots,sum_const,sum_const,wires,List.length_finRange] at hh
  have low : load D (fun z => (nodes V).count z) ≤ load D (fun _ => 1) := by
    have each (z) : (nodes V).count z ≤ 1 := by
      rw [← sum_hit,nodes,List.map_append,List.sum_append,List.map_map,List.map_map]
      cases z with
      | node w =>
        have a (i : Wire) : hit (leaf i) (node w) = 0 := rfl
        have b (u : Nat) : hit (node u) (node w) = hit u w := by simp [hit]
        simp only [Function.comp_def,a,b,sum_zero,sum_hit,H.nd.count]
        split <;> decide
      | leaf i =>
        have a (u : Nat) : hit (node u) (leaf i) = 0 := rfl
        have b (j : Wire) : hit (leaf j) (leaf i) = hit j i := by simp [hit]
        simp only [Function.comp_def,a,b,sum_zero,sum_hit,wires,
          count_one (List.nodup_finRange 23) (List.mem_finRange i)]
        decide
    suffices ∀ L, load L (fun z => (nodes V).count z) ≤ load L (fun _ => 1) from this _
    intro L
    induction L with
    | nil => exact Nat.le_refl _
    | cons e L ih => exact Nat.add_le_add (Nat.add_le_add (each _) (each _)) ih
  have hit_eq (z : Site) : (nodes V).count z = ((nodes V).map (fun x => hit z x)).sum := by
    rw [← sum_hit]
    congr 1
    apply List.map_congr_left; intro x _
    simp [hit,eq_comm]
  have all (u) (hu : u ∈ V) : load D (fun z => hit z (node u)) = 3 := by
    rw [H.cubic,count_one H.nd hu]
  rw [total] at low
  simp only [hit_eq] at low
  rw [load_sum,nodes,List.map_append,List.sum_append,List.map_map,List.map_map] at low
  simp only [Function.comp_def,H.terminals hc v] at low
  rw [List.map_congr_left all,sum_const,sum_const,wires,List.length_finRange] at low
  omega

def bare (D : Diagram) : Net := D.map fun e => ⟨e.a,[],e.b⟩

theorem bare_cost (D : Diagram) (f : Paint) : cap (bare D) f = cost (trace D) f := by
  simp [bare,cap,trace,cost,Function.comp_def,trail]

theorem bare_degree (D : Diagram) (x : Site) :
    deg (bare D) x = load D (fun z => hit z x) := by
  simp [bare,deg,load,Function.comp_def]

@[simp] theorem bare_labels (D : Diagram) : labels (bare D) = [] := by
  induction D <;> simp_all [labels,bare]

/-- Repainting external leaves alone uses at most one bond per changed terminal. -/
theorem leaf_budget {r V D} (H : Realizes r V D) (f : Paint) :
    let g : Paint := fun z => match z with
      | node u => f (node u)
      | leaf _ => false
    cost (trace D) g ≤ cost (trace D) f + subsetCard (out f) := by
  intro g
  let w : Site → Nat
    | leaf i => if out f i then 1 else 0
    | node _ => 0
  have one (z : Site) : delta (g z) (f z) = w z := by
    cases z with
    | node u => simp [g,delta,w]
    | leaf i => cases he : f (leaf i) <;> simp [w,delta,out,g,he]
  have cmp (E : Diagram) : cost (trace E) g ≤ cost (trace E) f + load E w := by
    induction E with
    | nil => exact Nat.le_refl _
    | cons e E ih =>
      have he := (show ∀ a b c d : Bool, delta a b ≤ delta c d + (delta a c + delta b d)
        by decide) (g e.a) (g e.b) (f e.a) (f e.b)
      rw [one,one] at he
      change delta (g e.a) (g e.b) + cost (trace E) g ≤
        delta (f e.a) (f e.b) + cost (trace E) f + (w e.a + w e.b + load E w)
      omega
  have hs : slots V wires w = subsetCard (out f) := by
    simp only [slots,w,sum_zero,Nat.mul_zero,Nat.zero_add,subsetCard,sum_filter]
  rw [← hs]
  exact Nat.le_trans (cmp _) (Nat.add_le_add_left (H.budget w) _)

theorem Minimum.live {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {V D} (H : Minimum (finalRows c) V D) :
    ∃ n, Live n V (bare D) := by
  have hs := H.handshake hc v
  refine ⟨(V.length+23)/2, H.nd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bare_labels,List.length_nil]; omega
  · intro u; rw [bare_degree,H.cubic]
  · intro i; rw [occ,bare_degree,H.terminals hc v,bare_labels]; rfl
  · intro f; rw [bare_cost]; exact needs hc v H.law f
  · intro f hz b hb u hu
    rw [bare_cost] at hz
    let g := fun z => f z ^^ b
    have he : cost (trace D) g = cost (trace D) f := by
      unfold cost
      congr 1
      apply List.map_congr_left
      intro e _
      exact (show ∀ i j k : Bool, delta (i ^^ k) (j ^^ k) = delta i j by decide) _ _ _
    have h := H.replace g (fun i => by change (out f i ^^ b) = false; rw [hb,Bool.xor_self])
      (by omega)
    rw [← xor_zero]
    apply Bool.eq_false_iff.mpr
    intro hit
    have ht : 0 < selected V g := List.length_pos_of_mem (List.mem_filter.mpr ⟨hu,hit⟩)
    omega

/-- Transfer to the suppressed graph, including the number of marked vertices.
A prefix of zero on the frontier gives exactly the internal terminal region. -/
theorem Minimum.region {r V D W E} (H : Minimum r V D) (proj : Projects V (bare D) W E)
    (f : Paint) (small : cap E f + subsetCard (out f) ≤ 4) :
    volume W E f ≤ cap E f + subsetCard (out f) - 2 := by
  obtain ⟨g,outg,cg,vol⟩ := proj f
  rw [bare_cost] at cg
  have hh := leaf_budget H.toRealizes g
  dsimp only at hh
  rw [outg,cg] at hh
  let z : Paint := fun x => match x with
    | node u => g (node u)
    | leaf _ => false
  have cut : cost (trace D) z ≤ cap E f + subsetCard (out f) := hh
  have h := H.replace z (fun _ => rfl) (by omega)
  have eq : volume V (bare D) g = selected V z := by simp [volume,selected,z]
  omega

end Golay.Tensor
