import Proof.GolayCircuitCuts

/-! EXP-082. Build an open trivalent graph along the actual gate sequence.
The first endpoint on a wire is already suppressed. On subsequent uses a new
vertex takes the old leaf's place, with a fresh temporal bond to the output. -/
namespace Golay.Cut

inductive Site where
  | leaf (q : Wire)
  | node (i : Nat)
  deriving DecidableEq
open Site

abbrev Paint := Site → Bool
def out (f : Paint) : Bits := fun q => f (leaf q)
abbrev Raw := List (Site × Site)

def weight (E : Raw) (a : Site → Nat) : Nat :=
  (E.map fun e => a e.1 + a e.2).sum

def cost (E : Raw) (f : Paint) : Nat :=
  (E.map fun e => delta (f e.1) (f e.2)).sum

def Rooted (E : Raw) (V : List Nat) : Prop :=
  ∀ f : Paint, cost E f = 0 → ∀ b, (∀ i, out f i = b) → ∀ v ∈ V, f (node v) = b

def slots (V : List Nat) (T : List Wire) (a : Site → Nat) : Nat :=
  3 * (V.map (fun v => a (node v))).sum + (T.map (fun q => a (leaf q))).sum

def liftAt (q : Wire) (v : Nat) (z : Site) := if z = leaf q then node v else z

theorem sum_remove {α : Type} [DecidableEq α] {l : List α} {x : α} (h : x ∈ l) (a : α → Nat) :
    (l.map a).sum = a x + ((l.erase x).map a).sum := by
  induction l with
  | nil => cases h
  | cons u l ih =>
    by_cases he : u = x
    · subst u; simp
    · have ht := (List.mem_cons.mp h).resolve_left (Ne.symm he)
      rw [List.erase_cons, ite_eq_right (by simpa using he)]
      simp only [List.map_cons, List.sum_cons]
      have := ih ht
      omega

theorem fresh (V : List Nat) : V.sum + 1 ∉ V := by
  intro h
  have := sum_remove h (fun x => x)
  simp at this; omega

theorem delta_eq {a b : Bool} (h : delta a b = 0) : a = b := by
  by_cases he : a = b
  · exact he
  · simp [delta, he] at h

/-- Expose one socket. The extra term on the left counts the pending gate bond. -/
theorem expose (E : Raw) (V : List Nat) (T : List Wire) (q : Wire)
    (rv : V.Nodup) (rt : T.Nodup) (root : Rooted E V)
    (x : (Site → Nat) → Nat) (bal : ∀ a, weight E a + x a = slots V T a)
    (stable : ∀ a, x (a ∘ liftAt q V.sum.succ) = x a) :
    ∃ (D : Raw) (W : List Nat) (S : List Wire) (p : Site),
      W.Nodup ∧ S.Nodup ∧ Rooted D W ∧ W.length + S.length = V.length + T.length + 1 ∧
      (∀ a : Site → Nat, weight D a + a p + x a = slots W S a) ∧
      p = (if q ∈ T then node V.sum.succ else leaf q) ∧
      (∀ f : Paint, ∃ g : Paint,
        out g = put (out f) q (f p) ∧ cost D f = cost E g + delta (f p) (out f q) ∧
        ∀ u, g (node u) = f (node u)) := by
  let v := V.sum.succ
  let r := liftAt q v
  let F := E.map fun e => (r e.1, r e.2)
  have hw (a : Site → Nat) : weight F a = weight E (a ∘ r) := by
    simp [weight,F,Function.comp_def]
  have hc (f : Paint) : cost F f = cost E (f ∘ r) := by
    simp [cost,F,Function.comp_def]
  have hs (a : Site → Nat) (L : List Wire) (h : q ∉ L) :
      slots V L (a ∘ r) = slots V L a := by
    have eq : L.map (fun i => (a ∘ r) (leaf i)) = L.map (fun i => a (leaf i)) := by
      apply List.map_congr_left
      intro i hi
      have hn : i ≠ q := fun e => h (e ▸ hi)
      simp [r,liftAt,hn]
    unfold slots; rw [eq]
    simp [r,liftAt]
  by_cases h : q ∈ T
  · refine ⟨(node v, leaf q)::F, v::V, T, node v, List.nodup_cons.mpr ⟨fresh _,rv⟩,
      rt, ?_, by simp [Nat.add_right_comm], ?_, by simp [h,v], ?_⟩
    · intro f hf b hb w hw'
      change delta (f (node v)) (f (leaf q)) + cost F f = 0 at hf
      have hp := (delta_eq (show delta (f (node v)) (f (leaf q)) = 0 by omega)).trans (hb q)
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact hp
      · have he : cost E (f ∘ r) = 0 := by rw [← hc]; omega
        have hb' : ∀ i, out (f ∘ r) i = b := by
          intro i
          by_cases eq : i = q
          · subst i; simpa [out,r,liftAt] using hp
          · simpa [out,r,liftAt,eq] using hb i
        simpa [r,liftAt] using root _ he b hb' w hw'
    · intro a
      have hh := hs a (T.erase q) (not_mem_erase_self_of_nodup rt)
      change a (node v) + a (leaf q) + weight F a + a (node v) + x a = slots (v::V) T a
      have ba := bal (a ∘ r)
      have bst : x (a ∘ r) = x a := stable a
      rw [hw]
      unfold slots at hh ba ⊢
      rw [sum_remove h (fun i => (a ∘ r) (leaf i))] at ba
      rw [sum_remove h (fun i => a (leaf i))]
      have e : (a ∘ r) (leaf q) = a (node v) := by simp [r,liftAt]
      rw [e] at ba
      simp only [List.map_cons,List.sum_cons]
      omega
    · intro f
      refine ⟨f ∘ r, ?_, ?_, by intro u; simp [r,liftAt]⟩
      · funext i; by_cases he : i = q <;> simp [out,r,liftAt,put,he]
      · change delta (f (node v)) (out f q) + cost F f = _
        rw [hc,Nat.add_comm]
  · -- When q is new, r acts on no endpoint. This absence follows from degree balance.
    refine ⟨E, V, q::T, leaf q, rv, List.nodup_cons.mpr ⟨h,rt⟩,
      root, by simp [Nat.add_assoc], ?_, by simp [h], ?_⟩
    · intro a
      have ba := bal a
      unfold slots at ba ⊢
      simp only [List.map_cons,List.sum_cons]
      omega
    · intro f; refine ⟨f, ?_, ?_, fun _ => rfl⟩
      · funext i; by_cases he : i = q <;> simp [out,put,he]
      · simp [delta,out]

/-- In a circuit prefix, V contains internal vertices and T the touched
wires. Testing balance on individual sites recovers all vertex degrees. -/
structure Frame (L : List Pa) (G : Nat) where
  E : Raw
  V : List Nat
  T : List Wire
  rv : V.Nodup
  rt : T.Nodup
  root : Rooted E V
  size : V.length + T.length = 2 * G
  bal : ∀ a, weight E a = slots V T a
  cut : ∀ f, Limited L (out f) (cost E f)

def run (L : List Pa) (o : AtomicOp) := L.map (fun p => applyAtomicP p o)
def price : AtomicOp → Nat
  | .loc _ => 0
  | .cx _ => 1

theorem extend {L : List Pa} {G : Nat} (H : Frame L G) (o : AtomicOp) (ho : Legal o) :
    Nonempty (Frame (run L o) (G + price o)) := by
  cases o with
  | loc u =>
    exact ⟨⟨H.E,H.V,H.T,H.rv,H.rt,H.root,H.size,H.bal,fun f => step (H.cut f) (.loc u)⟩⟩
  | cx e =>
    obtain ⟨i,j⟩ := e
    change i ≠ j at ho
    obtain ⟨D,W,S,p,dw,ds,rd,sz,bal,hp,ext⟩ :=
      expose H.E H.V H.T i H.rv H.rt H.root (fun _ => 0) H.bal (fun _ => rfl)
    have hs : ∀ a : Site → Nat, (a ∘ liftAt j W.sum.succ) p = a p := by
      intro a
      have hn : p ≠ leaf j := by rw [hp]; split <;> simp [ho]
      simp [liftAt,hn]
    obtain ⟨F,U,R,q,du,dr,rf,sz',bal',_,ext'⟩ :=
      expose D W S j dw ds rd (fun a => a p) bal hs
    refine ⟨⟨(p,q)::F,U,R,du,dr,?_,?_,?_,?_⟩⟩
    · intro f hf
      change delta (f p) (f q) + cost F f = 0 at hf
      exact rf f (by omega)
    · have := H.size; simp only [price]; omega
    · intro a; change a p + a q + weight F a = _
      have := bal' a; omega
    · intro f
      obtain ⟨g,eg,cg,ng⟩ := ext' f
      obtain ⟨z,ez,cz,_⟩ := ext g
      have hgp : g p = f p := by
        rw [hp]; split
        · exact ng _
        · change out g i = out f i
          rw [eg]; simp [put,ho]
      rw [hgp] at ez cz
      have hi : out g i = out f i := by rw [eg]; simp [put,ho]
      rw [hi] at cz
      have ci : out z i = f p := by rw [ez]; simp [put]
      have cj : out z j = f q := by rw [ez,eg]; simp [put,Ne.symm ho]
      have h := step (H.cut z) (.cx (i,j))
      have he : opCutCost (out z) (.cx (i,j)) = delta (f p) (f q) := by
        simp only [opCutCost,ci,cj]
        cases f p <;> cases f q <;> rfl
      rw [he] at h
      have h1 := move h i (out f i)
      have h2 := move h1 j (out f j)
      have hj : put (out z) i (out f i) j = f q := by simp [put,Ne.symm ho,cj]
      have eout : put (put (out z) i (out f i)) j (out f j) = out f := by
        funext k
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [ez,eg,put,hki,hkj,ho]
      have ecost : cost ((p,q)::F) f =
          cost H.E z + delta (f p) (f q) + delta (f p) (out f i) + delta (f q) (out f j) := by
        change delta (f p) (f q) + cost F f = _
        omega
      rw [eout,hj,ci,← ecost] at h2
      exact h2

theorem build (ops : List AtomicOp) (h : ∀ o ∈ ops, Legal o) :
    Nonempty (Frame (outputList ops) (ops.map price).sum) := by
  have aux (xs : List AtomicOp) (hx : ∀ o ∈ xs, Legal o) (L : List Pa) (n : Nat)
      (H : Frame L n) : Nonempty (Frame (L.map fun p => xs.foldl applyAtomicP p)
        (n + (xs.map price).sum)) := by
    induction xs generalizing L n with
    | nil => simpa using (show Nonempty (Frame L n) from ⟨H⟩)
    | cons a xs ih =>
      obtain ⟨D⟩ := extend H a (hx a List.mem_cons_self)
      have hh := ih (fun x h => hx _ (List.mem_cons_of_mem _ h)) _ _ D
      simpa only [run,List.map_map,List.foldl_cons,Function.comp_def,
        List.map_cons,List.sum_cons,Nat.add_assoc] using hh
  have init : Frame (pool wires) 0 :=
    ⟨[],[],[],.nil,.nil,(by intro f hf b hb v hv; cases hv),rfl,fun _ => rfl,fun f => start _⟩
  simpa only [Nat.zero_add,outputList] using aux ops h _ _ init

theorem prices (c : Circuit) : ((flattenCircuit c).map price).sum = totalCNOTs c := by
  have loc (s : List Local) : ((s.map AtomicOp.loc).map price).sum = 0 := by
    induction s <;> simp_all [price]
  have cx (s : List Pair) : ((s.map AtomicOp.cx).map price).sum = s.length := by
    induction s <;> simp_all [price,Nat.add_comm]
  unfold flattenCircuit totalCNOTs
  rw [List.map_append,List.sum_append,loc,Nat.zero_add]
  induction c.layers with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,flattenLayer,List.map_append,
        List.sum_append,loc,cx,Nat.add_zero,List.map_cons,List.sum_cons]

def hit {α : Type} [DecidableEq α] (a b : α) : Nat := if a = b then 1 else 0

theorem sum_hit {α : Type} [DecidableEq α] (x : α) (l : List α) :
    (l.map (fun y => hit y x)).sum = l.count x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    simp [hit,Nat.add_comm]

theorem count_one {α : Type} [DecidableEq α] {x : α} {l : List α}
    (hd : l.Nodup) (h : x ∈ l) : l.count x = 1 := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp h with rfl | h
    · rw [List.count_cons_self,List.count_eq_zero.mpr hn]
    · rw [List.count_cons_of_ne (show y ≠ x from fun he => hn (he.symm ▸ h)), ih hl h]

theorem sum_zero {α : Type} (l : List α) : (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l <;> simp_all

theorem slot_leaf (V : List Nat) (T : List Wire) (q : Wire) :
    slots V T (fun z => hit z (leaf q)) = T.count q := by
  unfold slots
  have a (v : Nat) : hit (node v) (leaf q) = 0 := rfl
  have b (i : Wire) : hit (leaf i) (leaf q) = hit i q := by simp [hit]
  simp only [a,b,sum_zero,sum_hit,Nat.mul_zero,Nat.zero_add]

theorem slot_node (V : List Nat) (T : List Wire) (v : Nat) :
    slots V T (fun z => hit z (node v)) = 3 * V.count v := by
  unfold slots
  have a (i : Nat) : hit (node i) (node v) = hit i v := by simp [hit]
  have b (q : Wire) : hit (leaf q) (node v) = 0 := rfl
  simp only [a,b,sum_zero,sum_hit,Nat.add_zero]

theorem frame_needs {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    (H : Frame (outputList (flattenCircuit c)) (totalCNOTs c)) (f : Paint) :
    Needs (out f) (cost H.E f) := by
  apply demand c hc v _ _ (H.cut f)
  have eq : cost H.E (fun x => !f x) = cost H.E f := by
    unfold cost
    congr 1
    apply List.map_congr_left
    intro e _
    change delta (!f e.1) (!f e.2) = _
    cases f e.1 <;> cases f e.2 <;> rfl
  rw [← eq]
  exact H.cut (fun x => !f x)

theorem complete {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    (H : Frame (outputList (flattenCircuit c)) (totalCNOTs c)) (i : Wire) :
    i ∈ H.T := by
  by_cases hi : i ∈ H.T
  · exact hi
  let f : Paint := fun x => decide (x = leaf i)
  have z : weight H.E (fun x => hit x (leaf i)) = 0 := by
    rw [H.bal,slot_leaf,List.count_eq_zero.mpr hi]
  have aux (E : Raw) : weight E (fun x => hit x (leaf i)) = 0 → cost E f = 0 := by
    induction E with
    | nil => intros; rfl
    | cons e E ih =>
      simp only [weight,cost,List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at *
      intro h
      have hx : e.1 ≠ leaf i := by intro he; simpa [he,hit] using h.1.1
      have hy : e.2 ≠ leaf i := by intro he; simpa [he,hit] using h.1.2
      exact ⟨by simp [delta,f,hx,hy],ih h.2⟩
  have hf := (frame_needs hc v H f).1
  rw [aux H.E z] at hf
  obtain ⟨b,hb⟩ := card_extreme _ hf
  have bi := hb i
  simp [out,f] at bi
  have ha := hb 0
  have hd := hb 1
  rw [bi] at ha hd
  simp [out,f] at ha hd
  exact False.elim ((by decide : (0 : Wire) ≠ 1) (ha.trans hd.symm))

theorem length_all (T : List Wire) (nd : T.Nodup) (h : ∀ i, i ∈ T) : T.length = 23 := by
  have a := nodup_subset_len_le nd (N := wires) (fun i _ => List.mem_finRange i)
  have b := nodup_subset_len_le (List.nodup_finRange 23) (N := T) (fun i _ => h i)
  simp only [wires,List.length_finRange] at a b
  omega

end Golay.Cut
