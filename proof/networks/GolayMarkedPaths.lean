import Proof.GolayCircuitGraph

/-! EXP-082. Suppress an output and its trivalent neighbour, recording the
output label on the resulting path. Endpoint incidences have multiplicity,
including both ends of a loop. -/
namespace Golay.Cut
open Site

structure Link where
  a : Site
  m : List Wire
  b : Site

abbrev Net := List Link

def trail (f : Paint) (a : Site) : List Wire → Site → Nat
  | [], b => delta (f a) (f b)
  | q::s, b => delta (f a) (out f q) + trail f (leaf q) s b

def cap (E : Net) (f : Paint) : Nat :=
  (E.map fun e => trail f e.a e.m e.b).sum
def deg (E : Net) (x : Site) : Nat :=
  (E.map fun e => hit e.a x + hit e.b x).sum
def labels (E : Net) : List Wire := E.flatMap Link.m
def occ (E : Net) (q : Wire) := deg E (leaf q) + (labels E).count q

@[simp] theorem cap_cons (a b : Site) (m : List Wire) (R : Net) (f : Paint) :
    cap (⟨a,m,b⟩::R) f = trail f a m b + cap R f := rfl
@[simp] theorem deg_cons (a b : Site) (m : List Wire) (R : Net) (x : Site) :
    deg (⟨a,m,b⟩::R) x = hit a x + hit b x + deg R x := rfl
@[simp] theorem labels_cons (a b : Site) (m : List Wire) (R : Net) :
    labels (⟨a,m,b⟩::R) = m ++ labels R := rfl
@[simp] theorem hit_refl {α : Type} [DecidableEq α] (x : α) : hit x x = 1 := by simp [hit]

theorem trail_join (f : Paint) (a b : Site) (s t : List Wire) (q : Wire) :
    trail f a (s ++ q::t) b = trail f a s (leaf q) + trail f (leaf q) t b := by
  induction s generalizing a with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,trail,ih,Nat.add_assoc]

theorem delta_symm (x y : Bool) : delta x y = delta y x := by cases x <;> cases y <;> rfl

theorem trail_rev (f : Paint) (a b : Site) (s : List Wire) :
    trail f b s.reverse a = trail f a s b := by
  induction s generalizing a with
  | nil => exact delta_symm _ _
  | cons i l ih =>
    rw [List.reverse_cons,trail_join,ih]
    simp only [trail,out]
    rw [delta_symm (f (leaf i)) (f a), Nat.add_comm]

/-- Each output occurs once, either at a leaf or inside a path. The cut
inequalities and the condition excluding components without outputs apply
to every coloring at each stage of suppression. -/
structure Live (G : Nat) (V : List Nat) (E : Net) : Prop where
  nd : V.Nodup
  size : V.length + (labels E).length + 23 = 2*G
  internal : ∀ v, deg E (node v) = 3 * V.count v
  once : ∀ q, occ E q = 1
  demand : ∀ f, Needs (out f) (cap E f)
  root : ∀ f, cap E f = 0 → ∀ b, (∀ i, out f i = b) → ∀ v ∈ V, f (node v) = b

theorem open_graph (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c)) :
    ∃ V E, Live (totalCNOTs c) V E := by
  have hh := build _ (legal c hc)
  rw [prices] at hh
  obtain ⟨H⟩ := hh
  let E : Net := H.E.map fun e => ⟨e.1, [], e.2⟩
  have lab : labels E = [] := by
    unfold E labels
    induction H.E <;> simp_all only [List.map_cons,List.flatMap_cons,List.nil_append,
      List.map_nil,List.flatMap_nil]
  have co (f : Paint) : cap E f = cost H.E f := by simp [E,cap,cost,Function.comp_def,trail]
  have de (x : Site) : deg E x = slots H.V H.T (fun z => hit z x) := by
    rw [← H.bal]; simp [E,deg,weight,Function.comp_def]
  refine ⟨H.V,E,H.rv,?_,?_,?_,?_,?_⟩
  · have hs := H.size
    rw [length_all _ H.rt (complete hc v H)] at hs
    simpa [lab] using hs
  · intro u; rw [de,slot_node]
  · intro q; rw [occ,de,slot_leaf,lab,count_one H.rt (complete hc v H q)]; rfl
  · intro f; rw [co]; exact frame_needs hc v H f
  · intro f; rw [co]; exact H.root f

structure Same (D E : Net) : Prop where
  degree : ∀ x, deg D x = deg E x
  marks : ∀ q, (labels D).count q = (labels E).count q
  len : (labels D).length = (labels E).length
  capacity : ∀ f, cap D f = cap E f

theorem Same.refl (E : Net) : Same E E :=
  ⟨fun _ => rfl,fun _ => rfl,rfl,fun _ => rfl⟩

theorem Same.cons {D E : Net} (e : Link) (h : Same D E) : Same (e::D) (e::E) := by
  cases e
  constructor <;> intros <;> simp [List.count_append,h.degree,h.marks,h.len,h.capacity]

theorem Live.change {G V E D} (h : Live G V E) (e : Same D E) : Live G V D := by
  refine ⟨h.nd,by rw [e.len,h.size],?_,?_,?_,?_⟩
  · intro x; rw [e.degree,h.internal]
  · intro q; rw [occ,e.degree,e.marks]; exact h.once q
  · intro f; rw [e.capacity]; exact h.demand f
  · intro f; rw [e.capacity]; exact h.root f

theorem pull (E : Net) (x : Site) (h : 0 < deg E x) :
    ∃ m b R, Same (⟨x,m,b⟩::R) E := by
  induction E with
  | nil => cases h
  | cons e E ih =>
    cases e with
    | mk a l b =>
      by_cases ha : a = x
      · subst a; exact ⟨l,b,E,Same.refl _⟩
      by_cases hb : b = x
      · subst b
        refine ⟨l.reverse,a,E,?_⟩
        constructor <;> intros <;> simp [trail_rev,List.count_append,Nat.add_comm]
      rw [deg_cons,hit,hit,ite_eq_right ha,ite_eq_right hb] at h
      obtain ⟨m,y,R,e⟩ := ih (by omega)
      refine ⟨m,y,⟨a,l,b⟩::R,?_⟩
      have he := e.cons ⟨a,l,b⟩
      constructor
      · intro z; rw [← he.degree]; simp only [deg_cons]; omega
      · intro q; rw [← he.marks]; simp only [labels_cons,List.count_append]; omega
      · rw [← he.len]; simp only [labels_cons,List.length_append]; omega
      · intro f; rw [← he.capacity]; simp only [cap_cons]; omega

theorem dark_trail (f : Paint) (a b : Site) (m : List Wire)
    (ha : f a = false) (hb : f b = false) (hm : ∀ i ∈ m, out f i = false) :
    trail f a m b = 0 := by
  induction m generalizing a with
  | nil => simp [trail,ha,hb,delta]
  | cons q m ih =>
    have hq := hm q List.mem_cons_self
    rw [trail,ih (leaf q) hq (fun i hi => hm i (List.mem_cons_of_mem _ hi)),ha,hq]
    rfl

theorem dark (E : Net) (f : Paint) (hd : ∀ x, f x = true → deg E x = 0)
    (ht : ∀ i, out f i = true → (labels E).count i = 0) : cap E f = 0 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    cases e with
    | mk a m b =>
      have ha : f a = false := by
        apply Bool.eq_false_iff.mpr; intro h; have := hd a h; simp at this
      have hb : f b = false := by
        apply Bool.eq_false_iff.mpr; intro h; have := hd b h; simp at this
      have hm (i : Wire) (hi : i ∈ m) : out f i = false := by
        apply Bool.eq_false_iff.mpr; intro h
        have := ht i h; rw [labels_cons,List.count_append] at this
        have := List.count_pos_iff.mpr hi; omega
      rw [cap_cons,dark_trail f a b m ha hb hm,Nat.zero_add]
      apply ih
      · intro x hx; have := hd x hx; rw [deg_cons] at this; omega
      · intro i hi; have := ht i hi; rw [labels_cons,List.count_append] at this; omega

def select (s : List Wire) : Paint
  | .leaf q => decide (q ∈ s)
  | .node _ => false

theorem nd_of_counts {α : Type} [DecidableEq α] (l : List α) (h : ∀ i, l.count i ≤ 1) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    apply List.nodup_cons.mpr
    constructor
    · have := h a; rw [List.count_cons_self] at this
      exact List.count_eq_zero.mp (by omega)
    · apply ih
      intro i
      have := h i; rw [List.count_cons] at this; omega

theorem select_size (s : List Wire) (h : ∀ q, s.count q ≤ 1) :
    subsetCard (out (select s)) = s.length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist
    (List.nodup_finRange 23)) (nd_of_counts s h)).mpr
  intro q
  simp [out,select,List.mem_finRange]

theorem select_dark (s : List Wire) (E : Net) (h : ∀ i, s.count i + occ E i ≤ 1) :
    cap E (select s) = 0 := by
  have he (q : Wire) (hq : q ∈ s) : deg E (leaf q) + (labels E).count q = 0 := by
    have := List.count_pos_iff.mpr hq
    have := h q
    unfold occ at *
    omega
  apply dark
  · intro x hx
    cases x with
    | leaf q => have := he q (of_decide_eq_true hx); omega
    | node _ => cases hx
  · intro i hi; have := he i (of_decide_eq_true hi); omega

theorem short_trail (s : List Wire) (a b : Site) (m : List Wire)
    (h : ∀ i ∈ s, hit a (leaf i) + hit b (leaf i) + m.count i = 0)
    (q : Wire) (hq : q ∈ s) :
    trail (select s) (leaf q) m b = 1 := by
  have hb : select s b = false := by
    cases b with
    | node _ => rfl
    | leaf j =>
      have hn : j ∉ s := by intro hj; have := h j hj; simp at this
      simp [select,hn]
  have hm (i : Wire) (hi : i ∈ m) : out (select s) i = false := by
    have hn : i ∉ s := by
      intro hj
      have := h i hj; have := List.count_pos_iff.mpr hi; omega
    simp [out,select,hn]
  cases m with
  | nil => rw [trail,hb]; simp [delta,select,hq]
  | cons i t =>
    have hi := hm i List.mem_cons_self
    rw [trail, dark_trail _ (leaf i) _ _ hi hb (fun j hj => hm j (List.mem_cons_of_mem _ hj)),hi]
    simp [select,hq,delta]

theorem split_occ (a b : Site) (m : List Wire) (R : Net) (i : Wire) :
    occ (⟨a,m,b⟩::R) i = hit a (leaf i) + hit b (leaf i) + m.count i + occ R i := by
  simp only [occ,deg_cons,labels_cons,List.count_append]; omega

theorem leaf_hit (q i : Wire) (s : List Wire) :
    (q::s).count i = hit (leaf q) (leaf i) + s.count i := by
  simp [List.count_cons,hit,Nat.add_comm]

theorem isolated {G V} {a b : Site} {s m : List Wire} {R : Net}
    (h : Live G V (⟨a,s ++ m,b⟩::R)) :
    (∀ i, s.count i ≤ 1) ∧ cap R (select s) = 0 ∧
    (∀ i ∈ s, hit a (leaf i) + hit b (leaf i) + m.count i = 0) := by
  have hh (i : Wire) := h.once i
  simp only [split_occ,List.count_append] at hh
  exact ⟨fun i => by have := hh i; omega, select_dark _ _ (fun i => by have := hh i; omega),
    fun i hi => by have := hh i; have := List.count_pos_iff.mpr hi; omega⟩

/-- Three consecutive labels would fit behind only two bonds. -/
theorem short_edge {G V} {a b : Site} {m : List Wire} {R : Net}
    (h : Live G V (⟨a,m,b⟩::R)) : m.length ≤ 2 := by
  match m with
  | [] | [_] | [_,_] => simp
  | i::j::k::t =>
    let s := [i,j,k]
    obtain ⟨hc,hd,ht⟩ := isolated (s := s) (m := t) h
    have ha : select s a = false := by
      cases a with
      | node _ => rfl
      | leaf q =>
        have hn : q ∉ s := by intro hq; have := ht q hq; simp at this
        simp [select,hn]
    have he := (h.demand (select s)).1
    rw [select_size s hc,cap_cons,hd,trail,trail,trail,short_trail _ _ _ _ ht k (by simp [s]),ha] at he
    have e1 : out (select s) i = true := by simp [out,select,s]
    have e2 : out (select s) j = true := by simp [out,select,s]
    have e3 : out (select s) k = true := by simp [out,select,s]
    change exactSizeFloor 3 ≤ delta false (out (select s) i) +
      (delta (out (select s) i) (out (select s) j) +
      (delta (out (select s) j) (out (select s) k) + 1)) + 0 at he
    rw [e1,e2,e3] at he
    exact False.elim ((by decide : ¬ exactSizeFloor 3 ≤ delta false true +
      (delta true true + (delta true true + 1)) + 0) he)

theorem bare_leaf {G V} {q : Wire} {b : Site} {m : List Wire} {R : Net}
    (h : Live G V (⟨leaf q,m,b⟩::R)) : m = [] ∧ ∃ v, b = node v := by
  cases m with
  | cons j t =>
    let s := [q,j]
    have hh (i : Wire) : s.count i + hit b (leaf i) + t.count i + occ R i = 1 := by
      have := h.once i
      simp only [s,split_occ,leaf_hit,List.count_nil] at *
      omega
    have hc := select_size s (fun i => by have := hh i; omega)
    have hd := select_dark s R (fun i => by have := hh i; omega)
    have ht : ∀ i ∈ s, hit (node 0) (leaf i) + hit b (leaf i) + t.count i = 0 := by
      intro i hi
      have := hh i; have := List.count_pos_iff.mpr hi
      have : hit (node 0) (leaf i) = 0 := rfl
      omega
    have he := (h.demand (select s)).1
    rw [hc,cap_cons,hd,trail,short_trail _ _ _ _ ht j (by simp [s])] at he
    have e1 : select s (leaf q) = true := by simp [select,s]
    have e2 : out (select s) j = true := by simp [out,select,s]
    rw [e1,e2] at he
    exact False.elim ((by decide : ¬ exactSizeFloor 2 ≤ delta true true + 1 + 0) he)
  | nil =>
    refine ⟨rfl,?_⟩
    cases b with
    | node v => exact ⟨v,rfl⟩
    | leaf j =>
      let s := [q,j]
      have hh (i : Wire) : s.count i + occ R i ≤ 1 := by
        have := h.once i; simp only [s,split_occ,leaf_hit,List.count_nil] at *
        omega
      have he := (h.demand (select s)).1
      rw [select_size s (fun i => by have := hh i; omega),cap_cons,select_dark s R hh,trail] at he
      have e1 : select s (leaf q) = true := by simp [select,s]
      have e2 : select s (leaf j) = true := by simp [select,s]
      rw [e1,e2] at he
      exact False.elim ((by decide : ¬ exactSizeFloor 2 ≤ delta true true + 0) he)

theorem no_loop {G V} {v : Nat} {q : Wire} {m : List Wire} {R : Net}
    (h : Live G V (⟨leaf q,[],node v⟩::⟨node v,m,node v⟩::R)) : False := by
  have hh (i : Wire) : (q::m).count i + occ R i ≤ 1 := by
    have := h.once i
    simp only [split_occ,leaf_hit,List.count_nil] at *
    omega
  have hv : deg R (node v) = 0 := by
    have hz := h.internal v
    simp only [deg_cons,hit_refl,h.nd.count] at hz
    split at hz <;> omega
  have hm : m.length ≤ 2 := by
    apply short_edge (R := ⟨leaf q,[],node v⟩::R) (G := G) (V := V) (a := node v) (b := node v)
    apply h.change
    constructor <;> intros <;> simp only [deg_cons,labels_cons,List.count_append,
      cap_cons,List.length_append] <;> omega
  let f : Paint := fun x => if x = node v then true else select (q::m) x
  have he : out f = out (select (q::m)) := by funext i; simp [out,f]
  have hq : f (leaf q) = true := by simp [f,select]
  have hr : cap R f = 0 := by
    have hx (i : Wire) (hi : out f i = true) : deg R (leaf i) + (labels R).count i = 0 := by
      rw [he] at hi
      have ht := List.count_pos_iff.mpr (show i ∈ q::m from of_decide_eq_true hi)
      have := hh i; unfold occ at *; omega
    apply dark
    · intro x ha
      cases x with
      | node u =>
        by_cases hu : u = v
        · subst u; exact hv
        · simp [f,hu,select] at ha
      | leaf i => have := hx i ha; omega
    · intro i hi; have := hx i hi; omega
  have ht (l : List Wire) (a : Site) (ha : f a = true) (hl : ∀ i ∈ l, i ∈ m) :
      trail f a l (node v) = 0 := by
    induction l generalizing a with
    | nil => rw [trail,ha]; simp [f,delta]
    | cons i l ih =>
      have hi : f (leaf i) = true := by simp [f,select,hl i List.mem_cons_self]
      rw [trail,ih _ hi (fun j hj => hl j (List.mem_cons_of_mem _ hj)),ha]
      simp [out,hi,delta]
  have hd := (h.demand f).1
  rw [he,select_size _ (fun i => by have := hh i; omega),cap_cons,cap_cons,hr,trail,hq,
    ht m _ (by simp [f]) (fun _ h => h)] at hd
  have hv' : f (node v) = true := by simp [f]
  rw [hv'] at hd
  have hf := entropyFloor_le_exactSizeFloor (q::m).length
  simp only [entropyFloor,List.length_cons] at hf
  simp only [List.length_cons,delta,↓reduceIte] at hd
  omega

theorem adjust (f : Paint) (v : Nat) (q : Wire) (E : Net) (hd : deg E (node v) = 0) :
    cap E (fun x => if x = node v then out f q else f x) = cap E f := by
  let g := fun x => if x = node v then out f q else f x
  have ht (a b : Site) (m : List Wire) (ha : a ≠ node v) (hb : b ≠ node v) :
      trail g a m b = trail f a m b := by
    induction m generalizing a with
    | nil => simp [trail,g,ha,hb]
    | cons i m ih => rw [trail,trail,ih _ (by simp)]; simp [g,ha,out]
  induction E with
  | nil => rfl
  | cons e E ih =>
    cases e with
    | mk a m b =>
      rw [deg_cons] at hd
      have ha : a ≠ node v := by intro eq; rw [eq,hit_refl] at hd; omega
      have hb : b ≠ node v := by intro eq; rw [eq,hit_refl] at hd; omega
      rw [cap_cons,cap_cons,ht _ _ m ha hb,ih (by omega)]

/-- Count the trivalent tensors on one side of a cut, including any
terminal neighbours already suppressed. -/
def volume (V : List Nat) (E : Net) (f : Paint) :=
  (V.filter fun v => f (node v)).length + ((labels E).filter (out f)).length

def Projects (V : List Nat) (E : Net) (W : List Nat) (D : Net) :=
  ∀ f, ∃ g, out g = out f ∧ cap E g = cap D f ∧ volume V E g = volume W D f

theorem Projects.trans {V E W D X F} (h : Projects V E W D) (k : Projects W D X F) :
    Projects V E X F := by
  intro f
  obtain ⟨g,eg,cg,vg⟩ := k f
  obtain ⟨t,et,ct,vt⟩ := h g
  exact ⟨t,et.trans eg,ct.trans cg,vt.trans vg⟩

theorem Same.projects {E D : Net} (e : Same D E) (V : List Nat) : Projects V E V D := by
  intro f
  have perm : (labels D).Perm (labels E) := List.perm_iff_count.mpr e.marks
  exact ⟨f,rfl,(e.capacity f).symm,congrArg (_ + ·) (perm.filter (out f)).length_eq.symm⟩

/-- Color the eliminated vertex like its output. The old cuts then have
exactly the new costs. The other two endpoints may coincide. -/
theorem merge_project {G V} {v : Nat} {q : Wire} {s t : List Wire} {a b : Site} {R : Net}
    (h : Live G V (⟨leaf q,[],node v⟩::⟨node v,s,a⟩::⟨node v,t,b⟩::R)) :
    v ∈ V ∧ Live G (V.erase v) (⟨a,s.reverse ++ q::t,b⟩::R) ∧
      Projects V (⟨leaf q,[],node v⟩::⟨node v,s,a⟩::⟨node v,t,b⟩::R)
        (V.erase v) (⟨a,s.reverse ++ q::t,b⟩::R) := by
  have hv := h.internal v
  simp only [deg_cons,hit_refl,h.nd.count] at hv
  have hm : v ∈ V := by by_cases hh : v ∈ V <;> simp [hh] at hv <;> first | exact hh | omega
  rw [ite_eq_left hm] at hv
  have ha : a ≠ node v := by intro eq; rw [eq,hit_refl] at hv; omega
  have hb : b ≠ node v := by intro eq; rw [eq,hit_refl] at hv; omega
  have hd : deg R (node v) = 0 := by omega
  let ch := fun (f : Paint) (x : Site) => if x = node v then out f q else f x
  have ho (f : Paint) : out (ch f) = out f := by funext i; simp [out,ch]
  have ht (f : Paint) (l : List Wire) (x y : Site) (hx : ch f x = f y)
      (u : Site) (hu : u ≠ node v) : trail (ch f) x l u = trail f y l u := by
    induction l generalizing x y with
    | nil =>
      have : ch f u = f u := by simp [ch,hu]
      rw [trail,trail,hx,this]
    | cons i l ih =>
      rw [trail,trail,hx,ho,ih (leaf i) (leaf i) (by simp [ch])]
  have hc (f : Paint) :
      cap (⟨leaf q,[],node v⟩::⟨node v,s,a⟩::⟨node v,t,b⟩::R) (ch f) =
      cap (⟨a,s.reverse ++ q::t,b⟩::R) f := by
    have eq : ch f (node v) = f (leaf q) := by simp [ch,out]
    have eq' : ch f (leaf q) = f (leaf q) := by simp [ch]
    simp only [cap_cons]
    rw [trail,eq,eq',ht f s _ _ eq a ha,ht f t _ _ eq b hb,trail_join,trail_rev,
      adjust f v q R hd]
    simp [delta,Nat.add_assoc]
  refine ⟨hm,⟨h.nd.erase _,?_,?_,?_,?_,?_⟩,?_⟩
  · have hs := h.size
    simp only [labels_cons,List.length_append,List.length_nil] at hs
    simp only [List.length_erase_of_mem hm,labels_cons,List.length_append,List.length_reverse,
      List.length_cons]
    have := List.length_pos_of_mem hm
    omega
  · intro w
    have hw := h.internal w
    simp only [deg_cons] at hw ⊢
    by_cases hne : w = v
    · subst w; rw [List.count_erase_self,count_one h.nd hm]
      simp [hit,ha,hb,hd]
    · have eq : hit (node v) (node w) = 0 := by simp [hit, Ne.symm hne]
      have eq' : hit (leaf q) (node w) = 0 := rfl
      rw [List.count_erase_of_ne hne]
      omega
  · intro i
    have hi := h.once i
    simp only [split_occ, List.count_nil,List.count_append,List.count_reverse,leaf_hit] at hi ⊢
    have : hit (node v) (leaf i) = 0 := rfl
    omega
  · intro f
    have hf := h.demand (ch f)
    rwa [hc,ho] at hf
  · intro f hf z hz w hw
    have eq := h.root (ch f) ((hc f).trans hf) z (by rw [ho]; exact hz) w (List.mem_of_mem_erase hw)
    have hn : w ≠ v := fun e => not_mem_erase_self_of_nodup h.nd (e ▸ hw)
    simpa [ch,hn] using eq

  · intro f
    refine ⟨ch f,ho _,hc _,?_⟩
    have perm := (List.perm_cons_erase hm).filter (fun w => ch f (node w))
    have eq : ((V.erase v).filter (fun w => ch f (node w))) =
        ((V.erase v).filter (fun w => f (node w))) := by
      apply List.filter_congr
      intro w hw
      have hn : w ≠ v := fun e => not_mem_erase_self_of_nodup h.nd (e ▸ hw)
      simp [ch,hn]
    rw [volume,volume,perm.length_eq,ho]
    simp only [List.filter_cons,eq,labels_cons,List.nil_append,List.filter_append,
      List.length_append,List.filter_reverse,List.length_reverse]
    have ec : ch f (node v) = out f q := by simp [ch]
    rw [ec]; cases out f q <;> simp <;> omega

theorem strip_project {G V E} (h : Live G V E) (q : Wire) (hq : 0 < deg E (leaf q)) :
    ∃ v ∈ V, ∃ D, Live G (V.erase v) D ∧ Projects V E (V.erase v) D := by
  obtain ⟨m,b,F,e⟩ := pull E _ hq
  have hh := h.change e
  obtain ⟨rfl,v,rfl⟩ := bare_leaf hh
  have hv := hh.internal v
  rw [deg_cons,hit_refl] at hv
  have he : hit (leaf q) (node v) = 0 := rfl
  obtain ⟨s,a,D,e'⟩ := pull F (node v) (by omega)
  have h1 := hh.change (e'.cons _)
  have ha : a ≠ node v := by intro eq; subst a; exact no_loop h1
  have hv' := h1.internal v
  have he' : hit a (node v) = 0 := by simp [hit,ha]
  simp only [deg_cons,hit_refl] at hv'
  obtain ⟨t,b,R,e''⟩ := pull D (node v) (by omega)
  have e2 := e'.cons (⟨leaf q,[],node v⟩)
  have e3 := (e''.cons (⟨node v,s,a⟩)).cons (⟨leaf q,[],node v⟩)
  obtain ⟨hm,h2,proj⟩ := merge_project (h1.change e3)
  exact ⟨v,hm,_,h2,(e.projects V).trans ((e2.projects V).trans ((e3.projects V).trans proj))⟩

theorem compress_project {G V E} (h : Live G V E) :
    ∃ W D, Live G W D ∧ (∀ q, deg D (leaf q) = 0) ∧ W.length + 46 = 2 * G ∧
      Projects V E W D := by
  by_cases hs : ∃ q, 0 < deg E (leaf q)
  · obtain ⟨q,hq⟩ := hs
    obtain ⟨v,hv,D,hd,pr⟩ := strip_project h _ hq
    have dec : (V.erase v).length < V.length := by
      rw [List.length_erase_of_mem hv]
      have := List.length_pos_of_mem hv; omega
    obtain ⟨W,F,hw,hf,sz,pr'⟩ := compress_project hd
    exact ⟨W,F,hw,hf,sz,pr.trans pr'⟩
  · have hz (q : Wire) : deg E (leaf q) = 0 := Nat.eq_zero_of_not_pos (fun h => hs ⟨q,h⟩)
    have hp : (labels E).Perm wires := by
      apply List.perm_iff_count.mpr
      intro q
      have := h.once q
      rw [occ,hz,Nat.zero_add] at this
      rw [this,wires,count_one (List.nodup_finRange 23) (List.mem_finRange q)]
    have hlen := hp.length_eq
    rw [wires,List.length_finRange] at hlen
    exact ⟨V,E,h,hz,by have := h.size; omega,fun f => ⟨f,rfl,rfl,rfl⟩⟩
termination_by V.length

theorem merge {G V} {v : Nat} {q : Wire} {s t : List Wire} {a b : Site} {R : Net}
    (h : Live G V (⟨leaf q,[],node v⟩::⟨node v,s,a⟩::⟨node v,t,b⟩::R)) :
    v ∈ V ∧ Live G (V.erase v) (⟨a,s.reverse ++ q::t,b⟩::R) :=
  ⟨(merge_project h).1,(merge_project h).2.1⟩

theorem strip {G V E} (h : Live G V E) (q : Wire) (hq : 0 < deg E (leaf q)) :
    ∃ v ∈ V, ∃ D, Live G (V.erase v) D := by
  obtain ⟨v,hv,D,hd,_⟩ := strip_project h q hq
  exact ⟨v,hv,D,hd⟩

theorem compress {G V E} (h : Live G V E) :
    ∃ W D, Live G W D ∧ (∀ q, deg D (leaf q) = 0) ∧ W.length + 46 = 2 * G := by
  obtain ⟨W,D,hw,hf,sz,_⟩ := compress_project h
  exact ⟨W,D,hw,hf,sz⟩

end Golay.Cut
