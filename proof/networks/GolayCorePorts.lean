import Proof.GolayMarkedPaths

/-! EXP-082. Match actual edge ends to the three indexed ports of each
surviving vertex. Darts keep the edge index even for parallel edges. -/
namespace Golay.Cut
open Site TerminalCore

theorem enumerate {α : Type} (l : List α) :
    (List.finRange l.length).map l.get = l := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    rw [List.getElem_map,List.getElem_finRange]; rfl

theorem get_inj {α : Type} {l : List α} (hd : l.Nodup) {i j : Fin l.length}
    (he : l.get i = l.get j) : i = j := by
  have hp := List.pairwise_iff_getElem.mp hd
  apply Fin.ext
  by_cases h : i.val < j.val
  · exact False.elim (hp _ _ i.isLt j.isLt h he)
  by_cases h' : j.val < i.val
  · exact False.elim (hp _ _ j.isLt i.isLt h' he.symm)
  omega

theorem reindex {α β : Type} [DecidableEq α] (f : α → β) (l : List α) (r : List β)
    (h : (l.map f).Perm r) : ∃ s : List α, s.Perm l ∧ s.map f = r := by
  induction r generalizing l with
  | nil =>
    have := h.length_eq
    simp at this; subst l; exact ⟨[],.nil,rfl⟩
  | cons x r ih =>
    have hm := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    have he := List.perm_cons_erase ha
    have hh := ((he.map f).symm.trans h)
    rw [List.map_cons] at hh
    obtain ⟨s,hs,eq⟩ := ih _ hh.cons_inv
    exact ⟨a::s,(hs.cons _).trans he.symm,by simp [eq]⟩

theorem sum_perm {α : Type} {l r : List α} (h : l.Perm r) (f : α → Nat) :
    (l.map f).sum = (r.map f).sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ha hb => exact ha.trans hb

theorem three_sum {B : Nat} (f : Fin B → Nat) :
    ((List.finRange (3*B)).map (fun h => f (vOf h))).sum =
      3 * ((List.finRange B).map f).sum := by
  have aux (k : Nat) (hk : k ≤ B) :
      ((List.finRange (3*k)).map (fun h => f ⟨h.val / 3, by omega⟩)).sum =
        3 * ((List.finRange k).map (fun j => f ⟨j.val,by omega⟩)).sum := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have castEq (n m : Nat) (e : n = m) (hn : n ≤ 3*B) (hm : m ≤ 3*B) :
          (List.finRange n).map (fun h => f ⟨h.val / 3,by omega⟩) =
          (List.finRange m).map (fun h => f ⟨h.val / 3,by omega⟩) := by subst m; rfl
      rw [castEq _ (3*k+3) (by omega) (by omega) (by omega)]
      rw [List.finRange_succ_last,List.finRange_succ_last,List.finRange_succ_last,
        List.finRange_succ_last (n := k)]
      have h0 : f ⟨(3*k)/3,by omega⟩ = f ⟨k,by omega⟩ := congrArg f (Fin.ext (by simp))
      have h1 : f ⟨(3*k+1)/3,by omega⟩ = f ⟨k,by omega⟩ := congrArg f (Fin.ext (by simp; omega))
      have h2 : f ⟨(3*k+2)/3,by omega⟩ = f ⟨k,by omega⟩ := congrArg f (Fin.ext (by simp; omega))
      simp only [List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
        List.sum_append,List.sum_cons,List.sum_nil,Fin.val_castSucc,Fin.val_last,h0,h1,h2]
      have := ih (by omega)
      omega
  exact aux B (Nat.le_refl _)

def Link.rev (e : Link) : Link := ⟨e.b,e.m.reverse,e.a⟩

abbrev Dart (E : Net) := Fin E.length × Bool

def darts (E : Net) : List (Dart E) :=
  ((List.finRange E.length).map fun i => (i,false)) ++
  ((List.finRange E.length).map fun i => (i,true))

def view (E : Net) (d : Dart E) : Link :=
  if d.2 then (E.get d.1).rev else E.get d.1

def other {E : Net} (d : Dart E) : Dart E := (d.1,!d.2)

theorem view_other (E : Net) (d : Dart E) : view E (other d) = (view E d).rev := by
  obtain ⟨i,b⟩ := d
  cases b <;> simp [view,other,Link.rev]

theorem darts_mem (E : Net) (d : Dart E) : d ∈ darts E := by
  obtain ⟨i,b⟩ := d
  cases b <;> simp [darts,List.mem_finRange]

theorem darts_nd (E : Net) : (darts E).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nodup_map_inj (fun _ _ h => congrArg Prod.fst h) (List.nodup_finRange _),
    nodup_map_inj (fun _ _ h => congrArg Prod.fst h) (List.nodup_finRange _),?_⟩
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  simp

theorem sum_views (E : Net) (f : Link → Nat) :
    ((darts E).map (fun d => f (view E d))).sum =
      (E.map fun e => f e + f e.rev).sum := by
  have aux (L : Net) :
      (L.map f).sum + (L.map fun e => f e.rev).sum = (L.map fun e => f e + f e.rev).sum := by
    induction L with
    | nil => rfl
    | cons e l ih => simp only [List.map_cons,List.sum_cons]; omega
  rw [← aux]
  unfold darts
  rw [List.map_append,List.sum_append]
  conv => rhs; lhs; arg 1; arg 2; rw [← enumerate E]
  conv => rhs; rhs; arg 1; arg 2; rw [← enumerate E]
  simp [List.map_map,Function.comp_def,view]

def vertex (V : List Nat) (h : Fin (3 * V.length)) : Site := node (V.get (vOf h))

theorem ports_match {G V E} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0) :
    ((darts E).map (fun d => (view E d).a)).Perm ((List.finRange (3*V.length)).map (vertex V)) := by
  apply List.perm_iff_count.mpr
  intro x
  rw [← sum_hit x,← sum_hit x]
  simp only [List.map_map,Function.comp_def]
  unfold vertex
  rw [sum_views E (fun e => hit e.a x),three_sum (B := V.length) (fun i => hit (node (V.get i)) x)]
  change deg E x = 3 * ((List.finRange V.length).map (fun i => hit (node (V.get i)) x)).sum
  have he := congrArg (List.map (fun v => hit (node v) x)) (enumerate V)
  simp only [List.map_map,Function.comp_def] at he
  rw [he]
  cases x with
  | leaf i =>
    rw [done]
    have z (v : Nat) : hit (node v) (leaf i) = 0 := rfl
    simp only [z,sum_zero,Nat.mul_zero]
  | node v =>
    have hz (u : Nat) : hit (node u) (node v) = hit u v := by simp [hit]
    simp only [hz,sum_hit,h.internal]

abbrev Port (V : List Nat) := Fin (3*V.length)

structure Indexing (V : List Nat) (E : Net) where
  get : Port V → Dart E
  back : Dart E → Port V
  fg : ∀ x, get (back x) = x
  gf : ∀ x, back (get x) = x
  order : ((List.finRange (3*V.length)).map get).Perm (darts E)
  source : ∀ x, (view E (get x)).a = vertex V x

theorem indexing {G V E} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0) :
    Nonempty (Indexing V E) := by
  obtain ⟨s,hs,he⟩ := reindex _ _ _ (ports_match h done)
  have len := congrArg List.length he
  simp only [List.length_map,List.length_finRange] at len
  let g : Port V → Dart E := fun i => s.get ⟨i.val,by omega⟩
  have hi : ∀ x y, g x = g y → x = y := by
    intro x y hxy
    have eq := get_inj (hs.nodup_iff.mpr (darts_nd E))
      (i := ⟨x.val,by omega⟩) (j := ⟨y.val,by omega⟩) hxy
    exact Fin.ext (congrArg (@Fin.val s.length) eq)
  have hg : (List.finRange (3*V.length)).map g = s := by
    apply List.ext_getElem
    · simp [len]
    · intro i h h'; rw [List.getElem_map,List.getElem_finRange]; rfl
  have perm := hg.symm ▸ hs
  have surj (d : Dart E) : ∃ x, g x = d := by
    have hm := hs.mem_iff.mpr (darts_mem E d)
    rw [← hg] at hm
    obtain ⟨x,_,hh⟩ := List.mem_map.mp hm
    exact ⟨x,hh⟩
  let back (d : Dart E) := Classical.choose (surj d)
  have fg (d : Dart E) : g (back d) = d := Classical.choose_spec (surj d)
  refine ⟨⟨g,back,fg,fun x => hi _ _ (fg _),perm,?_⟩⟩
  rw [← hg,List.map_map] at he
  intro x
  exact List.map_inj_left.mp he x (List.mem_finRange _)

theorem edge_short {G V E} (h : Live G V E) (e : Link) (he : e ∈ E) : e.m.length ≤ 2 := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem he
  subst E
  have hs : Same (e::(l ++ r)) (l ++ e::r) := by
    have hp := (List.perm_middle (l₁ := l) (l₂ := r) (a := e)).symm
    refine ⟨fun x => sum_perm hp _,?_,?_,fun f => sum_perm hp _⟩
    · intro i; simp [labels,List.flatMap_append,List.count_append]; omega
    · simp [labels,List.flatMap_append]; omega
  cases e; exact short_edge (h.change hs)

theorem label_total {G V E} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0) :
    (labels E).length = 23 := by
  have hp : (labels E).Perm wires := by
    apply List.perm_iff_count.mpr
    intro i
    have := h.once i
    rw [occ,done,Nat.zero_add] at this
    rw [this,wires,count_one (List.nodup_finRange 23) (List.mem_finRange i)]
  simpa [wires] using hp.length_eq

namespace Indexing
variable {V : List Nat} {E : Net} (I : Indexing V E)

def edge (x : Port V) := view E (I.get x)
def mate (x : Port V) := I.back (other (E := E) (I.get x))
def seq (x : Port V) := (I.edge x).m

theorem inverse (x : Port V) : I.mate (I.mate x) = x := by
  unfold mate
  rw [I.fg]
  have eq (d : Dart E) : other (E := E) (other (E := E) d) = d := by simp [other]
  rw [eq,I.gf]

theorem different (x : Port V) : I.mate x ≠ x := by
  intro e
  have he := congrArg I.get e
  rw [mate,I.fg] at he
  have := congrArg Prod.snd he
  simp [other] at this

theorem reversed (x : Port V) : I.edge (I.mate x) = (I.edge x).rev := by
  unfold edge mate; rw [I.fg,view_other]

theorem seq_rev (x : Port V) : I.seq (I.mate x) = (I.seq x).reverse := by
  simp only [seq,I.reversed,Link.rev]

theorem destination (x : Port V) : (I.edge x).b = vertex V (I.mate x) := by
  rw [← I.source]
  change _ = (I.edge (I.mate x)).a
  rw [I.reversed]; rfl

theorem total (f : Link → Nat) : ((List.finRange (3*V.length)).map
    (fun x => f (I.edge x))).sum = (E.map (fun e => f e + f e.rev)).sum := by
  rw [← sum_views]
  simpa only [edge,List.map_map,Function.comp_def] using
    sum_perm I.order (fun d => f (view E d))

theorem marksum {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0) :
    ((List.finRange (3*V.length)).map (fun x => (I.seq x).length)).sum = 46 := by
  have eq (L : Net) : (L.map (fun e => e.m.length + e.rev.m.length)).sum = 2 * (labels L).length := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      cases e
      rw [List.map_cons,List.sum_cons,ih,labels_cons,List.length_append]
      simp only [Link.rev,List.length_reverse]; omega
  unfold seq
  rw [I.total (fun e => e.m.length),eq,label_total h done]

theorem short {G} (h : Live G V E) (x : Port V) : (I.seq x).length ≤ 2 := by
  have := edge_short h _ (List.get_mem E (I.get x).1)
  unfold seq edge view
  split <;> simpa [Link.rev] using this

def core {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0) : TerminalCore V.length where
  mate := I.mate
  mate_inv := I.inverse
  mate_ne := I.different
  marks x := (I.seq x).length
  marks_symm x := by rw [I.seq_rev,List.length_reverse]
  marks_le_two := I.short h
  sum_marks := I.marksum h done

theorem twice {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0) (w : Wire) :
    ((List.finRange (3*V.length)).map fun x => (I.seq x).count w).sum = 2 := by
  have eq (L : Net) : (L.map (fun e => e.m.count w + e.rev.m.count w)).sum =
      2 * (labels L).count w := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      cases e
      rw [List.map_cons,List.sum_cons,ih,labels_cons,List.count_append]
      simp only [Link.rev,List.count_reverse]; omega
  have hw := h.once w
  rw [occ,done,Nat.zero_add] at hw
  unfold seq
  rw [I.total (fun e => e.m.count w),eq,hw]

theorem exhaust {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0) (x : Port V) (w : Wire) :
    2*(I.seq x).count w +
      ((((List.finRange (3*V.length)).erase x).erase (I.mate x)).map
        fun y => (I.seq y).count w).sum = 2 := by
  have hm := (List.mem_erase_of_ne (I.different x)).mpr (List.mem_finRange (I.mate x))
  have ht := I.twice h done w
  rw [sum_remove (List.mem_finRange x),sum_remove hm,I.seq_rev,List.count_reverse] at ht
  omega

theorem nodup {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0) (x : Port V) :
    (I.seq x).Nodup := nd_of_counts _ (fun i => by have := I.exhaust h done x i; omega)

theorem disjoint {G} (h : Live G V E) (done : ∀ i, deg E (leaf i) = 0)
    (x y : Port V) (w : Wire) (hx : w ∈ I.seq x) (hy : w ∈ I.seq y) :
    x = y ∨ x = I.mate y := by
  by_cases he : x = y
  · exact Or.inl he
  by_cases hm : x = I.mate y
  · exact Or.inr hm
  have hs := I.exhaust h done y w
  have mem := (List.mem_erase_of_ne hm).mpr ((List.mem_erase_of_ne he).mpr (List.mem_finRange x))
  rw [sum_remove mem] at hs
  have := List.count_pos_iff.mpr hx
  have := List.count_pos_iff.mpr hy
  omega

end Indexing
end Golay.Cut
