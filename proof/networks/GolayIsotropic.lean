import Proof.GolayFourLeg

/-! EXP-082. Entanglement capacity in the stabilizer representation. -/
namespace Golay.Tensor
open Cut
variable {ι α : Type}

def paritySum (f : α → Bool) : List α → Bool
  | [] => false
  | a::l => f a ^^ paritySum f l

theorem parity_map {β : Type} (f : β → Bool) (g : α → β) (l : List α) :
    paritySum f (l.map g) = paritySum (fun x => f (g x)) l := by
  induction l <;> simp [paritySum, *]

theorem parity_append (f : α → Bool) (l r : List α) :
    paritySum f (l ++ r) = (paritySum f l ^^ paritySum f r) := by
  induction l <;> simp [paritySum, *]

theorem parity_xor (f g : α → Bool) (l : List α) :
    paritySum (fun a => f a ^^ g a) l = (paritySum f l ^^ paritySum g l) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [paritySum,ih,paritySum,paritySum,xor_swap]

theorem parity_congr {f g : α → Bool} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    paritySum f l = paritySum g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [paritySum,paritySum,h _ List.mem_cons_self,ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem parity_zero {f : α → Bool} {l : List α} (h : ∀ a ∈ l, f a = false) :
    paritySum f l = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [paritySum,h _ List.mem_cons_self,ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    rfl

theorem partition (l : List α) (f : α → Bool) :
    (l.filter f).length + (l.filter (fun x => !f x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : f a <;> simp [e] <;> omega

def triangle (a b c : Axis) := sym (mix a b) (mix a c)

/-- At most 2^n different mutually commuting rows on n qubits.
Use the affine version so that either part of a split can serve as input
to induction, even when neither part contains the identity. -/
theorem isotropic_size (cols : List (Leg ι)) (rows : List α) (r : α → ι)
    (nd : rows.Nodup)
    (sep : ∀ p ∈ rows, ∀ q ∈ rows, (∀ a ∈ cols, a (r p) = a (r q)) → p = q)
    (iso : ∀ p ∈ rows, ∀ q ∈ rows, ∀ t ∈ rows,
      paritySum (fun a => triangle (a (r p)) (a (r q)) (a (r t))) cols = false) :
    rows.length ≤ 2^cols.length := by
  induction cols generalizing rows with
  | nil =>
    cases rows with
    | nil => simp
    | cons p l =>
      cases l with
      | nil => simp
      | cons q l =>
        have he := sep p (by simp) q (by simp) (by simp)
        exact False.elim ((List.nodup_cons.mp nd).1 (by simp [he]))
  | cons a cols ih =>
    have split : ∃ f : α → Bool,
        (∀ p ∈ rows, ∀ q ∈ rows, f p = f q →
          (∀ b ∈ cols, b (r p) = b (r q)) → p = q) ∧
        ∀ p ∈ rows, ∀ q ∈ rows, ∀ t ∈ rows, f p = f q → f p = f t →
          triangle (a (r p)) (a (r q)) (a (r t)) = false := by
      by_cases dup : ∃ p ∈ rows, ∃ q ∈ rows, p ≠ q ∧ ∀ b ∈ cols, b (r p) = b (r q)
      · obtain ⟨p,hp,q,hq,pq,tail⟩ := dup
        have ne : a (r p) ≠ a (r q) := fun e => pq (sep _ hp _ hq (by simp [e]; exact tail))
        have line (t) (ht : t ∈ rows) : a (r t) = a (r p) ∨ a (r t) = a (r q) := by
          have h := iso p hp q hq t ht
          rw [paritySum,parity_zero (fun b hb => by
            rw [tail b hb]; simp [triangle,mix,sym])] at h
          exact (show ∀ u v w, u ≠ v → (triangle u v w ^^ false) = false →
              w = u ∨ w = v by decide) _ _ _ ne h
        let f := fun t => decide (a (r t) = a (r p))
        have same (x) (hx : x ∈ rows) (y) (hy : y ∈ rows) (e : f x = f y) :
            a (r x) = a (r y) := by
          unfold f at e
          rcases line x hx with h|h <;> rcases line y hy with g|g <;>
            simp [h,g,Ne.symm ne] at e ⊢
        refine ⟨f,fun x hx y hy e ht => sep x hx y hy ?_,fun x hx y hy z _ e _ => ?_⟩
        · simp [same _ hx _ hy e]; exact ht
        · rw [same _ hx _ hy e]; simp [triangle,mix,sym]
      refine ⟨fun p => (a (r p)).1,fun p hp q hq _ e =>
        Classical.byContradiction fun h => dup ⟨p,hp,q,hq,h,e⟩,fun p _ q _ t _ => ?_⟩
      exact (show ∀ u v w : Axis, u.1 = v.1 → u.1 = w.1 → triangle u v w = false by decide) _ _ _
    obtain ⟨f,hs,ht⟩ := split
    have half (g : α → Bool) (h : ∀ p q, g p = true → g q = true → f p = f q) :
        (rows.filter g).length ≤ 2^cols.length := by
      apply ih _ (nd.sublist List.filter_sublist)
      · intro p hp q hq
        obtain ⟨hp,hp'⟩ := List.mem_filter.mp hp
        obtain ⟨hq,hq'⟩ := List.mem_filter.mp hq
        exact hs _ hp _ hq (h p q hp' hq')
      intro p hp q hq t hmem
      obtain ⟨hp,hp'⟩ := List.mem_filter.mp hp
      obtain ⟨hq,hq'⟩ := List.mem_filter.mp hq
      obtain ⟨hm,hm'⟩ := List.mem_filter.mp hmem
      have e := iso p hp q hq t hm
      rwa [paritySum,ht _ hp _ hq _ hm (h p q hp' hq') (h p t hp' hm'),Bool.false_xor] at e
    have h1 := half f (fun _ _ x y => x.trans y.symm)
    have h2 := half (fun p => !f p) (by simp; grind)
    rw [List.length_cons,Nat.pow_succ,← partition rows f]
    omega

def outer (read : ι → Pa) (A : Bits) : List (Leg ι) :=
  (wires.filter A).map fun i p => read p i

def pairing (l : List (Leg ι)) (p q : ι) := paritySum (fun a => form a p q) l

theorem rank_bound (L : List Pa) (read : ι → Pa) (cover : ∀ p ∈ L, ∃ i, read i = p)
    (A : Bits) (bonds : List (Leg ι))
    (eq : ∀ p q, pairing (outer read A) p q = pairing bonds p q) :
    Limited L A bonds.length := by
  classical
  let rows := dedupList (L.map (restrictPa A))
  let J := {p // p ∈ rows}
  have has (p : J) : ∃ i, restrictPa A (read i) = p.val := by
    obtain ⟨q,hq,he⟩ := List.mem_map.mp ((mem_dedupList _ _).mp p.property)
    obtain ⟨i,hi⟩ := cover q hq
    exact ⟨i,by rw [hi,he]⟩
  have nonempty (p : Pa) : p ∈ rows → ∃ i, restrictPa A (read i) = p :=
    fun hp => has ⟨p,hp⟩
  let cols := outer read A ++ bonds
  by_cases hn : ∃ p, p ∈ rows
  · obtain ⟨p,hp⟩ := hn
    let r (u : Pa) := if h : u ∈ rows then Classical.choose (nonempty u h)
      else Classical.choose (nonempty p hp)
    have rr (u : Pa) (hu : u ∈ rows) : restrictPa A (read (r u)) = u := by
      simp only [r,dite_eq_left hu]; exact Classical.choose_spec (nonempty _ hu)
    have comm (u v : ι) : pairing cols u v = false := by
      unfold cols pairing
      rw [parity_append,xor_zero]
      exact eq _ _
    have sep (u) (hu : u ∈ rows) (v) (hv : v ∈ rows)
        (e : ∀ a ∈ cols, a (r u) = a (r v)) : u = v := by
      rw [← rr u hu,← rr v hv]
      funext i
      by_cases hi : A i = true
      · have hm : (fun t => read t i) ∈ cols :=
          List.mem_append_left _ (List.mem_map_of_mem (f := fun j t => read t j)
            (List.mem_filter.mpr ⟨List.mem_finRange i,hi⟩))
        simpa [restrictPa,hi] using e _ hm
      simp [restrictPa,hi]
    have iso (u v t : ι) :
        paritySum (fun a => triangle (a u) (a v) (a t)) cols = false := by
      have tri : ∀ i j k : Axis, triangle i j k = (sym i j ^^ (sym i k ^^ sym j k)) := by decide
      simp only [tri,parity_xor]
      change (pairing cols u v ^^ (pairing cols u t ^^ pairing cols v t)) = false
      simp [comm]
    have h := isotropic_size cols rows r (nodup_dedupList _) sep (fun _ _ _ _ _ _ => iso _ _ _)
    simp only [cols,outer,List.length_append,List.length_map] at h
    exact h
  · have he : rows = [] := List.eq_nil_iff_forall_not_mem.mpr fun p h => hn ⟨p,h⟩
    change rows.length ≤ _
    simp [he]

end Golay.Tensor
