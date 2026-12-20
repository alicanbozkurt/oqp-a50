import Proof.GolayHeptadCoreBound

/-! EXP-082. Integer cut bounds derived from the original exact output ray.
The circuit and Pauli semantics are those of Anson Ye (CC BY 4.0, see SOURCES.md).
We count distinguishable restrictions of the full input Z group. -/
namespace Golay.Cut

def complement (A : Bits) : Bits := fun i => !A i

theorem card_compl (A : Bits) : subsetCard (complement A) + subsetCard A = 23 := by
  have aux (l : List Wire) : (l.filter (complement A)).length + (l.filter A).length = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.length_cons]
      have h : complement A a = !A a := rfl
      rw [h]; cases A a <;> simp <;> omega
  simpa [subsetCard, wires] using aux wires

theorem card_extreme (A : Bits) (h : exactSizeFloor (subsetCard A) ≤ 0) :
    ∃ b, ∀ i, A i = b := by
  have hz (X : Bits) (hx : subsetCard X = 0) : ∀ i, X i = false := by
    intro i
    cases hi : X i
    · rfl
    · have := List.length_pos_of_mem (List.mem_filter.mpr
        (show i ∈ wires ∧ X i = true from ⟨List.mem_finRange _, hi⟩))
      unfold subsetCard at hx
      omega
  have hh := entropyFloor_le_exactSizeFloor (subsetCard A)
  unfold entropyFloor at hh
  have := card_compl A
  by_cases h0 : subsetCard A = 0
  · exact ⟨false, hz A h0⟩
  · refine ⟨true, fun i => ?_⟩
    have he := hz (complement A) (by omega) i
    simpa [complement] using he

def Needs (A : Bits) (b : Nat) : Prop :=
  exactSizeFloor (subsetCard A) ≤ b ∧
  (subsetCard A = 7 → b ≤ 6 → Orth A) ∧
  (subsetCard A = 8 → b ≤ 6 → dual A)

def flipZ (i : Wire) (p : Pa) : Pa := fun j =>
  if j = i then ((p j).1, !(p j).2) else p j

theorem flip_inv (i : Wire) (p : Pa) : flipZ i (flipZ i p) = p := by
  funext j; by_cases h : j = i <;> simp [flipZ, h]

def pool : List Wire → List Pa
  | [] => [fun _ => off]
  | i :: l => pool l ++ (pool l).map (flipZ i)

theorem pool_length (l : List Wire) : (pool l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [pool, ih, Nat.pow_succ]; omega

theorem pool_mem (p : Pa) (l : List Wire) :
    p ∈ pool l ↔ PureZ p ∧ ∀ j, j ∉ l → p j = off := by
  induction l generalizing p with
  | nil =>
    simp only [pool, List.mem_singleton, List.not_mem_nil, not_false_eq_true, true_implies]
    exact ⟨fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl⟩, fun h => funext h.2⟩
  | cons i l ih =>
    rw [pool, List.mem_append, List.mem_map]
    constructor
    · rintro (hp | ⟨q,hq,rfl⟩)
      · obtain ⟨hz,hu⟩ := (ih p).mp hp
        exact ⟨hz, fun j hj => hu j (fun h => hj (List.mem_cons_of_mem _ h))⟩
      · obtain ⟨hz,hu⟩ := (ih q).mp hq
        refine ⟨fun j => ?_, fun j hj => ?_⟩
        · by_cases hj : j = i <;> simp [flipZ, hj, show ∀ x, (q x).1 = false from hz]
        · simp only [List.mem_cons, not_or] at hj
          simp [flipZ, hj.1, hu j hj.2]
    · rintro ⟨hz,hu⟩
      have h0 : ∀ j, j ≠ i → j ∉ l → p j = off := fun j hj hn =>
        hu j (by simp [hj,hn])
      cases hb : (p i).2
      · left; refine (ih p).mpr ⟨hz, fun j hj => ?_⟩
        by_cases he : j = i
        · subst j; exact Prod.ext (hz i) hb
        · exact h0 j he hj
      · right; refine ⟨flipZ i p, (ih _).mpr ⟨fun j => ?_, fun j hj => ?_⟩, flip_inv i p⟩
        · by_cases hj : j = i <;> simp [flipZ, hj, show ∀ x, (p x).1 = false from hz]
        · by_cases he : j = i
          · subst j; simp [flipZ, hz i, hb, off]
          · simp [flipZ, he, h0 j he hj]

theorem pool_unique {l : List Wire} (hl : l.Nodup) : (pool l).Nodup := by
  induction l with
  | nil => simp [pool]
  | cons i l ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hl
    rw [pool, List.nodup_append]
    refine ⟨ih hd, nodup_map_inj (fun a b h => by
      simpa only [flip_inv] using congrArg (flipZ i) h) (ih hd), ?_⟩
    intro a ha b hb he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    have h := congrFun he i
    simp [flipZ, ((pool_mem a l).mp ha).2 i hi, ((pool_mem p l).mp hp).2 i hi, off] at h

/-- A restriction to A has at most one free input bit per wire in A plus
one bit per cut bond. The offset by |A| makes a temporal flip cost one. -/
def Limited (L : List Pa) (A : Bits) (b : Nat) : Prop :=
  imageCard (restrictPa A) L ≤ 2 ^ (subsetCard A + b)

theorem start (A : Bits) : Limited (pool wires) A 0 := by
  unfold Limited imageCard
  rw [Nat.add_zero, subsetCard, ← pool_length]
  apply nodup_subset_len_le (nodup_dedupList _)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ((mem_dedupList _ _).mp hp)
  have hz := ((pool_mem _ _).mp hq).1
  refine (pool_mem _ _).mpr ⟨fun i => ?_,fun i hi => ?_⟩
  · cases h : A i <;> simp [restrictPa, h, off, hz i]
  · have ha : A i ≠ true := fun h => hi (List.mem_filter.mpr ⟨List.mem_finRange _, h⟩)
    simp [restrictPa, ha]

def delta (a b : Bool) : Nat := if a = b then 0 else 1

theorem move {L : List Pa} {A : Bits} {b : Nat} (h : Limited L A b) (i : Wire)
    (x : Bool) : Limited L (put A i x) (b + delta (A i) x) := by
  by_cases he : A i = x
  · have hp : put A i x = A := by funext j; by_cases e : j = i <;> simp [put, e, he]
    simpa [hp, delta, he] using h
  have hx : (!A i) = x := by cases ha : A i <;> cases x <;> simp_all
  have hf := imageCard_flip_one_wire_le A i L
  rw [hx] at hf
  change imageCard (restrictPa (put A i x)) L * 2^subsetCard A ≤
    imageCard (restrictPa A) L * 2^(subsetCard (put A i x)+1) at hf
  unfold Limited at *
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := subsetCard A))
  refine Nat.le_trans (Nat.le_trans hf (Nat.mul_le_mul_right _ h)) ?_
  rw [← Nat.pow_add, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp [delta, he]; omega

theorem step {L : List Pa} {A : Bits} {b : Nat} (h : Limited L A b) (o : AtomicOp) :
    Limited (L.map (fun p => applyAtomicP p o)) A (b + opCutCost A o) := by
  have hm : imageCard (restrictPa A) (L.map (fun p => applyAtomicP p o)) =
      imageCard (fun p => restrictPa A (applyAtomicP p o)) L := by
    simp only [imageCard, List.map_map, Function.comp_def]
  unfold Limited at *
  rw [hm]
  cases o with
  | loc u => exact Nat.le_trans (imageCard_loc_le A u L) h
  | cx e =>
    refine Nat.le_trans (imageCard_cx_le A e L) (Nat.le_trans (Nat.mul_le_mul_left _ h) ?_)
    rw [← Nat.pow_add, Nat.add_comm (opCutCost _ _), Nat.add_assoc]
    exact Nat.le_refl _

def Legal : AtomicOp → Prop
  | .loc _ => True
  | .cx e => e.1 ≠ e.2

theorem legal (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid) :
    ∀ o ∈ flattenCircuit c, Legal o := by
  intro o ho
  have pairs (es : List Pair) (h : (es.flatMap (fun e => [e.1,e.2])).Nodup) :
      ∀ e ∈ es, e.1 ≠ e.2 := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact fun he => h.1 (List.mem_cons.mpr (Or.inl he))
      · exact ih h.2.2 x ht
  rcases List.mem_append.mp ho with h | h
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h; trivial
  obtain ⟨l,hl,ho'⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp ho' with h | h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact pairs l.gates (hc l hl) e he
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h; trivial

theorem inverse (o : AtomicOp) (ho : Legal o) (p : Pa) :
    applyAtomicP (applyAtomicP p o) o = p := by
  funext i
  cases o with
  | loc op =>
    cases op <;> simp only [applyAtomicP, oneP] <;> split <;> simp [sAxis, hAxis]
  | cx e =>
    change e.1 ≠ e.2 at ho
    by_cases hi : i = e.1
    · subst i; simp [applyAtomicP, cxP, ctrl, targ, Ne.symm ho]
    · by_cases hi' : i = e.2
      · subst i; simp [applyAtomicP, cxP, ctrl, targ, hi]
      · simp [applyAtomicP, cxP, hi, hi']

theorem injective (ops : List AtomicOp) (h : ∀ o ∈ ops, Legal o) (p q : Pa)
    (he : ops.foldl applyAtomicP p = ops.foldl applyAtomicP q) : p = q := by
  induction ops generalizing p q with
  | nil => exact he
  | cons a l ih =>
    have hh := ih (fun o ho => h o (List.mem_cons_of_mem _ ho))
      (applyAtomicP p a) (applyAtomicP q a) he
    have ha := h a List.mem_cons_self
    simpa only [inverse a ha] using congrArg (fun r => applyAtomicP r a) hh

def outputList (ops : List AtomicOp) := (pool wires).map fun p => ops.foldl applyAtomicP p

theorem target (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c)) :
    ∀ p ∈ outputList (flattenCircuit c), TargetPa p := by
  have aux (ls : List Layer) (hls : ∀ l ∈ ls, l.valid) (ψ : Wave) (q : Pa) (h : Eigen ψ q) :
      Eigen (ls.foldl applyLayer ψ) (layersP ls q) := by
    induction ls generalizing ψ q with
    | nil => exact h
    | cons l ls ih =>
      exact ih (fun x hx => hls x (List.mem_cons_of_mem _ hx)) _ _
        (eigen_round h (hls l List.mem_cons_self))
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  rw [applyAtomicP_foldl_eq_circuitP]
  exact eigen_target (aux c.layers hc _ _
    (eigen_locals (eigen_initial q ((pool_mem _ _).mp hq).1) c.before)) v

theorem fiber_cover (L : List Pa) (f : Pa → Pa) (k : Nat)
    (hf : ∀ y, (L.filter (fun p => decide (f p = y))).length ≤ k) :
    L.length ≤ imageCard f L * k := by
  let cost := fun y => (L.filter fun p => decide (f p = y)).length
  have bound (S : List Pa) : (S.map cost).sum ≤ S.length * k := by
    induction S with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have : cost a ≤ k := hf a
      omega
  have count (S : List Pa) (T : List Pa) :
      (T.filter (fun p => decide (f p ∈ S))).length ≤
      (S.map fun y => (T.filter (fun p => decide (f p = y))).length).sum := by
    induction S with
    | nil => simp
    | cons y S ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Nat.le_trans ?_ (Nat.add_le_add_left ih _)
      clear ih
      induction T with
      | nil => simp
      | cons p T it =>
        simp only [List.filter_cons, decide_eq_true_eq]
        split <;> split <;> split <;> (try simp only [List.length_cons]) <;>
          first | omega | (rename_i h1 h2 h3; exact False.elim ((List.mem_cons.mp h1).elim h2 h3))
  let S := dedupList (L.map f)
  have eq : (L.filter (fun p => decide (f p ∈ S))) = L := by
    apply List.filter_eq_self.mpr
    intro p hp
    exact decide_eq_true ((mem_dedupList _ _).mpr (List.mem_map_of_mem hp))
  have h := count S L
  rw [eq] at h
  exact Nat.le_trans h (bound S)

/-- In each fiber of the restriction to the complement, translate by a
representative. The resulting distinct target Paulis are supported in A.
Counting fibers gives 2^23 ≤ 2^(23-|A|+b) * 2^k. -/
theorem shortening {L : List Pa} (hd : L.Nodup) (ht : ∀ p ∈ L, TargetPa p)
    {A : Bits} {b : Nat} (hl : L.length = 2^23) (hc : Limited L (complement A) b)
    (k : Nat) (short : ∀ T : List Pa, T.Nodup →
      (∀ p ∈ T, TargetPa p ∧ Inside (fun i => A i = true) p) → T.length ≤ 2 ^ k) :
    subsetCard A ≤ b + k := by
  have hf : ∀ y, (L.filter fun p => decide (restrictPa (complement A) p = y)).length ≤ 2^k := by
    intro y
    let S := L.filter fun p => decide (restrictPa (complement A) p = y)
    have mem (p : Pa) (hp : p ∈ S) : TargetPa p ∧ restrictPa (complement A) p = y :=
      ⟨ht p (List.mem_filter.mp hp).1, of_decide_eq_true (List.mem_filter.mp hp).2⟩
    by_cases he : ∃ p, p ∈ S
    · obtain ⟨q,hq⟩ := he
      have nd : S.Nodup := List.Nodup.sublist List.filter_sublist hd
      have inj : ∀ p r, joinP q p = joinP q r → p = r := fun p r e => by
        simpa only [joinP_cancel] using congrArg (joinP q) e
      have hh := short _ (nodup_map_inj inj nd)
      rw [List.length_map] at hh
      apply hh
      intro u hu
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      have tq := mem q hq
      have tp := mem p hp
      refine ⟨⟨dual_bx tq.1.1 tp.1.1, orth_bx tq.1.2 tp.1.2⟩, ?_⟩
      intro i hi
      have eq := congrFun (tq.2.trans tp.2.symm) i
      have hi' : A i = false := Bool.eq_false_iff.mpr hi
      simp [restrictPa,complement,hi'] at eq
      simp [joinP,mix,eq,off]
    · have hnil : S = [] := by
        cases e : S with
        | nil => rfl
        | cons p ps => exact False.elim (he ⟨p,by rw [e]; simp⟩)
      change S.length ≤ _
      simp [hnil]
  have h := Nat.le_trans (fiber_cover L _ _ hf) (Nat.mul_le_mul_right _ hc)
  rw [hl, ← Nat.pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  have := card_compl A
  omega

/-- Use the smaller side for the cardinality floor. The two exceptional
cases use cardinality bounds of 1 and 2, hence exponents 0 and 1. -/
theorem demand (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    (A : Bits) (b : Nat) (h : Limited (outputList (flattenCircuit c)) A b)
    (h' : Limited (outputList (flattenCircuit c)) (complement A) b) : Needs A b := by
  have hs := shortening (nodup_map_inj (injective _ (legal c hc)) (pool_unique (List.nodup_finRange 23)))
    (target c hc v) (by simp only [List.length_map, pool_length, List.length_finRange]) h'
  have floor (X : Bits) (hk : subsetCard X ≤ 11)
      (hx : Limited (outputList (flattenCircuit c)) (complement X) b) :
      exactSizeFloor (subsetCard X) ≤ b := by
    have he := shortening (nodup_map_inj (injective _ (legal c hc)) (pool_unique (List.nodup_finRange 23)))
      (target c hc v) (by simp only [List.length_map, pool_length, List.length_finRange]) hx _
      (fun _ => golay_target_shortened_card_le hk)
    have hf : exactSizeFloor (subsetCard X) ≤ subsetCard X := by
      unfold exactSizeFloor
      dsimp only
      split <;> first | omega | (split <;> first | omega | (split <;> omega))
    omega
  refine ⟨?_, ?_, ?_⟩
  · by_cases ha : subsetCard A ≤ 11
    · exact floor A ha h'
    have hcc : complement (complement A) = A := by funext i; simp [complement]
    have hh := card_compl A
    have hb := floor (complement A) (by omega) (hcc.symm ▸ h)
    have eq : min (subsetCard A) (23 - subsetCard A) =
        min (subsetCard (complement A)) (23 - subsetCard (complement A)) := by omega
    unfold exactSizeFloor at *
    rwa [eq]
  · intro ha h6
    by_cases ho : Orth A
    · exact ho
    have := hs 0 (fun _ nd props => golay_card7_shortened_le_1_of_not_heptad ha ho nd
      (fun p hp => ⟨(props p hp).1, fun i hi => (props p hp).2 i (by simp [hi])⟩))
    omega
  · intro ha h6
    by_cases ho : dual A
    · exact ho
    have := hs 1 (fun _ nd props => golay_card8_shortened_le_2_of_not_octad ha ho nd
      (fun p hp => ⟨(props p hp).1, fun i hi => (props p hp).2 i (by simp [hi])⟩))
    omega

end Golay.Cut
