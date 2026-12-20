import Proof.GolayCircuitCoreBound

/-! EXP-082. Stabilizer tensors in the binary symplectic representation.
A leg assigns a one-qubit Pauli to each row. A tensor is isotropic if its
local commutators add to zero for every pair of rows. Rows need not be a
basis or independent. A factorisation keeps the original rows on all open
legs and gives the two new tensors the very same Pauli on their Bell bond.
The argument works for any index type and hence also for contracted regions.
-/
namespace Golay.Tensor
variable {ι : Type}
abbrev Leg (ι : Type) := ι → Axis
def sym (u v : Axis) := (u.1 && v.2) ^^ (u.2 && v.1)
def form (x : Leg ι) (p q : ι) := sym (x p) (x q)
def Single (x y : Leg ι) : Prop :=
  ∃ t : Leg ι, ∀ p q, (form x p q ^^ form y p q) = form t p q

theorem xor_swap : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
theorem xor_zero : ∀ a b : Bool, (a ^^ b) = false ↔ a = b := by decide
theorem sym_comm : ∀ a b, sym a b = sym b a := by decide
theorem sym_mix : ∀ a b c, sym (mix a b) c = (sym a c ^^ sym b c) := by decide
@[simp] theorem sym_self : ∀ a, sym a a = false := by decide
@[simp] theorem sym_off : ∀ a, sym off a = false := by decide
@[simp] theorem sym_off' : ∀ a, sym a off = false := by decide

def combo (x : Leg ι) : List ι → Axis
  | [] => off
  | p::ps => mix (x p) (combo x ps)

theorem combo_append (x : Leg ι) (s t : List ι) :
    combo x (s ++ t) = mix (combo x s) (combo x t) := by
  induction s with
  | nil => simp [combo,mix,off]
  | cons p s ih => simp [combo,ih,mix]

def rotate (u v : Axis) : Axis := (sym u v, if u.1 then v.1 else v.2)
theorem rotate_ok : ∀ u a b, u ≠ off → sym (rotate u a) (rotate u b) = sym a b := by decide

/-- A common Pauli coordinate gives an explicit bond by summing the conjugate coordinates. -/
theorem shared (x y : Leg ι) (u v : Axis) (hv : v ≠ off)
    (eq : ∀ p, sym u (x p) = sym v (y p)) : Single x y := by
  by_cases hu : u = off
  · subst u
    refine ⟨x, fun p q => ?_⟩
    unfold form
    rw [← rotate_ok v (y p) (y q) hv]
    simp only [rotate,← eq,sym_off]
    simp [sym]
  refine ⟨fun p => (sym u (x p), (rotate u (x p)).2 ^^ (rotate v (y p)).2),fun p q => ?_⟩
  have join : ∀ i j a b c d : Bool,
      (sym (i,a) (j,b) ^^ sym (i,c) (j,d)) = sym (i,a ^^ c) (j,b ^^ d) := by decide
  unfold form
  rw [← rotate_ok u _ _ hu, ← rotate_ok v (y p) (y q) hv]
  simp only [rotate,← eq]
  exact join _ _ _ _ _ _

/-- If a two-leg form cannot be carried on one bond, one can prescribe
two anticommuting Paulis on the second leg while zeroing the first. -/
theorem pivots (x y : Leg ι) (h : ¬ Single x y) :
    ∃ s t, combo x s = off ∧ combo x t = off ∧ sym (combo y s) (combo y t) = true := by
  apply Classical.byContradiction
  intro no
  have ker : ∃ v, v ≠ off ∧ ∀ s, combo x s = off → sym v (combo y s) = false := by
    by_cases nz : ∃ s, combo x s = off ∧ combo y s ≠ off
    · obtain ⟨s,hx,hy⟩ := nz
      exact ⟨_,hy,fun t ht => Bool.eq_false_iff.mpr (fun he => no ⟨s,t,hx,ht,he⟩)⟩
    exact ⟨(true,false), by decide, fun s hs => by
      have : combo y s = off := Classical.byContradiction fun he => nz ⟨s,hs,he⟩
      rw [this,sym_off']⟩
  obtain ⟨v,hv,ann⟩ := ker
  by_cases full : ∃ p q, sym (x p) (x q) = true
  · obtain ⟨p,q,hpq⟩ := full
    let u := mix (if sym v (y q) then x p else off) (if sym v (y p) then x q else off)
    apply h
    apply shared x y u v hv
    intro r
    let s := r :: ((if sym (x q) (x r) then [p] else []) ++
      (if sym (x p) (x r) then [q] else []))
    have h0 : ∀ a b c, sym a b = true →
        mix c (mix (if sym b c then a else off) (if sym a c then b else off)) = off := by decide
    have hs (z : Leg ι) : combo z s =
        mix (z r) (mix (if sym (x q) (x r) then z p else off)
          (if sym (x p) (x r) then z q else off)) := by
      unfold s
      rw [combo,combo_append]
      cases sym (x q) (x r) <;> cases sym (x p) (x r) <;> simp [combo,mix,off]
    have hh := ann s (by rw [hs]; exact h0 _ _ _ hpq)
    rw [hs,sym_comm,sym_mix,sym_mix] at hh
    have main : ∀ a b c d e f : Axis, ∀ w : Axis,
        (sym f w ^^ (sym (if sym b c then d else off) w ^^ sym (if sym a c then e else off) w)) =
          false → sym (mix (if sym w e then a else off) (if sym w d then b else off)) c = sym w f := by
      intro a b c d e f w
      rw [sym_mix, sym_comm f w, sym_comm _ w, sym_comm _ w]
      cases he : sym w e <;> cases hd : sym w d <;>
        cases hb : sym b c <;> cases ha : sym a c <;> simp [*,sym_off,sym_off']
    exact main _ _ _ _ _ _ _ hh
  apply h
  refine ⟨y,fun p q => ?_⟩
  have : sym (x p) (x q) = false := Bool.eq_false_iff.mpr (fun ht => full ⟨p,q,ht⟩)
  simp [form,this]

/-- Four commuting columns always have a balanced, one-bond factorisation. -/
theorem four_leg (x y z w : Leg ι)
    (h : ∀ p q, (form x p q ^^ form y p q) = (form z p q ^^ form w p q)) :
    Single x y ∨ Single x z ∨ Single x w := by
  by_cases ha : Single x y
  · exact Or.inl ha
  obtain ⟨s,t,xs,xt,yt⟩ := pivots x y ha
  have ext (l : List ι) (q : ι) :
      (sym (combo x l) (x q) ^^ sym (combo y l) (y q)) =
      (sym (combo z l) (z q) ^^ sym (combo w l) (w q)) := by
    induction l with
    | nil => simp [combo]
    | cons p l ih =>
      simp only [combo,sym_mix]
      rw [xor_swap,ih,xor_swap (sym (z p) _),show (sym (x p) (x q) ^^ sym (y p) (y q)) = _ from h p q]
      rfl
  have both (l r : List ι) :
      (sym (combo x l) (combo x r) ^^ sym (combo y l) (combo y r)) =
      (sym (combo z l) (combo z r) ^^ sym (combo w l) (combo w r)) := by
    induction r with
    | nil => simp [combo]
    | cons p r ih =>
      have add (a b c) : sym a (mix b c) = (sym a b ^^ sym a c) := by
        rw [sym_comm,sym_mix,sym_comm b,sym_comm c]
      simp only [combo,add]
      rw [xor_swap,ih,xor_swap (sym (combo z l) _),ext l p]
  have e := both s t
  rw [xs,xt,sym_self,yt,Bool.false_xor] at e
  have dep (a : Leg ι) (f : sym (combo a s) (combo a t) = false) :
      ∃ l, combo x l = off ∧ combo y l ≠ off ∧ combo a l = off := by
    have key : ∀ b c d g, sym b c = true → sym d g = false →
        (b ≠ off ∧ d = off) ∨ (c ≠ off ∧ g = off) ∨
        (mix b c ≠ off ∧ mix d g = off) := by decide
    rcases key _ _ _ _ yt f with k|k|k
    · exact ⟨s,xs,k⟩
    · exact ⟨t,xt,k⟩
    exact ⟨s ++ t, by rw [combo_append,xs,xt]; rfl, by rw [combo_append]; exact k.1,
      by rw [combo_append]; exact k.2⟩
  have exch (a b : Leg ι) (k : Single y a) (hab : ∀ p q, (form x p q ^^ form y p q) =
      (form a p q ^^ form b p q)) : Single x b := by
    obtain ⟨r,hr⟩ := k
    exact ⟨r,fun p q => by rw [← hr]; exact (show ∀ d f g i : Bool,
      (d ^^ f) = (g ^^ i) → (d ^^ i) = (f ^^ g) by decide) _ _ _ _ (hab p q)⟩
  right
  by_cases f : sym (combo z s) (combo z t) = false
  · obtain ⟨l,hx,hy,hz⟩ := dep z f
    left
    apply exch w z _ (fun p q => by rw [h,Bool.xor_comm (form z _ _ )])
    obtain ⟨r,hr⟩ := shared w y (combo w l) _ hy (by
      intro p; have := ext l p; simpa [hx,hz] using this.symm)
    exact ⟨r,fun p q => by rw [Bool.xor_comm,hr]⟩
  have hw : sym (combo w s) (combo w t) = false := by
    exact (show ∀ a b : Bool, true = (a ^^ b) → a ≠ false → b = false by decide) _ _ e f
  obtain ⟨l,hx,hy,hw⟩ := dep w hw
  right
  apply exch z w _ h
  obtain ⟨r,hr⟩ := shared z y (combo z l) _ hy (by
    intro p; have := ext l p; simpa [hx,hw] using this.symm)
  exact ⟨r,fun p q => by rw [Bool.xor_comm,hr]⟩

end Golay.Tensor
