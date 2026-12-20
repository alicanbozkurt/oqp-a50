import Proof.GolayMinimumCore

/-! Pure signed stabilizer tableaux, in X^x Z^z order. Multiplication
introduces the sign (-1)^(z dot x'). The bits of a phase record the low
and high bits of the exponent of i, so Y and negative signs are retained.
We construct a compatible lift of a prescribed subgroup, without a
normal-form or stabilizer-completion assumption. -/
namespace Golay.Tensor
abbrev Word (α : Type) := α → Axis
abbrev Phase := Bool × Bool
def mulPhase (a b : Phase) (z : Bool) : Phase :=
  (a.1 ^^ b.1,a.2 ^^ b.2 ^^ (a.1 && b.1) ^^ z)
def unitPhase : Phase := (false,false)

variable {α : Type}
def addW (x y : Word α) : Word α := fun i => mix (x i) (y i)
def zeroW : Word α := fun _ => off
def twist (l : List α) (x y : Word α) := paritySum (fun i => (x i).2 && (y i).1) l
def Comm (l : List α) (x y : Word α) := twist l x y = twist l y x

theorem comm_iff (l : List α) (x y : Word α) :
    Comm l x y ↔ paritySum (fun i => sym (x i) (y i)) l = false := by
  unfold Comm twist sym
  rw [parity_xor,xor_zero]
  have eq : (fun i => (x i).1 && (y i).2) = (fun i => (y i).2 && (x i).1) :=
    funext fun _ => Bool.and_comm _ _
  rw [eq,eq_comm]

theorem twist_left (l : List α) (x y z : Word α) :
    twist l (addW x y) z = (twist l x z ^^ twist l y z) := by
  simp only [twist,addW,mix,Bool.and_xor_distrib_right,parity_xor]

theorem twist_right (l : List α) (x y z : Word α) :
    twist l x (addW y z) = (twist l x y ^^ twist l x z) := by
  simp only [twist,addW,mix,Bool.and_xor_distrib_left,parity_xor]

theorem add_cancel (x y : Word α) : addW (addW x y) y = x := by
  funext i; simp [addW,mix]

def Closed (M : Word α → Prop) :=
  ∀ x y, M x → M y → M (addW x y)

def Signs (l : List α) (M : Word α → Prop) (s : Word α → Phase) :=
  ∀ x y, M x → M y → s (addW x y) = mulPhase (s x) (s y) (twist l x y)

/-- One coset doubles the signed subgroup. Choose a square root of the
required sign on the new generator. The choice of the high bit is free. -/
theorem extend_signs (l : List α) {M N : Word α → Prop} (closed : Closed M)
    (co : ∀ x y, M x → M y → Comm l x y) (sub : ∀ x, N x → M x)
    (cn : Closed N) (hz : N zeroW) {s} (hs : Signs l N s) (t) (ht : M t) (ne : ¬ N t) :
    ∃ P u, (∀ x, N x → P x ∧ u x = s x) ∧ P t ∧ (∀ x, P x → M x) ∧
      Closed P ∧ Signs l P u := by
  classical
  let P (x) := N x ∨ N (addW x t)
  let a : Phase := (twist l t t,false)
  let u (x) := if N x then s x else mulPhase (s (addW x t)) a (twist l (addW x t) t)
  have old (x) (hx : N x) : u x = s x := by simp [u,hx]
  have new (x) (hx : N x) : u (addW x t) = mulPhase (s x) a (twist l x t) := by
    have notmem : ¬ N (addW x t) := by
      intro h
      have hh := cn _ _ h hx
      have e : addW (addW x t) x = t := by funext i; simp [addW,mix,Bool.xor_left_comm]
      exact ne (e ▸ hh)
    simp [u,notmem,add_cancel]
  have reps (x) (hx : P x) : ∃ y, N y ∧ (x = y ∨ x = addW y t) := by
    rcases hx with h|h
    · exact ⟨x,h,Or.inl rfl⟩
    exact ⟨_,h,Or.inr (add_cancel x t).symm⟩
  have step (x y) (hx : P x) (hy : P y) :
      P (addW x y) ∧ u (addW x y) = mulPhase (u x) (u y) (twist l x y) := by
    obtain ⟨b,hb,ex⟩ := reps x hx
    obtain ⟨c,hc,ey⟩ := reps y hy
    rcases ex with ex|ex <;> rcases ey with ey|ey <;> subst x <;> subst y
    all_goals have hbc := cn _ _ hb hc
    · exact ⟨Or.inl hbc,by rw [old _ hbc,old _ hb,old _ hc,hs _ _ hb hc]⟩
    · have e : addW b (addW c t) = addW (addW b c) t := by funext i; simp [addW,mix]
      rw [e]
      refine ⟨Or.inr (by rw [add_cancel]; exact hbc),?_⟩
      rw [new _ hbc,old _ hb,new _ hc,twist_left,twist_right,hs _ _ hb hc]
      exact (show ∀ i j k : Phase, ∀ r v w : Bool,
        mulPhase (mulPhase i j r) k (v ^^ w) =
        mulPhase i (mulPhase j k w) (r ^^ v) by decide) _ _ _ _ _ _
    · have e : addW (addW b t) c = addW (addW b c) t := by
        funext i; simp only [addW,mix,Bool.xor_assoc]; rw [Bool.xor_comm (t i).1,Bool.xor_comm (t i).2]
      rw [e]
      refine ⟨Or.inr (by rw [add_cancel]; exact hbc),?_⟩
      have he : twist l t c = twist l c t := co _ _ ht (sub _ hc)
      rw [new _ hbc,new _ hb,old _ hc,twist_left,twist_left,he,hs _ _ hb hc]
      exact (show ∀ i j k : Phase, ∀ r v w : Bool,
        mulPhase (mulPhase i j r) k (v ^^ w) =
        mulPhase (mulPhase i k v) j (r ^^ w) by decide) _ _ _ _ _ _
    · have e : addW (addW b t) (addW c t) = addW b c := by
        funext i; simp only [addW,mix,xor_swap (b i).1 (t i).1,xor_swap (b i).2 (t i).2]
        simp
      have he : twist l t c = twist l c t := co _ _ ht (sub _ hc)
      rw [e]
      refine ⟨Or.inl hbc,?_⟩
      rw [old _ hbc,new _ hb,new _ hc,twist_left,twist_right,twist_right,he,hs _ _ hb hc]
      exact (show ∀ i j : Phase, ∀ r v w d : Bool, mulPhase i j r =
        mulPhase (mulPhase i (d,false) v) (mulPhase j (d,false) w)
          ((r ^^ v) ^^ (w ^^ d)) by decide) _ _ _ _ _ _
  refine ⟨P,u,fun x hx => ⟨Or.inl hx,old x hx⟩,Or.inr ?_,?_,
    fun x y hx hy => (step _ _ hx hy).1,fun x y hx hy => (step _ _ hx hy).2⟩
  · have e : addW t t = zeroW := by funext i; simp [addW,zeroW,off,mix]
    rw [e]; exact hz
  intro x hx
  obtain ⟨y,hy,rfl|rfl⟩ := reps _ hx
  · exact sub _ hy
  exact closed _ _ (sub _ hy) ht

theorem all_words (l : List α) (all : ∀ i, i ∈ l) :
    ∃ T : List (Word α), ∀ x, x ∈ T := by
  classical
  have aux (k : List α) : ∃ T : List (Word α), ∀ x : Word α, ∃ y ∈ T, ∀ i ∈ k, y i = x i := by
    induction k with
    | nil => exact ⟨[zeroW],fun _ => ⟨_,List.mem_cons_self,by simp⟩⟩
    | cons a k ih =>
      obtain ⟨T,h⟩ := ih
      let axes : List Axis := [off,(true,false),(false,true),(true,true)]
      have mem : ∀ b, b ∈ axes := by unfold axes; decide
      refine ⟨T.flatMap (fun y => axes.map (fun b i => if i = a then b else y i)),?_⟩
      intro x
      obtain ⟨y,hy,e⟩ := h x
      refine ⟨_,List.mem_flatMap.mpr ⟨y,hy,List.mem_map_of_mem (mem (x a))⟩,?_⟩
      intro i hi
      by_cases eq : i = a
      · simp [eq]
      simp [eq,e i ((List.mem_cons.mp hi).resolve_left eq)]
  obtain ⟨T,h⟩ := aux l
  refine ⟨T,fun x => ?_⟩
  obtain ⟨y,hy,e⟩ := h x
  exact (show y = x from funext fun i => e i (all i)) ▸ hy

theorem lift_signs (l : List α) (all : ∀ i, i ∈ l)
    {M N : Word α → Prop} (closed : Closed M)
    (co : ∀ x y, M x → M y → Comm l x y) (sub : ∀ x, N x → M x)
    (cn : Closed N) (hz : N zeroW)
    (initialPhase : Word α → Phase) (assigned : Signs l N initialPhase) :
    ∃ s, Signs l M s ∧ ∀ x, N x → s x = initialPhase x := by
  have aux (T : List (Word α)) : ∃ P s, (∀ x, N x → P x ∧ s x = initialPhase x) ∧
      (∀ x ∈ T, M x → P x) ∧ (∀ x, P x → M x) ∧ Closed P ∧ Signs l P s := by
    induction T with
    | nil =>
      exact ⟨N,initialPhase,fun x hx => ⟨hx,rfl⟩,by simp,sub,cn,assigned⟩
    | cons t T ih =>
      obtain ⟨P,s,inc,done,sub',cp,sign⟩ := ih
      by_cases ht : M t ∧ ¬ P t
      · obtain ⟨Q,u,over,qt,qm,cq,us⟩ :=
          extend_signs l closed co sub' cp (inc _ hz).1 sign t ht.1 ht.2
        refine ⟨Q,u,?_,?_,qm,cq,us⟩
        · intro x hx
          have := over _ (inc _ hx).1
          exact ⟨this.1,this.2.trans (inc _ hx).2⟩
        intro x hx mx
        rcases List.mem_cons.mp hx with rfl|h
        · exact qt
        exact (over _ (done _ h mx)).1
      refine ⟨P,s,inc,?_,sub',cp,sign⟩
      intro x hx mx
      rcases List.mem_cons.mp hx with rfl|h
      · exact Classical.byContradiction fun h => ht ⟨mx,h⟩
      exact done _ h mx
  obtain ⟨T,ht⟩ := all_words l all
  obtain ⟨P,s,inc,done,_,_,sign⟩ := aux T
  exact ⟨s,fun x y hx hy => sign _ _ (done x (ht _) hx) (done y (ht _) hy),fun x hx => (inc x hx).2⟩

end Golay.Tensor
