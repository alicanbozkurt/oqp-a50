import Proof.GolayTreeModel
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! Specification enumerator. Every tag is consumed exactly once. The
unconsumed suffix is the unrestricted residual. No quotient by symmetry. -/
def orders : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, l => l.flatMap fun x => (orders n (l.erase x)).map (x :: ·)

theorem perm_member {l v : List Nat} {n} (h : l.Perm v) (k : l.length = n) :
    l ∈ orders n v := by
  induction l generalizing v n with
  | nil => subst n; simp [orders]
  | cons x l ih =>
    have m := h.mem_iff.mp List.mem_cons_self
    have t := (h.trans (List.perm_cons_erase m)).cons_inv
    subst n
    rw [List.length_cons,orders]
    exact List.mem_flatMap.mpr ⟨x,m,List.mem_map.mpr ⟨l,ih t rfl,rfl⟩⟩

abbrev Choices (α : Type) := Block → List (α × Block)

def arms : Nat → Choices Limb
  | 0 => fun _ => []
  | n+1 => fun s => match s with
      | [] => []
      | x::t => (.tip x,t) :: (arms n (x::t)).flatMap fun p =>
          (arms n p.2).map fun q => (.fork p.1 q.1,q.2)

theorem tips_length (a : Limb) : a.tips.length = a.size := by
  induction a <;> simp_all [Limb.tips,Limb.size]

theorem arm_member (a : Limb) (s : Block) (n : Nat) (le : a.size ≤ n) :
    (a,s) ∈ arms n (a.tips ++ s) := by
  induction n generalizing a s with
  | zero => have := positive a; omega
  | succ n ih =>
    cases a with
    | tip i => exact List.mem_cons_self
    | fork a b =>
      have x := positive a
      have y := positive b
      rw [Limb.size] at le
      have l := ih a (b.tips ++ s) (by omega)
      have r := ih b s (by omega)
      rw [Limb.tips,List.append_assoc]
      cases k : a.tips ++ (b.tips ++ s) with
      | nil =>
        have : a.tips = [] := (List.append_eq_nil_iff.mp k).1
        rw [← tips_length,this] at x
        exact False.elim ((Nat.lt_irrefl _) x)
      | cons i t =>
        rw [k] at l
        rw [arms]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨_,l,List.mem_map.mpr ⟨_,r,rfl⟩⟩)

def seq {α : Type} (f : Choices α) : Nat → Choices (List α)
  | 0 => fun s => [([],s)]
  | n+1 => fun s => (f s).flatMap fun p =>
      (seq f n p.2).map fun q => (p.1::q.1,q.2)

theorem seq_member {α : Type} (f : Choices α) (read : α → Block)
    (p : α → Prop) (h : ∀ a, p a → ∀ s, (a,s) ∈ f (read a ++ s))
    (l : List α) (s : Block) (good : ∀ a ∈ l, p a) :
    (l,s) ∈ seq f l.length (l.flatMap read ++ s) := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons a l ih =>
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,seq]
    exact List.mem_flatMap.mpr
      ⟨_,h a (good a List.mem_cons_self) _,List.mem_map.mpr
        ⟨_,ih (fun x m => good x (List.mem_cons_of_mem a m)),rfl⟩⟩

def roots : Choices (List Limb) := fun s =>
  (seq (arms 46) 2 s ++ seq (arms 46) 3 s).filter fun q => decide (shape q.1)

theorem root_member (a : List Limb) (p : shape a ∧ (army a).length ≤ 46)
    (s : Block) : (a,s) ∈ roots (army a ++ s) := by
  have b := seq_member (arms 46) Limb.tips (fun u => u.size ≤ 46)
    (fun u h t => arm_member u t _ h) a s (by
      intro x hx
      rw [← tips_length]
      exact Nat.le_trans (slice Limb.tips hx).length_le p.2)
  refine List.mem_filter.mpr ⟨List.mem_append.mpr ?_,decide_eq_true p.1⟩
  rcases p.1.1 with e|⟨e,_⟩
  · rw [e] at b; exact .inr b
  rw [e] at b
  exact .inl b

def scan (goal credit : Nat) (s : Block) := (seq roots goal s).any fun q => acceptAt goal credit q.1 q.2
def searchAt (goal credit : Nat) := (orders 46 tags).any (scan goal credit)
abbrev search := searchAt 9 17

variable {goal credit : Nat}

theorem complete {rs : Grove} {m : Block} (p : acceptAt goal credit rs m = true) :
    searchAt goal credit = true := by
  have h := p
  simp only [acceptAt,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨n,perm⟩,_⟩,sh⟩,_⟩ := h
  have len : (parade rs ++ m).length = 46 := perm.length_eq.trans (List.length_range)
  have q := seq_member roots army (fun a => shape a ∧ (army a).length ≤ 46) root_member rs m (by
    intro a ha
    refine ⟨sh a ha,?_⟩
    exact Nat.le_trans ((slice army ha).trans (List.sublist_append_left _ m)).length_le (Nat.le_of_eq len))
  rw [n] at q
  exact List.any_eq_true.mpr ⟨_,perm_member perm len,List.any_eq_true.mpr ⟨_,q,p⟩⟩

theorem search_iff : searchAt goal credit = true ↔ ∃ rs m, acceptAt goal credit rs m = true := by
  constructor
  · intro h
    obtain ⟨_,_,k⟩ := List.any_eq_true.mp h
    obtain ⟨x,_,e⟩ := List.any_eq_true.mp k
    exact ⟨_,_,e⟩
  rintro ⟨_,_,h⟩
  exact complete h

end Phase2M.Coverage
