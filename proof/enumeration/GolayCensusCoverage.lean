import Proof.GolayCensusCap
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! A failed certificate imposes no restriction. A small, verified
weight rules out any failure and gives a list of concrete matrices. -/
def Result.may (a : Entries) : Result → Prop
  | .empty => False
  | .fail => True
  | .graph p => ∀ i j, i < 10 → j < 10 → cell p i j = a i j
  | .fork l r => l.may a ∨ r.may a

def Result.rows : Result → List Nat
  | .fail | .empty => []
  | .graph p => [p]
  | .fork l r => l.rows ++ r.rows

theorem Result.count (v : Result) (h : v.weight < 100000000) : v.rows.length = v.weight := by
  induction v with
  | fail => contradiction
  | empty | graph => rfl
  | fork l r ih jh =>
    rw [Result.weight] at h
    rw [rows,List.length_append,ih (by omega),jh (by omega),weight]

variable {a : Entries} {d p i j : Nat}

def Matches (a : Entries) (p : Nat) := ∀ i j, i < 10 → j < 10 → cell p i j = a i j

theorem Result.represent (v : Result) (h : v.weight < 100000000) (m : v.may a) :
    ∃ p ∈ v.rows, Matches a p := by
  induction v with
  | fail => contradiction
  | empty => exact False.elim m
  | graph p => exact ⟨p,List.mem_cons_self,m⟩
  | fork l r ih jh =>
    rw [weight] at h
    rw [may] at m
    rw [rows]
    rcases m with m|m
    · obtain ⟨p,hp,t⟩ := ih (by omega) m
      exact ⟨p,List.mem_append_left _ hp,t⟩
    obtain ⟨p,hp,t⟩ := jh (by omega) m
    exact ⟨p,List.mem_append_right _ hp,t⟩

theorem choice_cover {f : Nat → Nat → Result} {x : Nat} (h : ∀ q, (f x q).may a)
    (n lo b : Nat) (l : lo ≤ x) (u : x ≤ lo+n) : (choices f n lo b).may a := by
  induction n generalizing lo b with
  | zero =>
    rw [show lo = x by omega,choices]
    exact h b
  | succ n ih =>
    rw [choices]
    simp only [Result.may]
    by_cases e : lo = x
    · subst lo; exact .inl (h _)
    exact .inr (ih _ _ (by omega) (by omega))

theorem scan_cover (z : Feasible d a) (s : Stage a p i i) (t : Nat)
    {next : Nat → Nat → Result} (ok : ∀ q h, Stage a q (i+1) (i+1) → (next q h).may a)
    (n j v r b : Nat) (u : Stage a v i j) (ij : i ≤ j) (endp : j+n = 10)
    (rem : r = sum (List.range' j n) (a i)) : (scan next d p i t n j v r b).may a := by
  induction n generalizing j v r b with
  | zero =>
    rw [scan]
    have : j = 10 := by omega
    subst j
    exact ok _ _ u.nextRow
  | succ n ih =>
    rw [List.range'_succ,sum_cons] at rem
    have hj : j < 10 := by omega
    have y := tight_upper z s u ij hj t (by omega : a i j ≤ r)
    have k := available_upper z s t n (by omega : i ≤ j+1) (by omega)
    let step := if i = j then 2 else 1
    let x := a i j / step
    let lo := (r - available d p i t n (j+1) + (step-1))/step
    let hi := upper d p i j v r t / step
    have bounds : lo ≤ x ∧ x ≤ hi ∧ x * step = a i j := by
      dsimp only [lo,hi,x,step]
      split
      · rename_i eq
        subst j
        obtain ⟨_,e⟩ := z.even i hj
        omega
      omega
    rw [scan]
    dsimp only
    rw [ite_eq_right (show ¬ hi < lo by omega)]
    apply choice_cover (x:=x) _ _ _ _ bounds.1 (by change x ≤ lo+(hi-lo); omega)
    intro q
    rw [bounds.2.2]
    exact ih _ _ _ _ (u.step ij hj z) (by omega) (by omega) (by omega)

theorem walk_cover (z : Feasible d a) (s : Stage a p i i) (n b) (k : i+n = 10) :
    (walk d n i p b).may a := by
  induction n generalizing i p b with
  | zero =>
    have : i = 10 := by omega
    subst i
    exact s.done
  | succ n ih =>
    rw [walk]
    split
    · have h := cut_gap z s (show b/2%1024 < 1024 from Nat.mod_lt _ (by decide))
      dsimp only
      rw [ite_eq_right (by omega)]
      trivial
    have hi : i < 10 := by omega
    exact scan_cover z s _ (fun q t u => ih u t (by omega))
      _ _ _ _ _ s (Nat.le_refl _) k ((free_eq z s hi).trans (range_tail s hi k))

theorem run_cover (z : Feasible d a) (b) : (run d b).may a :=
  walk_cover z (initial a) _ _ rfl

end Phase2M.Coverage.Packed
