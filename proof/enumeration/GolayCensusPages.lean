import Proof.GolayCensusWalk
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

structure Record where
  degree : Nat
  hints : Nat
  weight : Nat

abbrev Page := List Record
def Record.valid (q : Record) := (run q.degree q.hints).weight == q.weight
def ready (p : Page) := p.all Record.valid

theorem ready_append (p q : Page) : ready (p ++ q) = (ready p && ready q) := List.all_append
theorem combine {p q : Page} (h : ready p = true) (k : ready q = true) : ready (p ++ q) = true := by
  rw [ready_append,h,k]; rfl
theorem ready_list (l : List Page) (h : ∀ p ∈ l, ready p = true) : ready l.flatten = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatten_cons,ready_append,h a List.mem_cons_self,
      ih (fun p hp => h p (List.mem_cons_of_mem a hp))]
    rfl

end Phase2M.Coverage.Packed
