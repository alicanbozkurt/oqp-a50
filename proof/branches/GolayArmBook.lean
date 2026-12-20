import Proof.GolayArmCheck
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! The entry with no rejection hint is retained verbatim. Every other
entry is subject to both the degree and tree checks. -/
structure Item where
  degree : Nat
  mat : Nat
  first : Nat
  second : Nat

def tagged (d p : Nat) := slots10.all fun i => get d i == line p i % 63
def certified (e : Item) := e.first == 0 ||
  (tagged e.degree e.mat && groupReject e.degree e.mat e.first e.second)
def pending (es : List Item) := (es.filter fun e => e.first == 0).map Item.mat

def Extends (xs ys : List Nat) : Prop :=
  ∀ p ∈ xs, p ∈ ys ∨ ∃ d b c, tagged d p = true ∧ groupReject d p b c = true

theorem attach {xs ys as bs : List Nat} (l : Extends xs as) (r : Extends ys bs) :
    Extends (xs ++ ys) (as ++ bs) := by
  intro p hp
  rcases List.mem_append.mp hp with k|k
  · exact (l p k).imp_left (List.mem_append_left _)
  exact (r p k).imp_left (List.mem_append_right _)

theorem concatCheck {e f : List Item}
    (a : e.all certified = true) (b : f.all certified = true) :
    (e ++ f).all certified = true := by rw [List.all_append,a,b]; rfl

theorem reduceBook {q : Page} {es : List Item} {ys : List Nat}
    (checked : es.all certified = true)
    (rows : (listRows q == es.map Item.mat) = true) (saved : (pending es == ys) = true) :
    Extends (listRows q) ys := by
  rw [eq_of_beq rows,← eq_of_beq saved]
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked e he) with k|k
  · exact .inl (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,k⟩,rfl⟩)
  exact .inr ⟨_,_,_,Bool.and_eq_true_iff.mp k⟩

theorem joinBook {p q : Page} {a b : List Nat}
    (x : Extends (listRows p) a) (y : Extends (listRows q) b) :
    Extends (listRows (p ++ q)) (a ++ b) := by
  rw [listRows,List.flatMap_append]
  exact attach x y

end Phase2M.Coverage.Packed
