import Proof.GolayArmCuts
import Proof.GolayArmRules
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

variable {rs : Grove} {m : Block} {u : Bins} {p i d w : Nat} {x y : Block}
variable {n v idx rules : Nat}

theorem remainder_of_sublist {s t : Block} (h : s.Sublist t) : ∃ y, (s++y).Perm t := by
  induction h with
  | slnil => exact ⟨[],.nil⟩
  | @cons l r a _ ih =>
    obtain ⟨y,q⟩ := ih
    exact ⟨a::y,List.perm_middle.trans (.cons a q)⟩
  | cons_cons a _ ih =>
    obtain ⟨y,q⟩ := ih
    exact ⟨y,.cons a q⟩

theorem piece_bounds (k : Layout rs m u) (hi : i < 10) (part : (x++y).Perm (u i)) :
    x ⊆ tags ∧ x.length ≤ 46 := by
  have le := slot_bound k hi
  have q := part.length_eq
  rw [List.length_append] at q
  exact ⟨fun _ hx => slot_sub k hi (part.subset (List.mem_append_left _ hx)),by omega⟩

theorem piece_le (k : Layout rs m u) (e : Matches (mult u) p) (hi : i < 10)
    (part : (x++y).Perm (u i)) (j) (hj : j < 10) :
    get (vec u x) j ≤ get (line p i) j := by
  obtain ⟨sub,le⟩ := piece_bounds k hi part
  rw [vec_field k sub le hj,line_cell _ _ _ hj,e _ _ hi hj,mult,← link_perm _ _ part,link_add]
  exact Nat.le_add_right _ _

theorem limb_listed (k : Layout rs m u) (h : accept rs m = true) (e : Matches (mult u) p)
    (t : tagged d p = true) (hi : i < 10) (seeds : buds n v (line p i) idx = true)
    (test : triangle d p i n v (line p i) rules = true)
    (a : Limb) (sub : a.tips.Sublist (u i)) (small : 2*a.size ≤ (u i).length)
    (mv : ∀ y ∈ a.forks, y ∈ moves rs) : Listed n v (vec u a.tips) := by
  induction a with
  | tip j =>
    obtain ⟨y,q⟩ := remainder_of_sublist sub
    have hg : j ∈ tags := (piece_bounds k hi q).1 List.mem_cons_self
    obtain ⟨z,hz,r,l⟩ := vec_unit k hg
    rw [Limb.tips,r]
    apply seed_listed seeds hz
    have m := piece_le k e hi q z (Check.mem hz)
    obtain ⟨f,g⟩ := piece_bounds k hi q
    rw [vec_field k f g (Check.mem hz)] at m
    exact l ▸ m
  | fork a b ih jh =>
    rw [Limb.tips] at sub ⊢
    rw [Limb.forks] at mv
    rw [Limb.size] at small
    have ma := ih ((List.sublist_append_left _ _).trans sub) (by omega)
      (fun _ hx => mv _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
    have mb := jh ((List.sublist_append_right _ _).trans sub) (by omega)
      (fun _ hx => mv _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
    obtain ⟨y,q⟩ := remainder_of_sublist sub
    obtain ⟨w,ok⟩ := pair_rule test ma mb
    rw [← vec_join] at ok
    apply rule_close ok (piece_le k e hi q)
    · obtain ⟨f,g⟩ := piece_bounds k hi q
      rw [vec_size k f g,line_size k e hi,List.length_append,tips_length,tips_length]
      exact small
    intro r hr
    have aeq := vec_perm u q
    rw [vec_join,vec_line e hi] at aeq
    rw [← aeq,Nat.add_sub_cancel_left]
    exact both_sides k h e t hi (mv _ List.mem_cons_self) q hr

end Phase2M.Coverage.Packed
