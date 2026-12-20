import Proof.GolayArmCompare
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

/-! A pendant side is represented by its number of links into every
group. The representation is additive, including both stubs of a loop. -/
abbrev Bins := Short.Slots
def into (u : Bins) (x : Block) (j : Nat) := link paired x (u j)
def vec (u : Bins) (x : Block) := code (slots10.map (into u x))

theorem code_line (x n : Nat) :
    code ((List.range n).map (get x)) = x % 64^n := by
  induction n generalizing x with
  | zero => simp [code,Nat.mod_one]
  | succ n ih =>
    have shift : get x ∘ Nat.succ = get (x/64) := by
      funext k
      simp only [Function.comp_apply,Check.get,Nat.pow_succ',Nat.div_div_eq_div_mul]
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,shift,code,ih,Nat.pow_succ']
    have h := Nat.mod_add_div (x % (64*64^n)) 64
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),Nat.mod_mul_right_div_self] at h
    simpa [Check.get] using h

theorem code_plus (s : List Nat) (f g : Nat → Nat) :
    code (s.map fun j => f j + g j) = code (s.map f) + code (s.map g) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.map_cons,code,ih]
    omega

theorem vec_join (u : Bins) (x y : Block) : vec u (x++y) = vec u x + vec u y := by
  unfold vec
  rw [← code_plus]
  exact congrArg code (List.map_congr_left fun _ _ => link_add _ _ _ _)

theorem vec_perm (u : Bins) {x y : Block} (p : x.Perm y) : vec u x = vec u y :=
  congrArg code (List.map_congr_left fun _ _ => link_perm _ _ p)

variable {rs : Grove} {m : Block} {u : Bins} {p x i j : Nat}

theorem vec_line (e : Matches (mult u) p) (hi : i < 10) : vec u (u i) = line p i := by
  have r : slots10.map (into u (u i)) = (List.range 10).map (get (line p i)) := by
    apply List.map_congr_left
    intro j hj
    have hj' := Check.mem hj
    rw [line_cell _ _ _ hj',e _ _ hi hj']; rfl
  rw [vec,r,code_line,Nat.mod_eq_of_lt (show line p i < 64^10 by exact Nat.mod_lt _ (by decide))]

theorem part_sum (k : Layout rs m u) {x : Block} (sub : x ⊆ tags) :
    sum slots10 (into u x) = x.length := by
  unfold into
  rw [← collect_link,links,link_perm _ _ k.cover,links,paired_degree sub]

theorem vec_field (k : Layout rs m u) {x : Block} (sub : x ⊆ tags) (h : x.length ≤ 46)
    (hj : j < 10) : get (vec u x) j = into u x j := by
  apply code_get _ 10 _ hj
  intro l hl
  have q := single_term (inTen hl) (into u x)
  rw [part_sum k sub] at q
  omega

theorem vec_size (k : Layout rs m u) {x : Block} (sub : x ⊆ tags) (h : x.length ≤ 46) :
    vec u x % 63 = x.length := by
  have eq : sum slots10 (into u x) = x.length := part_sum k sub
  have modEq (s : List Nat) (f : Nat → Nat) : code (s.map f) % 63 = sum s f % 63 := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [List.map_cons,code,sum_cons]
      omega
  rw [vec,modEq,eq,Nat.mod_eq_of_lt (by omega)]

theorem slot_sub (k : Layout rs m u) (hi : i < 10) : u i ⊆ tags :=
  fun _ hx => k.cover.subset (in_collect (inTen hi) hx)

theorem slot_bound (k : Layout rs m u) (hi : i < 10) : (u i).length ≤ 46 :=
  group_cap k.ok (layout_total k) i hi

theorem line_size (k : Layout rs m u) (e : Matches (mult u) p) (hi : i < 10) :
    line p i % 63 = (u i).length := by
  rw [← vec_line e hi,vec_size k (slot_sub k hi) (slot_bound k hi)]

set_option maxHeartbeats 800000 in
theorem vec_unit (k : Layout rs m u) (sub : x ∈ tags) :
    ∃ j ∈ slots10, vec u [x] = 64^j ∧ into u [x] j = 1 := by
  have l := part_sum k (show [x] ⊆ tags from by simpa)
  have aux (t : List Nat) (f : Nat → Nat) (z : sum t f = 0) : code (t.map f) = 0 := by
    induction t with
    | nil => rfl
    | cons a t ih =>
      rw [sum_cons] at z
      rw [List.map_cons,code,ih (by omega)]
      omega
  have go (n : Nat) (f : Nat → Nat) (z : sum (List.range n) f = 1) :
      ∃ j < n, code ((List.range n).map f) = 64^j ∧ f j = 1 := by
    induction n generalizing f with
    | zero => change 0=1 at z; exact Nat.noConfusion z
    | succ n ih =>
      rw [List.range_succ_eq_map,sum_cons] at z
      rw [List.range_succ_eq_map,List.map_cons,List.map_map,code]
      have b : sum (List.map Nat.succ (List.range n)) f = sum (List.range n) (f ∘ Nat.succ) := by
        simp [sum]
      rw [b] at z
      by_cases e : f 0 = 1
      · exact ⟨0,by omega,by rw [e,aux _ _ (by omega)],e⟩
      obtain ⟨j,hj,y,q⟩ := ih (f ∘ Nat.succ) (by omega)
      exact ⟨j+1,by omega,by rw [y,Nat.pow_succ'];omega,q⟩
  obtain ⟨j,hj,r⟩ := go 10 _ l
  exact ⟨j,inTen hj,r⟩

end Phase2M.Coverage.Packed
