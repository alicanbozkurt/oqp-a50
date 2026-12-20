import Proof.GolayCutStatistics
namespace Phase2M.Coverage
variable {goal credit : Nat}
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission
variable {g : Net} {l : Block} {s m : List Nat} {k : Nat}

/-! All whole-group flips and all pairs of actual descendant cuts. -/
def add (x y : Paint) : Paint := fun i => x i ^^ y i
def off : Paint := fun _ => false

theorem dark (g : Net) : Painted g 0 off := by
  refine ⟨off,?_,fun _ _ => rfl⟩
  exact Nat.le_of_eq (sum0 (zeros g))

theorem mix {u v : Paint} {n} (a : Painted g k u) (b : Painted g n v) :
    Painted g (k+n) (add u v) := by
  obtain ⟨f,c,h⟩ := a
  obtain ⟨j,w,p⟩ := b
  exact ⟨_,Nat.le_trans (cut_xor (zeros g) f j) (Nat.add_le_add c w),
    fun i hi => by rw [add,h _ hi,p _ hi]⟩

def flips : List Block → List Paint
  | [] => [off]
  | b::bs =>
    let r := flips bs
    r ++ r.map (add (sel b))

theorem flip_paths (u : List Block) (h : ∀ s ∈ u, Painted g 0 (sel s)) :
    ∀ x ∈ flips u, Painted g 0 x := by
  induction u with
  | nil => simpa [flips] using dark g
  | cons a t ih =>
    have q := ih (fun _ hi => h _ (List.mem_cons_of_mem a hi))
    intro x hx
    rcases List.mem_append.mp hx with m|k
    · exact q x m
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp k
    exact mix (h a List.mem_cons_self) (q y j)

def blocks (rs : List (List Limb)) (r : List Nat) := r :: rs.map army
def moves (rs : List (List Limb)) := rs.flatMap (List.flatMap Limb.forks)

def cube (f : List Paint) (u : List Block) : Bool :=
  f.all fun x =>
    decide (Allowed x 0) && u.all fun a =>
      let y := add (sel a) x
      decide (Allowed y 1) && u.all fun b =>
        decide (Allowed (add (sel b) y) 2)

theorem all_pairs (d : Board goal credit g l) (bs u : List Block)
    (w : ∀ s ∈ bs, Painted g 0 (sel s)) (h : ∀ s ∈ u, Painted g 1 (sel s)) :
    cube (flips bs) u = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have p := flip_paths bs w x hx
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (passed d p),List.all_eq_true.mpr ?_⟩
  intro a ha
  have j := mix (h a ha) p
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (passed d j),List.all_eq_true.mpr ?_⟩
  intro b hb
  exact decide_eq_true (passed d (mix (h b hb) j))

theorem cube_of_forest {rs : List (List Limb)} {rest : V → Nat} (d : Board goal credit g l)
    (p : (parade rs ++ m).Perm tags)
    (h : Forest goal credit g (rs.map (List.map (Limb.rename (source (ones g))))) rest)
    (c : ∀ j, (m.map (source (ones g))).count j = rest j) :
    cube (flips (blocks rs m)) (moves rs) = true := by
  have nd := List.nodup_append.mp (p.nodup_iff.mpr List.nodup_range)
  have whole (r) (hr : r ∈ rs) := root_paint d
    (h.rooted _ (List.mem_map.mpr ⟨r,hr,rfl⟩)).1
    ((slice army hr).nodup nd.1)
    (fun _ hi => p.subset (List.mem_append_left _ ((slice army hr).subset hi)))
  apply all_pairs d
  · intro s hs
    rcases List.mem_cons.mp hs with rfl|k
    · apply lift_paint d nd.2.1 (fun _ hi => p.subset (List.mem_append_right _ hi))
      rw [funext c]
      exact h.remaining
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp k
    exact (whole _ hr).1
  intro s hs
  obtain ⟨r,hr,u⟩ := List.mem_flatMap.mp hs
  exact (whole _ hr).2 s u

end Phase2M.Coverage
