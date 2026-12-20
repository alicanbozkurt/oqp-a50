import Proof.GolayCherryCut
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! The cells of a particular row can appear in any order. Within a cell
the order of labels is immaterial. -/
def sameGroups (bs cs : List Block) := (bs.map sel).Perm (cs.map sel)

theorem flip_step (a : Block) (s : List Block) (x : Paint) :
    x ∈ flips (a::s) ↔ x ∈ flips s ∨ ∃ y ∈ flips s, add (sel a) y = x := by
  rw [flips,List.mem_append,List.mem_map]

theorem flip_transport (bs cs : List Block) (e : sameGroups bs cs) :
    ∀ x ∈ flips bs, x ∈ flips cs := by
  let gen : List Paint → List Paint := List.foldr (fun y r => r ++ r.map (add y)) [off]
  have same (u : List Block) : gen (u.map sel) = flips u := by
    induction u with
    | nil => rfl
    | cons a t ih =>
      change gen (t.map sel) ++ (gen (t.map sel)).map _ = _
      rw [ih,flips]
  have step (a : Paint) (t : List Paint) (x) :
      x ∈ gen (a::t) ↔ x ∈ gen t ∨ ∃ y ∈ gen t, add a y = x :=
    List.mem_append.trans (or_congr_right List.mem_map)
  rw [← same,← same]
  unfold sameGroups at e
  suffices ∀ u v : List Paint, u.Perm v → ∀ x ∈ gen u, x ∈ gen v from this _ _ e
  intro u v p
  induction p with
  | nil => exact fun _ h => h
  | cons a _ ih =>
    intro x h
    rw [step] at h ⊢
    rcases h with m|⟨y,m,rfl⟩
    · exact .inl (ih _ m)
    exact .inr ⟨y,ih _ m,rfl⟩
  | swap a b t =>
    intro x h
    rw [step] at h ⊢
    rcases h with m|⟨y,m,rfl⟩
    · rw [step] at m
      rcases m with q|⟨y,q,rfl⟩
      · exact .inl ((step _ _ _).mpr (.inl q))
      exact .inr ⟨y,(step _ _ _).mpr (.inl q),rfl⟩
    rw [step] at m
    rcases m with q|⟨z,q,rfl⟩
    · exact .inl ((step _ _ _).mpr (.inr ⟨y,q,rfl⟩))
    refine .inr ⟨_,(step _ _ _).mpr (.inr ⟨z,q,rfl⟩),?_⟩
    funext i
    simp [add,Bool.xor_left_comm]
  | trans _ _ ih jh => exact fun _ hx => jh _ (ih _ hx)

theorem veto_transport {rs : Grove} {m : Block} {n b : Nat}
    {bs : List Block} {l : Block} (e : sameGroups bs (blocks rs m))
    (rm : sel m ≠ sel l) (mem : l ∈ bs) (k : 4 ≤ l.length) (nd : l.Nodup)
    (w : Nat → Nat → Nat) (bad : veto bs l w = true) : acceptAt n b rs m = false := by
  have hl : sel l ∈ (blocks rs m).map sel := e.mem_iff.mp (List.mem_map.mpr ⟨l,mem,rfl⟩)
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp hl
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ((List.mem_cons.mp hs).resolve_left (by
    intro h; subst s; exact rm eq))
  have same (i) : i ∈ army r ↔ i ∈ l := by simpa [sel] using congrArg (· = true) (congrFun eq i)
  have le := nd.length_le_of_subset (l₂:=army r) (fun _ hi => (same _).mpr hi)
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨x,hx,y,hy,ne,mv⟩ := root_twins h hr (Nat.le_trans k le)
  have p := List.all_eq_true.mp (List.all_eq_true.mp bad x ((same _).mp hx)) y ((same _).mp hy)
  have test := (Bool.and_eq_true_iff.mp h).2
  have a := flip_transport _ _ e _ (flip_mem _ (w x y))
  have q := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp test _ a)).2 _ mv)).1
  simp [ne,q] at p

end Phase2M.Coverage
