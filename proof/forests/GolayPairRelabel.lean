import Proof.GolayCherryExamples
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! Symmetry of the finite predicate under an arbitrary permutation of
the units and independent reversal of their endpoint pairs. -/
structure Pairing (r p : Nat → Nat) : Prop where
  perm : ((List.range 23).map p).Perm (List.range 23)
  ends : ∀ i ∈ List.range 23, (r i = p i ∧ r (23+i) = 23+p i) ∨
    (r i = 23+p i ∧ r (23+i) = p i)
  tags_perm : (tags.map r).Perm tags
  inj : ∀ i j, r i = r j → i = j

def Pull (r : Nat → Nat) (x y : Paint) := ∀ i, y (r i) = x i

theorem pulls {r p : Nat → Nat} (h : Pairing r p) {x y : Paint} (a : Pull r x y)
    (f : Bool → Bool → Nat) (sym : ∀ i j, f i j = f j i) :
    sum (List.range 23) (fun i => f (x i) (x (23+i))) =
    sum (List.range 23) (fun i => f (y i) (y (23+i))) := by
  rw [← sum_perm h.perm (fun i => f (y i) (y (23+i)))]
  unfold sum
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  unfold Pull at a
  simp only [Function.comp_def,← a]
  rcases h.ends _ hi with ⟨e,u⟩|⟨e,u⟩
  · rw [e,u]
  rw [e,u,sym]

theorem from_pull {r p : Nat → Nat} (h : Pairing r p) {x y : Paint} (a : Pull r x y)
    {z} (k : z ≤ 3) (ok : Allowed x z) : Allowed y z := by
  have eq : pairs x = pairs y := pulls h a (fun a b => (a && b).toNat)
    fun i j => by rw [Bool.and_comm]
  have e : pop y = pop x := by
    unfold pop
    rw [← sum_perm h.tags_perm]
    unfold Pull at a
    simp [sum,Function.comp_def,a]
  rw [allowed_iff y z k,e,← eq]
  exact (allowed_iff x z k).mp ok

theorem pull_sel {r p : Nat → Nat} (h : Pairing r p) (s : Block) :
    Pull r (sel s) (sel (s.map r)) := by
  intro i
  simp only [sel,decide_eq_decide]
  exact ⟨fun m => by obtain ⟨j,v,e⟩ := List.mem_map.mp m; exact h.inj j i e ▸ v,
    fun m => List.mem_map.mpr ⟨i,m,rfl⟩⟩

theorem pull_add {r x y a b} (p : Pull r x y) (q : Pull r a b) : Pull r (add x a) (add y b) :=
  fun i => by rw [add,p,q,add]

theorem pull_flip {r p : Nat → Nat} (h : Pairing r p) (bs : List Block) :
    ∀ y ∈ flips (bs.map (List.map r)), ∃ x ∈ flips bs, Pull r x y := by
  induction bs with
  | nil =>
    intro y hy
    have z : y = off := by simpa [flips] using hy
    exact ⟨off,List.mem_cons_self,by rw [z]; exact fun _ => rfl⟩
  | cons u t ih =>
    intro y hy
    rw [List.map_cons,flip_step] at hy
    rcases hy with m|⟨v,k,rfl⟩
    · obtain ⟨x,hx,w⟩ := ih y m
      exact ⟨x,(flip_step _ _ _).mpr (.inl hx),w⟩
    obtain ⟨x,hx,w⟩ := ih v k
    exact ⟨_,(flip_step _ _ _).mpr (.inr ⟨x,hx,rfl⟩),pull_add (pull_sel h _) w⟩

theorem pull_cube {r p : Nat → Nat} (h : Pairing r p) (bs u : List Block)
    (a : cube (flips bs) u = true) :
    cube (flips (bs.map (List.map r))) (u.map (List.map r)) = true := by
  simp only [cube,List.all_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq] at a ⊢
  intro y hy
  obtain ⟨x,hx,w⟩ := pull_flip h bs y hy
  refine ⟨from_pull h w (by decide) (a _ hx).1,?_⟩
  intro s hs
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  have q := (a _ hx).2 _ hv
  have j := pull_add (pull_sel h v) w
  refine ⟨from_pull h j (by decide) q.1,?_⟩
  intro t ht
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ht
  exact from_pull h (pull_add (pull_sel h m) j) (by decide) (q.2 _ hm)


def moveNames (r : Nat → Nat) (rs : Grove) := rs.map (List.map (Limb.rename r))

theorem move_forks (r : Nat → Nat) (a : Limb) :
    (a.rename r).forks = a.forks.map (List.map r) := by
  induction a <;> simp_all [Limb.forks,Limb.rename,rename_tips]

theorem move_ok {r p : Nat → Nat} (h : Pairing r p) {rs : Grove} {m : Block}
    (a : accept rs m = true) : accept (moveNames r rs) (m.map r) = true := by
  simp only [accept,acceptAt,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at a ⊢
  obtain ⟨⟨⟨⟨n,e⟩,k⟩,sh⟩,u⟩ := a
  have eq : parade (moveNames r rs) = (parade rs).map r := by
    simp [parade,moveNames,List.map_flatMap,List.flatMap_map,rename_army]
  refine ⟨⟨⟨⟨by simp [moveNames,n],?_⟩,by rw [moveNames,rename_cost]; exact k⟩,?_⟩,?_⟩
  · rw [eq,← List.map_append]
    exact (e.map r).trans h.tags_perm
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    refine ⟨by simpa [rename_leaves] using (sh x hx).1,?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    rw [rename_size,rename_leaves]
    exact (sh x hx).2 _ hz
  have d : blocks (moveNames r rs) (m.map r) = (blocks rs m).map (List.map r) := by
    simp [blocks,moveNames,List.map_map,Function.comp_def,rename_army]
  have f : moves (moveNames r rs) = (moves rs).map (List.map r) := by
    simp [moves,moveNames,List.map_flatMap,List.flatMap_map,move_forks]
  rw [d,f]
  exact pull_cube h _ _ u

theorem two_orbits {r p : Nat → Nat} (h : Pairing r p) {rs : Grove} {m : Block}
    (q : sameGroups row9 (blocks (moveNames r rs) (m.map r)) ∨
      sameGroups row10 (blocks (moveNames r rs) (m.map r))) : accept rs m = false := by
  apply Bool.eq_false_iff.mpr
  intro a
  have bad : accept (moveNames r rs) (m.map r) = false := q.elim reject9 reject10
  exact Bool.noConfusion (bad.symm.trans (move_ok h a))

end Phase2M.Coverage
