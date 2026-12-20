import Proof.GolayArmActual
import Proof.GolayOverlapDomain

/-! A valid pool contains every actual arm and its actual child and root choices. -/
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

def Represent (u : Bins) (_i : Nat) (g : Pool) (a : Limb) (x : Nat) : Prop :=
  x < g.n ∧ g.val x = vec u a.tips

variable {rs : Grove} {m : Block} {u : Bins} {i d p x y z : Nat} {a b c : Limb} {g : Pool}

theorem Pool.val_lt (g : Pool) (x : Nat) : g.val x < radix :=
  Nat.mod_lt _ (by decide)

theorem Represent.val_lt (r : Represent u i g a x) : vec u a.tips < radix :=
  r.2 ▸ g.val_lt x

theorem Represent.size (v : Represent u i g a x) (k : Layout rs m u)
    (hi : i < 10) (r : RealArm rs u i a) : g.val x % 63 = a.size := by
  obtain ⟨_,part⟩ := remainder_of_sublist r.sub
  obtain ⟨sub,le⟩ := piece_bounds k hi part
  rw [v.2,vec_size k sub le,tips_length]

theorem Represent.unique (v : Represent u i g a x) (w : Represent u i g a y)
    (ok : ValidPool d p i g) : x = y := ok.unique x y v.1 w.1 (v.2.trans w.2.symm)

theorem represent_merge (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (ok : ValidPool d p i g)
    (r : RealArm rs u i (.fork a b)) (vx : Represent u i g a x) (vy : Represent u i g b y) :
    ∃ z, Represent u i g (.fork a b) z ∧ Pool.sort2 x y ∈ g.splits z := by
  have hi := ok.small
  have q : g.val x + g.val y = vec u (Limb.fork a b).tips := by
    rw [vx.2,vy.2,Limb.tips,vec_join]
  obtain ⟨l,part⟩ := remainder_of_sublist r.sub
  have rule := ok.merge x y vx.1 vy.1
  dsimp only at rule
  rw [q] at rule
  obtain ⟨sub,le⟩ := piece_bounds k hi part
  have small : 2 * (vec u (Limb.fork a b).tips % 63) ≤ line p i % 63 := by
    rw [vec_size k sub le,tips_length,line_size k e hi]
    exact r.small h
  have mv := r.moves _ List.mem_cons_self
  have sides (w : Nat) (hw : w < 1024) :
      broken d p i (vec u (Limb.fork a b).tips) w = false ∧
      broken d p i (line p i - vec u (Limb.fork a b).tips) w = false := by
    have eq := vec_perm u part
    rw [vec_join,vec_line e hi] at eq
    rw [← eq,Nat.add_sub_cancel_left]
    exact both_sides k h e t hi mv part hw
  obtain ⟨z,hz,eq,mem⟩ := rule (piece_le k e hi part) small sides
  exact ⟨z,⟨hz,eq⟩,mem⟩

theorem represent_actual (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (ok : ValidPool d p i g)
    (r : RealArm rs u i a) : ∃ x, Represent u i g a x := by
  induction a with
  | tip j =>
    obtain ⟨y,q⟩ := remainder_of_sublist r.sub
    obtain ⟨sub,le⟩ := piece_bounds k ok.small q
    have hg : j ∈ tags := sub List.mem_cons_self
    obtain ⟨z,hz,v,l⟩ := vec_unit k hg
    change Listed g.n g.vals (vec u [j])
    rw [v]
    apply seed_listed ok.buds hz
    have b := piece_le k e ok.small q z (Check.mem hz)
    rw [vec_field k sub le (Check.mem hz)] at b
    exact l ▸ b
  | fork a b ih jh =>
    obtain ⟨x,vx⟩ := ih r.left
    obtain ⟨y,vy⟩ := jh r.right
    obtain ⟨z,vz,_⟩ := represent_merge k h e t ok r vx vy
    exact ⟨z,vz⟩

theorem represent_split (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (ok : ValidPool d p i g)
    (r : RealArm rs u i (.fork a b)) (v : Represent u i g (.fork a b) z) :
    ∃ x y, Represent u i g a x ∧ Represent u i g b y ∧ Pool.sort2 x y ∈ g.splits z := by
  obtain ⟨x,vx⟩ := represent_actual k h e t ok r.left
  obtain ⟨y,vy⟩ := represent_actual k h e t ok r.right
  obtain ⟨w,vw,mem⟩ := represent_merge k h e t ok r vx vy
  rw [vw.unique v ok] at mem
  exact ⟨x,y,vx,vy,mem⟩

theorem represent_root (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (ok : ValidPool d p i g)
    (hr : [a,b,c] ∈ rs) (he : army [a,b,c] = u i)
    (vx : Represent u i g a x) (vy : Represent u i g b y) (vz : Represent u i g c z) :
    Pool.sort3 x y z ∈ g.roots := by
  have hi := ok.small
  have central := (real_shape h hr).2 c (by simp)
  rw [real_leaves he] at central
  have part : ((a.tips++b.tips)++c.tips).Perm (u i) := by
    rw [← he]
    simp [army,List.append_assoc]
  have rule := ok.root x y z vx.1 vy.1 vz.1
  dsimp only at rule
  rw [vx.2,vy.2,vz.2,← vec_join] at rule
  apply rule (piece_le k e hi part)
  · obtain ⟨sub,le⟩ := piece_bounds k hi part
    have len := part.length_eq
    rw [List.length_append,tips_length] at len
    rw [line_size k e hi,vec_size k sub le]
    omega
  rw [← vec_join,vec_perm u part,vec_line e hi]

end Phase2M.Coverage.Packed
