import Proof.GolayOverlapRelations

/-! A real fork has a recorded ordered pair of identifiers. Transport
disjointness, strict descent and exact link counts through that pair. -/
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short

variable {rs : Grove} {m : Block} {u : Bins} {i d p x y z : Nat} {a b c : Limb} {G : Library}

theorem actual_children (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true)
    (n : NonTip G i x) (r : Actual rs u G d p i x a) :
    ∃ y z b c, (y,z) ∈ (G i).splits x ∧
      Actual rs u G d p i y b ∧ Actual rs u G d p i z c ∧
      Apart b c ∧ Under a b ∧ Under a c ∧ a.tips.Perm (b.tips ++ c.tips) := by
  obtain ⟨ok,arm,v⟩ := r
  unfold NonTip at n
  rw [v.size k ok.small arm] at n
  cases a with
  | tip j => simp [Limb.size] at n
  | fork b c =>
    obtain ⟨y,z,vy,vz,mem⟩ := represent_split k h e t ok arm v
    have by' : Actual rs u G d p i y b := ⟨ok,arm.left,vy⟩
    have cz : Actual rs u G d p i z c := ⟨ok,arm.right,vz⟩
    have nd := k.cover.nodup_iff.mpr (show tags.Nodup from List.nodup_range)
    have one : (u i).Nodup := by
      simpa [collect] using nodup_collect (s:=[i]) nd (by simp) (by simp [ok.small])
    have away := Apart.of_fork (arm.sub.nodup one)
    have lb : Under (.fork b c) b := by
      apply Occurs.under_of_lt (.left (.refl _))
      rw [Limb.size]
      exact Nat.lt_add_of_pos_right (positive c)
    have lc : Under (.fork b c) c := by
      apply Occurs.under_of_lt (.right (.refl _))
      rw [Limb.size]
      exact Nat.lt_add_of_pos_left (positive b)
    rcases Nat.le_total z y with le | le
    · rw [Pool.sort2,Nat.max_eq_left le,Nat.min_eq_right le] at mem
      exact ⟨y,z,b,c,mem,by',cz,away,lb,lc,List.Perm.refl _⟩
    rw [Pool.sort2,Nat.max_eq_right le,Nat.min_eq_left le] at mem
    exact ⟨z,y,c,b,mem,cz,by',away.symm,lc,lb,List.perm_append_comm⟩

theorem actual_branch (r : Actual rs u G d p i x a)
    (s : Actual rs u G d p i y b) (v : Actual rs u G d p i z c)
    (away : Apart b c) (lb : Under a b) (lc : Under a c) :
    Branch (actual rs u G d p) i x y z :=
  ⟨⟨b,s⟩,⟨c,v⟩,⟨b,c,s,v,away⟩,⟨a,b,r,s,lb⟩,⟨a,c,r,v,lc⟩⟩

theorem branch_laws (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (G : Library) :
    BranchLaws (actual rs u G d p) G where
  apart_symm := by
    rintro i x y ⟨a,b,r,s,away⟩
    exact ⟨b,a,s,r,away.symm⟩
  meet_symm := by
    rintro i x j y n ⟨ne,a,b,r,s,eq⟩
    exact ⟨Ne.symm ne,b,a,s,r,(links _ _ _).trans eq⟩
  live := by
    rintro i x n ⟨a,r⟩
    obtain ⟨y,z,b,c,mem,s,v,away,lb,lc,_⟩ := actual_children k h e t n r
    exact ⟨y,z,mem,actual_branch r s v away lb lc,True.intro⟩
  apart := by
    rintro i x j n ⟨a,w,r,f,dis⟩
    obtain ⟨y,z,b,c,mem,s,v,away,lb,lc,_⟩ := actual_children k h e t n r
    exact ⟨y,z,mem,actual_branch r s v away lb lc,
      ⟨b,w,s,f,dis.left lb.1⟩,⟨c,w,v,f,dis.left lc.1⟩⟩
  under := by
    rintro i x j n ⟨w,a,f,r,lt⟩
    obtain ⟨y,z,b,c,mem,s,v,away,lb,lc,_⟩ := actual_children k h e t n r
    exact ⟨y,z,mem,actual_branch r s v away lb lc,
      ⟨w,b,f,s,lt.trans lb⟩,⟨w,c,f,v,lt.trans lc⟩⟩
  meet := by
    rintro i x j l q n ⟨ne,a,w,r,f,eq⟩
    obtain ⟨y,z,b,c,mem,s,v,away,lb,lc,part⟩ := actual_children k h e t n r
    rw [link_perm _ _ part,link_add] at eq
    exact ⟨y,z,mem,actual_branch r s v away lb lc,_,_,eq,
      ⟨ne,b,w,s,f,rfl⟩,⟨ne,c,w,v,f,rfl⟩⟩

end Phase2M.Coverage.Packed
