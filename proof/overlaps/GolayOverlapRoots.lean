import Proof.GolayOverlapRelations
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get)

/-! A genuine three-arm center can be listed in any order. Sorting the
three local identifiers preserves the actual limbs and their placement,
even when two or three limbs have equal packed vectors. -/

variable {rs : Grove} {m : Block} {u : Bins} {G : Library} {d p i j x a b c : Nat}
variable {A B C X : Limb} {r : List Limb}

theorem center_sort (hr : [A,B,C] ∈ rs) (eq : army [A,B,C] = u i)
    (va : Actual rs u G d p i a A) (vb : Actual rs u G d p i b B)
    (vc : Actual rs u G d p i c C) :
    RealCenter rs u G d p i (Pool.sort3 a b c) := by
  have ab : [A,B,C].Perm [B,A,C] := .swap _ _ _
  have bc : [A,B,C].Perm [A,C,B] := .cons _ (.swap _ _ _)
  have abc : [A,B,C].Perm [B,C,A] := ab.trans (.cons _ (.swap _ _ _))
  have cab : [A,B,C].Perm [C,A,B] := bc.trans (.swap _ _ _)
  have cba : [A,B,C].Perm [C,B,A] := cab.trans (.cons _ (.swap _ _ _))
  by_cases le : b ≤ a
  · by_cases lo : c ≤ b
    · rw [show Pool.sort3 a b c = (a,b,c) by
          unfold Pool.sort3; simp only [Prod.mk.injEq]; omega]
      exact ⟨A,B,C,va,vb,vc,_,hr,eq,List.Perm.refl _⟩
    by_cases hi : a ≤ c
    · rw [show Pool.sort3 a b c = (c,a,b) by
          unfold Pool.sort3; simp only [Prod.mk.injEq]; omega]
      exact ⟨C,A,B,vc,va,vb,_,hr,eq,cab⟩
    rw [show Pool.sort3 a b c = (a,c,b) by
        unfold Pool.sort3; simp only [Prod.mk.injEq]; omega]
    exact ⟨A,C,B,va,vc,vb,_,hr,eq,bc⟩
  by_cases lo : c ≤ a
  · rw [show Pool.sort3 a b c = (b,a,c) by
        unfold Pool.sort3; simp only [Prod.mk.injEq]; omega]
    exact ⟨B,A,C,vb,va,vc,_,hr,eq,ab⟩
  by_cases hi : b ≤ c
  · rw [show Pool.sort3 a b c = (c,b,a) by
        unfold Pool.sort3; simp only [Prod.mk.injEq]; omega]
    exact ⟨C,B,A,vc,vb,va,_,hr,eq,cba⟩
  rw [show Pool.sort3 a b c = (b,c,a) by
      unfold Pool.sort3; simp only [Prod.mk.injEq]; omega]
  exact ⟨B,C,A,vb,vc,va,_,hr,eq,abc⟩

theorem center_coverage (k : Layout rs m u) (h : accept rs m = true)
    (e : Matches (mult u) p) (t : tagged d p = true) (first : get d 0 = 0)
    (ok : ValidLib G d p) (hi : i < 10) (large : 4 ≤ get d i) :
    ∃ r ∈ (G i).roots, RealCenter rs u G d p i r := by
  have valid := ok i hi large
  rw [digit_degrees k e t (by decide : 0 < 10)] at first
  rw [digit_degrees k e t hi] at large
  obtain ⟨A,B,C,hr,eq⟩ := root_triple k h hi first large
  have ra : RealArm rs u i A := ⟨_,hr,eq,A,by simp,.refl _⟩
  have rb : RealArm rs u i B := ⟨_,hr,eq,B,by simp,.refl _⟩
  have rc : RealArm rs u i C := ⟨_,hr,eq,C,by simp,.refl _⟩
  obtain ⟨a,va⟩ := represent_actual k h e t valid ra
  obtain ⟨b,vb⟩ := represent_actual k h e t valid rb
  obtain ⟨c,vc⟩ := represent_actual k h e t valid rc
  exact ⟨_,represent_root k h e valid hr eq va vb vc,
    center_sort hr eq ⟨valid,ra,va⟩ ⟨valid,rb,vb⟩ ⟨valid,rc,vc⟩⟩

theorem center_army (eq : army r = u i) (perm : r.Perm [A,B,C]) :
    (army [A,B,C]).Perm (u i) := by
  rw [← eq,army,army,List.flatMap_def,List.flatMap_def]
  exact (perm.symm.map Limb.tips).flatten

theorem center_distinct (k : Layout rs m u) (hi : i < 10)
    (eq : army r = u i) (perm : r.Perm [A,B,C]) :
    Apart A B ∧ Apart A C ∧ Apart B C := by
  have nd := nodup_collect (s:=[i])
    (k.cover.nodup_iff.mpr (show tags.Nodup from List.nodup_range)) (by simp) (by simp [hi])
  simp only [collect,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
    List.append_nil] at nd
  exact apart_arms ((center_army eq perm).nodup_iff.mpr nd)

theorem center_occurs (h : accept rs m = true) (act : RealArm rs u i X)
    (hr : r ∈ rs) (eq : army r = u i) (perm : r.Perm [A,B,C]) :
    Occurs X A ∨ Occurs X B ∨ Occurs X C := by
  have cover : (parade rs ++ m).Perm tags := by
    simp only [accept,acceptAt,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact h.1.1.1.2
  have nd := (List.nodup_append.mp (cover.nodup_iff.mpr List.nodup_range)).1
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil X.tips (by
    intro zero
    have len := tips_length X
    rw [zero,List.length_nil] at len
    have := positive X
    omega)
  have mem := act.sub.subset hv
  obtain ⟨s,hs,es,Y,hy,o⟩ := act
  have same := common_root nd hs hr (j:=v) (by rw [es]; exact mem) (by rw [eq]; exact mem)
  rw [same] at hy
  have belongs := perm.subset hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at belongs
  rcases belongs with rfl|rfl|rfl
  · exact .inl o
  · exact .inr (.inl o)
  · exact .inr (.inr o)

theorem center_one_side (vx : Actual rs u G d p i x X)
    (va : Actual rs u G d p i a A) (vb : Actual rs u G d p i b B)
    (vc : Actual rs u G d p i c C) (o : Occurs X A) (ab : Apart A B) (ac : Apart A C) :
    Along (actual rs u G d p) i x a b c := by
  refine ⟨?_,⟨X,B,vx,vb,ab.left o⟩,⟨X,C,vx,vc,ac.left o⟩⟩
  by_cases same : X = A
  · subst A
    exact .inl (vx.2.2.unique va.2.2 vx.1)
  exact .inr ⟨A,X,va,vx,o,same⟩

theorem center_meets (k : Layout rs m u) (ne : i ≠ j) (vx : Actual rs u G d p i x X)
    (va : Actual rs u G d p j a A) (vb : Actual rs u G d p j b B)
    (vc : Actual rs u G d p j c C) (eq : army r = u j) (perm : r.Perm [A,B,C]) :
    AllMeet (actual rs u G d p) i x j a b c (get ((G i).val x) j) := by
  refine ⟨link paired X.tips A.tips,link paired X.tips B.tips,link paired X.tips C.tips,
    ?_,⟨ne,X,A,vx,va,rfl⟩,⟨ne,X,B,vx,vb,rfl⟩,⟨ne,X,C,vx,vc,rfl⟩⟩
  obtain ⟨_,part⟩ := remainder_of_sublist vx.2.1.sub
  obtain ⟨sub,len⟩ := piece_bounds k vx.1.small part
  rw [vx.2.2.2,vec_field k sub len va.1.small,into,links paired X.tips (u j),
    ← link_perm _ _ (center_army eq perm),links paired (army _) X.tips]
  simp [army,link_app,Nat.add_assoc]

theorem root_laws (k : Layout rs m u) (h : accept rs m = true) (e : Matches (mult u) p)
    (t : tagged d p = true) (first : get d 0 = 0) (ok : ValidLib G d p) :
    RootLaws (actual rs u G d p) G d := by
  constructor
  · intro i hi big
    exact center_coverage k h e t first ok hi big
  · rintro i a b c ⟨A,B,C,va,vb,vc,r,_,eq,perm⟩
    obtain ⟨ab,ac,bc⟩ := center_distinct k va.1.small eq perm
    exact ⟨⟨A,va⟩,⟨B,vb⟩,⟨C,vc⟩,⟨A,B,va,vb,ab⟩,⟨B,C,vb,vc,bc⟩,⟨C,A,vc,va,ac.symm⟩⟩
  · rintro i x a b c ⟨X,vx⟩ ⟨A,B,C,va,vb,vc,r,hr,eq,perm⟩
    obtain ⟨ab,ac,bc⟩ := center_distinct k va.1.small eq perm
    rcases center_occurs h vx.2.1 hr eq perm with o|o|o
    · exact .inl (center_one_side vx va vb vc o ab ac)
    · exact .inr (.inl (center_one_side vx vb vc va o bc ab.symm))
    exact .inr (.inr (center_one_side vx vc va vb o ac.symm bc.symm))
  rintro i x j a b c ne ⟨X,vx⟩ ⟨A,B,C,va,vb,vc,r,_,eq,perm⟩
  exact center_meets k ne vx va vb vc eq perm

end Phase2M.Coverage.Packed
