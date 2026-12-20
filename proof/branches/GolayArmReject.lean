import Proof.GolayArmInduction
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

variable {rs : Grove} {m : Block} {u : Bins} {p i d w : Nat} {x y : Block}

theorem forbid_root (k : Layout rs m u) (h : accept rs m = true) (e : Matches (mult u) p)
    (t : tagged d p = true) (hi : i < 10) (big : 4 ≤ (u i).length)
    {n v idx rules} (seeds : buds n v (line p i) idx = true)
    (test : triangle d p i n v (line p i) rules = true)
    (r : List Limb) (hr : r ∈ rs) (eq : army r = u i) : False := by
  have shapeR : shape r := of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 r hr)
  have card : leaves r = (u i).length := by
    rw [← eq]
    simp [leaves,army,List.length_flatMap,tips_length,sum]
  have three : r.length = 3 := by rcases shapeR.1 with z|z <;> omega
  have listed (a) (ha : a ∈ r) : Listed n v (vec u a.tips) := by
    apply limb_listed k h e t hi seeds test
    · rw [← eq]; exact slice Limb.tips ha
    · rw [← card]; exact shapeR.2 a ha
    intro x hx
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨a,ha,hx⟩⟩
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, r = [a,b,c] := by
    cases r with
    | nil => simp at three
    | cons a r =>
      cases r with
      | nil => simp at three
      | cons b r =>
        cases r with
        | nil => simp at three
        | cons c r =>
          have : r = [] := List.eq_nil_of_length_eq_zero (by simpa using three)
          exact ⟨a,b,c,by rw [this]⟩
  have ca := listed a (by simp)
  have cb := listed b (by simp)
  have cc := listed c (by simp)
  have central := shapeR.2 c (by simp)
  rw [card] at central
  obtain ⟨w,wit⟩ := pair_rule test ca cb
  rw [← vec_join] at wit
  have part : ((a.tips++b.tips)++c.tips).Perm (u i) := by
    rw [← eq]
    simp [army,List.append_assoc]
  refine rule_root wit (piece_le k e hi part) ?_ ?_ cc
  · obtain ⟨sub,le⟩ := piece_bounds k hi part
    have len := part.length_eq
    rw [List.length_append,tips_length] at len
    rw [line_size k e hi,vec_size k sub le]
    omega
  rw [← vec_join,vec_perm u part,vec_line e hi]

theorem rejected_slot (k : Layout rs m u) (h : accept rs m = true) (e : Matches (mult u) p)
    (t : tagged d p = true) {b} (a : armReject d p b = true) :
    b%16 < 10 ∧ 4 ≤ (u (b%16)).length ∧ u (b%16) = m ∧ mandatory d = false := by
  simp only [armReject,Bool.and_eq_true_iff,decide_eq_true_eq] at a
  obtain ⟨⟨⟨hi,big⟩,seed⟩,test⟩ := a
  rw [line_size k e hi] at big
  have no := forbid_root k h e t hi big seed test
  refine ⟨hi,big,?_,?_⟩
  · have mem := k.perm.subset (List.mem_map.mpr ⟨b%16,inTen hi,rfl⟩)
    rcases List.mem_cons.mp mem with v|v
    · exact v
    obtain ⟨r,hr,j⟩ := List.mem_map.mp v
    exact False.elim (no r hr j)
  apply Bool.eq_false_iff.mpr
  intro pos
  have forced : sizes u 0 ≤ 1 ∨ 17 < sum slots10 (fun j => Check.cost (sizes u j)) := by
    simp only [mandatory,Bool.or_eq_true_iff,decide_eq_true_eq] at pos
    have eq : sum slots10 (fun j => Check.cost (get d j)) =
        sum slots10 (fun j => Check.cost (sizes u j)) :=
      sum_eq fun j hj => congrArg _ (digit_degrees k e t (Check.mem hj))
    rw [eq,digit_degrees k e t (by decide : 0 < 10)] at pos
    exact pos
  obtain ⟨r,hr,j⟩ := genuine_large h k forced hi big
  exact no r hr j

theorem arm_sound (t : tagged d p = true) {b c} (bad : groupReject d p b c = true) :
    ¬ Realized p := by
  rintro ⟨rs,m,u,h,k,e⟩
  obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨hi,big,ui,neg⟩ := rejected_slot k h e t a
  rw [neg,Bool.false_or,Bool.and_eq_true_iff,bne_iff_ne] at r
  obtain ⟨hj,_,uj,_⟩ := rejected_slot k h e t r.2
  have nd := nodup_collect (s:=[b%16,c%16])
    (k.cover.nodup_iff.mpr (show tags.Nodup from List.nodup_range)) (by simp [r.1])
    (by simp [hi,hj])
  simp only [collect,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,ui,uj] at nd
  rw [ui] at big
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil m (by intro z; simp [z] at big)
  exact (List.nodup_append.mp nd).2.2 x hx x hx rfl

theorem shrink {l r : List Nat} (s : Extends l r) (x : ∃ p ∈ l, Realized p) :
    ∃ p ∈ r, Realized p := by
  obtain ⟨p,hp,a⟩ := x
  rcases s _ hp with j|⟨_,_,_,t,k⟩
  · exact ⟨p,j,a⟩
  exact False.elim (arm_sound t k a)

end Phase2M.Coverage.Packed
