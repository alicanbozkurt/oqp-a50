import Proof.GolayCherryOrbit
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! Replay two certificates extracted from the physical census. These are
concrete negative instances, without a global exhaustion assertion. -/
set_option maxRecDepth 3000
set_option maxHeartbeats 3000000

theorem short_residual {rs : Grove} {m : Block} {n b : Nat}
    {bs : List Block} (e : sameGroups bs (blocks rs m)) {s : Block}
    (hs : s ∈ bs) (small : s.length < 2) (h : acceptAt n b rs m = true) : sel m = sel s := by
  have hl : sel s ∈ (blocks rs m).map sel := e.mem_iff.mp (List.mem_map.mpr ⟨s,hs,rfl⟩)
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hl
  rcases List.mem_cons.mp ht with rfl|u
  · exact eq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp u
  simp only [acceptAt,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_,p⟩,_⟩,sh⟩,_⟩ := h
  have nd := ((slice army hr).trans (List.sublist_append_left _ m)).nodup
    (p.nodup_iff.mpr List.nodup_range)
  have same (i) : i ∈ army r ↔ i ∈ s := by simpa [sel] using congrArg (· = true) (congrFun eq i)
  have le := nd.length_le_of_subset (l₂:=s) (fun _ hi => (same _).mp hi)
  have len : (army r).length = leaves r := by simp [army,leaves,sum,List.length_flatMap,tips_length]
  have := enough r
  rcases (sh r hr).1 with k|k <;> omega

-- 9 groups, zero-based stream row 68532.
def row9 : List Block := [[],[0,1],[2,3],[4,5],[6,7,8,9],[10,11,12,13],[14,15,16,29,33],[17,18,19,30,34],[20,21,22,27,35,37,40],[23,24,25,26,28,31,32,36,38,39,41,42,43,44,45]]
def focus9 : Block := [10,11,12,13]
def flips9 (x y : Nat) : Nat :=
  let table : List (List Nat) := [[0,208,328,424],[208,0,392,360],[328,392,0,240],[424,360,240,0]]
  ((table[focus9.idxOf x]?.getD [])[focus9.idxOf y]?).getD 0

theorem veto9 : veto row9 focus9 flips9 = true := by decide +kernel

theorem reject9 {rs : Grove} {m : Block} (e : sameGroups row9 (blocks rs m)) :
    accept rs m = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have small : sel m = sel [] := short_residual e (by decide) (by decide) h
  have ne : sel m ≠ sel focus9 := by
    intro equal
    have a := congrFun (small.symm.trans equal) 10
    contradiction
  have v : accept rs m = false := veto_transport e ne (by decide) (by decide) (by decide) _ veto9
  exact Bool.noConfusion (v.symm.trans h)

-- 10 groups, zero-based stream row 9705.
def row10 : List Block := [[0],[1,2],[3,4],[5,6,7],[8,9,10],[11,12,13,14,28],[15,16,17,18,29],[19,20,31,34,38],[21,22,32,35,39],[23,24,25,26,27,30,33,36,37,40,41,42,43,44,45]]
def focus10 : Block := [11,12,13,14,28]
def flips10 (x y : Nat) : Nat :=
  let table : List (List Nat) := [[0,400,360,360,152],[400,0,232,232,280],[360,232,0,519,432],[360,232,519,0,432],[152,280,432,432,0]]
  ((table[focus10.idxOf x]?.getD [])[focus10.idxOf y]?).getD 0

theorem veto10 : veto row10 focus10 flips10 = true := by decide +kernel

theorem reject10 {rs : Grove} {m : Block} (e : sameGroups row10 (blocks rs m)) :
    accept rs m = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have small : sel m = sel [0] := short_residual e (by decide) (by decide) h
  have ne : sel m ≠ sel focus10 := by
    intro equal
    have a := congrFun (small.symm.trans equal) 11
    contradiction
  have v : accept rs m = false := veto_transport e ne (by decide) (by decide) (by decide) _ veto10
  exact Bool.noConfusion (v.symm.trans h)

end Phase2M.Coverage
