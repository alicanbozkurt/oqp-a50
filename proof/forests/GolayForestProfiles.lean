import Proof.GolayRankCaps
namespace Phase2M.Coverage
open Golay Bound Bound.Short Phase2M.Components Phase2M.Omission

/-! Sorted degree coordinates. The first group in the ten-group case
is exempt from the charge, even if the remainder is elsewhere. -/
def degrees : Nat → Nat → Nat → Nat → List (List Nat)
  | 0, _, rem, _ => if rem = 0 then [[]] else []
  | n+1, lo, rem, b =>
    let hi := rem / (n+1)
    (List.range' lo (hi+1-lo)).flatMap fun d =>
      if Bound.Check.cost d ≤ b then
        (degrees n d (rem-d) (b-Bound.Check.cost d)).map (d::·)
      else []

def nine := degrees 9 2 46 17
def ten := (List.range' 1 4).flatMap fun d =>
  (degrees 9 (max d 2) (46-d) 17).map (d::·)

theorem degrees_cover (ds : (List Nat)) (lo rem b : Nat) (s : ds.Pairwise (· ≤ ·))
    (small : ∀ d ∈ ds, lo ≤ d) (tot : sum ds id = rem) (cheap : sum ds Bound.Check.cost ≤ b) :
    ds ∈ degrees ds.length lo rem b := by
  induction ds generalizing lo rem b with
  | nil =>
    have : rem = 0 := tot.symm
    simp [degrees,this]
  | cons d ds ih =>
    obtain ⟨m,sorted⟩ := List.pairwise_cons.mp s
    rw [List.length_cons,degrees]
    have high : d ≤ rem / (ds.length + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega),← tot,← List.length_cons,← constant_sum]
      apply sum_le
      intro i hi
      rcases List.mem_cons.mp hi with e|e
      · subst i; exact Nat.le_refl _
      exact m i e
    have low := small d List.mem_cons_self
    rw [sum_cons,id] at tot
    rw [sum_cons] at cheap
    refine List.mem_flatMap.mpr ⟨d,List.mem_range'.mpr ⟨d-lo,?_,?_⟩,?_⟩
    · exact Nat.sub_lt_sub_right low (Nat.lt_succ_of_le high)
    · omega
    rw [ite_eq_left (by omega : Bound.Check.cost d ≤ b)]
    exact List.mem_map.mpr ⟨ds,ih d _ _ sorted m (by omega) (by omega),rfl⟩

theorem sort_list (l : (List Nat)) : ∃ ds : (List Nat), ds.Perm l ∧ ds.Pairwise (· ≤ ·) := by
  let cmp := fun i j : Nat => decide (i ≤ j)
  have a : ∀ i j k, cmp i j = true → cmp j k = true → cmp i k = true := by
    simp only [cmp,decide_eq_true_eq]; omega
  have b : ∀ i j, (cmp i j || cmp j i) = true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; omega
  exact ⟨_,List.mergeSort_perm l cmp,by simpa [cmp] using List.pairwise_mergeSort a b l⟩

theorem whole_sizes {rs : Grove} {m : (List Nat)} (h : accept rs m = true) :
    (rs.map leaves).length = 9 ∧ (∀ d ∈ rs.map leaves, 2 ≤ d) ∧
    sum (rs.map leaves) id + m.length = 46 ∧ sum (rs.map leaves) Bound.Check.cost ≤ 17 := by
  simp only [accept,acceptAt,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨n,p⟩,b⟩,sh⟩,_⟩ := h
  refine ⟨by simpa using n,?_,?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    have := enough r
    rcases (sh r hr).1 with a|a <;> omega
  · have e : (parade rs).length = sum (rs.map leaves) id := by
      simp [parade,army,List.length_flatMap,tips_length,sum,leaves,Function.comp_def]
    rw [← e,← List.length_append,p.length_eq]
    exact List.length_range
  simp [sum,Function.comp_def]
  exact b

theorem degree_coverage {rs : Grove} {m : (List Nat)} (h : accept rs m = true) :
    (m = [] ∧ ∃ ds ∈ nine, ds.Perm (rs.map leaves)) ∨
    (m ≠ [] ∧ ∃ ds ∈ ten, ds.Perm (m.length :: rs.map leaves)) := by
  obtain ⟨l,k,t,b⟩ := whole_sizes h
  by_cases z : m = []
  · obtain ⟨ds,p,s⟩ := sort_list (rs.map leaves)
    have u := degrees_cover ds 2 46 17 s (fun _ i => k _ (p.subset i))
      (by rw [sum_perm p]; simpa [z] using t) (by rw [sum_perm p]; exact b)
    rw [p.length_eq,l] at u
    exact .inl ⟨z,_,u,p⟩
  obtain ⟨ds,p,s⟩ := sort_list (m.length :: rs.map leaves)
  have n := p.length_eq
  rw [List.length_cons,l] at n
  cases ds with
  | nil => contradiction
  | cons d ds =>
    have e : ds.length = 9 := by simpa using n
    obtain ⟨mn,ss⟩ := List.pairwise_cons.mp s
    have min (i) (hi : i ∈ d::ds) : d ≤ i := by
      rcases List.mem_cons.mp hi with rfl|v
      · exact Nat.le_refl _
      exact mn _ v
    have f : d ≤ m.length := min _ (p.mem_iff.mpr List.mem_cons_self)
    have a : sum (d::ds) id = 46 := by rw [sum_perm p,sum_cons,id,Nat.add_comm,t]
    have high : d ≤ 4 := by
      have le : sum (d::ds) (fun _ => d) ≤ sum (d::ds) id := sum_le min
      rw [a,constant_sum,n] at le
      omega
    have y : 0 < m.length := List.length_pos_iff.mpr z
    have low : 1 ≤ d := by
      rcases List.mem_cons.mp (p.subset List.mem_cons_self) with r|r
      · omega
      have := k d r
      omega
    have left : ∀ i ∈ ds, max d 2 ≤ i := by
      intro i hi
      have q := mn i hi
      by_cases v : m.length = d
      · rw [v] at p
        exact Nat.max_le.mpr ⟨q,k _ (p.cons_inv.subset hi)⟩
      rcases List.mem_cons.mp (p.subset List.mem_cons_self) with r|r
      · omega
      have := k d r
      omega
    have budget : sum ds Bound.Check.cost ≤ 17 := by
      have eq := sum_perm p Bound.Check.cost
      rw [sum_cons,sum_cons] at eq
      have le : Bound.Check.cost m.length ≤ Bound.Check.cost d := by
        unfold Bound.Check.cost
        (repeat' split) <;> omega
      omega
    rw [sum_cons,id] at a
    have u := degrees_cover ds (max d 2) (46-d) 17 ss left (by omega) budget
    rw [e] at u
    exact .inr ⟨z,_,List.mem_flatMap.mpr ⟨d,List.mem_range'.mpr ⟨d-1,by omega,by omega⟩,
      List.mem_map.mpr ⟨ds,u,rfl⟩⟩,p⟩

end Phase2M.Coverage
