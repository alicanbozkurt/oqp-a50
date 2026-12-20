import Proof.GolayRankFloor

/-! EXP-088. The fixed cyclic dual and two small shortening lemmas.
All counts here concern masks on Ye's original 23 coordinates. -/
namespace Phase2M.Ports
open Golay Bound Bound.Short

theorem dual_add {u v : Bits} (a : dual u) (b : dual v) : dual (bx u v) := by
  intro j
  rw [parity_add,a,b]
  rfl

def pivot (i : Fin 11) := bx (row ⟨i.val,by omega⟩) (row 11)

set_option maxHeartbeats 1000000 in
theorem pivot_triangular : ∀ i : Fin 11, ∀ j : Wire, j.val ≤ i.val →
    pivot i j = decide (j.val = i.val) := by decide +kernel

theorem pivot_dual (i : Fin 11) : dual (pivot i) := by
  intro j
  have a := row_diffs ⟨i.val,by omega⟩ j
  have b := row_diffs 11 j
  rw [parity_add] at a b
  unfold pivot
  rw [parity_add]
  exact (show ∀ u v t : Bool, (u ^^ t) = false → (v ^^ t) = false → (u ^^ v) = false
    by decide) _ _ _ a b

theorem dual_self_orthogonal {x : Bits} (hx : dual x) : Orth x := by
  suffices h : ∀ k : Nat, ∀ y, dual y →
      (∀ i : Wire, i.val + k < 11 → y i = false) → dot x y = false from
    fun y hy => h 11 y hy (by intros; omega)
  intro k
  induction k with
  | zero =>
    intro y hy stop
    have : y = emptyW := unique_word (b:=false) hy dual_empty (fun i hi => stop i (by omega))
    rw [this,dot_empty]
  | succ k ih =>
    intro y hy zero
    by_cases big : k ≥ 11
    · exact ih y hy (by intros; omega)
    let a : Fin 11 := ⟨10-k,by omega⟩
    let j : Wire := ⟨10-k,by omega⟩
    have early (i : Wire) (h : i.val+k < 11) (ne : i ≠ j) : i.val+k+1 < 11 := by
      have : i.val ≠ 10-k := fun e => ne (Fin.ext e)
      omega
    cases bit : y j with
    | false =>
      apply ih y hy
      intro i hi
      by_cases eq : i = j
      · rwa [eq]
      exact zero i (early i hi eq)
    | true =>
      have z := ih (bx y (pivot a)) (dual_add hy (pivot_dual a)) (by
        intro i hi
        rw [bx,pivot_triangular a i (by unfold a; simp; omega)]
        by_cases eq : i = j
        · subst i
          rw [bit]
          simp [a,j]
        have ne : i.val ≠ a.val := fun e => eq (Fin.ext e)
        simp [ne,zero i (early i hi eq)])
      rw [dot_second,pivot,dot_second,← parity_dot,← parity_dot,hx,hx] at z
      simpa using z

def Zero (x s : Bits) := ∀ i, s i = true → x i = false

theorem on_bw {x s : Bits} (h : On x s) : bw x ≤ bw s := by
  apply total_le
  intro i
  cases e : s i
  · simp [h i e]
  · cases x i <;> decide

theorem witness {x : Bits} (h : x ≠ emptyW) : ∃ i, x i = true := by
  apply Classical.byContradiction
  intro no
  exact h (funext fun i => Bool.eq_false_iff.mpr (fun t => no ⟨i,t⟩))

theorem two_dual {x y s : Bits} (hx : dual x) (hy : dual y)
    (ax : On x s) (ay : On y s) (nx : x ≠ emptyW) (ny : y ≠ emptyW)
    (small : bw s ≤ 11) : x = y := by
  have dx := (minimal_zero _ hx).resolve_left nx
  have dy := (minimal_zero _ hy).resolve_left ny
  rcases minimal_zero _ (dual_add hx hy) with eq | big
  · funext i
    have h := congrFun eq i
    cases u : x i <;> cases v : y i <;> simp [bx,emptyW,u,v] at h ⊢
  have le : bw (bx x y) + (bw x + bw y) ≤ bw s + bw s := by
    unfold bw
    rw [← total_add, ← total_add, ← total_add]
    apply total_le
    intro i
    cases h : s i with
    | false => simp [bx,ax i h,ay i h]
    | true => unfold bx; cases x i <;> cases y i <;> decide
  omega

def Pins (s : Bits) (k : Nat) := ∃ l : List Wire, l.length ≤ k ∧
  ∀ x, dual x → On x s → (∀ i ∈ l, x i = false) → x = emptyW

theorem pin_one (s : Bits) (h : bw s ≤ 11) : Pins s 1 := by
  by_cases some : ∃ x, dual x ∧ On x s ∧ x ≠ emptyW
  · obtain ⟨x,hx,ax,nx⟩ := some
    obtain ⟨i,hi⟩ := witness nx
    refine ⟨[i],by simp,?_⟩
    intro y hy ay vanish
    apply Classical.byContradiction
    intro ny
    have eq := two_dual hx hy ax ay nx ny h
    rw [eq,vanish i List.mem_cons_self] at hi
    exact Bool.false_ne_true hi
  exact ⟨[],by decide,fun x hx ax _ => Classical.byContradiction fun n => some ⟨x,hx,ax,n⟩⟩

theorem pin_two (s : Bits) (h : bw s ≤ 12) : Pins s 2 := by
  by_cases small : bw s ≤ 11
  · obtain ⟨t,a,b⟩ := pin_one s small
    exact ⟨t,by omega,b⟩
  obtain ⟨i,hi⟩ := witness (x:=s) (fun e => by rw [e,empty_count] at small; omega)
  let t : Bits := fun j => if j = i then false else s j
  have low : bw t ≤ 11 := by
    have z := adjust (fun j => (s j).toNat) (fun j => (t j).toNat) i
      (fun j ne => by simp [t,ne])
    change bw s + (t i).toNat = bw t + (s i).toNat at z
    rw [show t i = false by simp [t],hi] at z
    simp only [Bool.toNat_true,Bool.toNat_false] at z
    omega
  obtain ⟨l,a,b⟩ := pin_one t low
  refine ⟨i::l,by simp; omega,?_⟩
  intro x hx ax vanish
  apply b x hx _ (fun j hj => vanish j (List.mem_cons_of_mem _ hj))
  intro j hj
  by_cases e : j = i
  · subst j; exact vanish _ List.mem_cons_self
  exact ax j (by simpa [t,e] using hj)

end Phase2M.Ports
