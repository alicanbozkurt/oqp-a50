import Proof.GolayPivotCover

/-! EXP-088. A capacity inequality for a simultaneous interval of outputs.
Encode extra Pauli bits only at the selected pivots and shortened supports. -/
namespace Phase2M.Ports
open Golay Bound Bound.Short Phase2M.Omission

def testWires (s : Bits) := wires.filter s

theorem test_count (s : Bits) : (testWires s).length = bw s := by
  suffices ∀ (l : List Wire), (l.filter s).length = over l (fun i => (s i).toNat) from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases e : s i <;> simp [e,ih,over,Nat.add_comm]

theorem test_mem {s : Bits} {i} : i ∈ testWires s ↔ s i = true :=
  ⟨fun h => (List.mem_filter.mp h).2,fun h => List.mem_filter.mpr ⟨List.mem_finRange _,h⟩⟩

theorem append_code {k : Nat} {R : Bits → Bits → Prop} (c : Code k R)
    (l : List Wire) (f : Bits → Bits) : Code (k+l.length)
      (fun u v => R u v ∧ ∀ i ∈ l, bx (f u) (f v) i = false) := by
  induction l with
  | nil => exact c.imp (by simp)
  | cons a t ih =>
    rw [List.length_cons,← Nat.add_assoc]
    apply (ih.bit (fun u => f u a)).imp
    rintro u v ⟨⟨r,h⟩,e⟩
    refine ⟨r,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · simp [bx,e]
    exact h j hj

theorem join_nonzero {p : Pa} (h : 0 < wt p) (a : Xs p = emptyW) (b : Zs p = emptyW) : False := by
  have k : wt p = 0 := by
    apply total_zero
    intro i
    change (Xs p i || Zs p i).toNat = 0
    rw [a,b]
    rfl
  omega

def first11 : List Wire := (List.finRange 11).map (fun i => ⟨i.val,by omega⟩)
theorem first11_mem (i : Wire) (h : i.val < 11) : i ∈ first11 :=
  List.mem_map.mpr ⟨⟨i.val,h⟩,List.mem_finRange _,rfl⟩

variable {ψ : Wave} {F : Family} {s t l p : Bits}

theorem pivot_lower (h : Strong ψ F) (r : exactRay ψ) (all : Spans p l)
    {k} (pin : Pins (fun j => !l j) k) : 11 ≤ bw p + k := by
  obtain ⟨m,len,zero⟩ := pin
  have start : Code 0 (fun _ _ => True) := ⟨fun _ => 0,fun _ => Nat.zero_lt_one,by simp⟩
  have step := (append_code (append_code (append_code start (testWires p)
    (fun u => Xs (F u))) m (fun u => Xs (F u))) first11 (fun u => Zs (F u))).bit
    (fun u => parity (Zs (F u)) 0)
  have n : 23 ≤ 0+(testWires p).length+m.length+first11.length+1 := by
    apply Code.size
    apply step.imp
    rintro u v ⟨⟨⟨⟨_,hp⟩,hm⟩,first⟩,last⟩
    apply Classical.byContradiction
    intro ne
    obtain ⟨e,pos⟩ := h u v ne
    obtain ⟨dx,oz⟩ := eigen_target e r
    apply join_nonzero pos
    · have a := all _ dx (fun i hi => hp i (test_mem.mpr hi))
      exact zero _ dx (fun i hi => a i (by simpa using hi)) hm
    · have ck := orth_constant oz
      have b : parity (Zs (joinP (F u) (F v))) 0 = false := by
        change parity (bx (Zs (F u)) (Zs (F v))) 0 = false
        rw [parity_add,last]; simp
      rw [b] at ck
      exact unique_word (b:=false) ck dual_empty (fun i hi => first i (first11_mem i hi))
  rw [test_count,show first11.length = 11 by simp [first11]] at n
  omega

theorem pivot_bound (h : Strong ψ F) (r : exactRay ψ) (all : Spans p l)
    (big : 11 ≤ bw l) : rankFloor (bw l) ≤ bw p := by
  let z : Bits := fun j => !l j
  have size : bw l + bw z = 23 := by
    change sum wires (fun i => (l i).toNat) + sum wires (fun i => (z i).toNat) = 23
    rw [← linear,← show sum wires (fun _ => 1) = 23 by rw [constant_sum,wires,List.length_finRange]]
    apply sum_eq
    intro i _
    unfold z
    cases l i <;> rfl
  by_cases a : bw l = 11
  · have := pivot_lower h r all (pin_two z (by omega))
    rw [a,show rankFloor 11 = 9 by decide]
    omega
  by_cases b : bw l ≤ 15
  · have := pivot_lower h r all (pin_one z (by omega))
    unfold rankFloor
    (repeat' split) <;> omega
  have pin : Pins z 0 := by
    refine ⟨[],by decide,?_⟩
    intro x dx ax _
    exact (minimal_zero x dx).resolve_right (by have := on_bw ax; omega)
  have := pivot_lower h r all pin
  unfold rankFloor
  (repeat' split) <;> omega

theorem pivot_cost (h : Strong ψ F) (r : exactRay ψ) (f : Frame p t)
    (keep : ∀ x, dual x → On x t → On x s) {k} (pin : Pins s k)
    {b} (enc : Enc F t b) : bw p ≤ b + k := by
  obtain ⟨m,len,zero⟩ := pin
  obtain ⟨d,sz,c⟩ := enc
  let free : Bits := fun i => t i && !p i
  have nc : bw free + bw p = bw t := by
    unfold bw
    rw [← total_add]
    apply total_eq
    intro i
    cases u : t i
    · simp [free,u,f.sub i u]
    · unfold free
      cases p i <;> simp [u]
  have step := append_code (append_code c m (fun u => Xs (F u))) (testWires free)
    (fun u => Zs (F u))
  have n : 23 ≤ d + m.length + (testWires free).length := by
    apply Code.size
    apply step.imp
    rintro u v ⟨⟨out,hm⟩,hz⟩
    apply Classical.byContradiction
    intro ne
    obtain ⟨e,pos⟩ := h u v ne
    obtain ⟨dx,oz⟩ := eigen_target e r
    apply join_nonzero pos
    · apply zero _ dx (keep _ dx ?_) hm
      intro j hj
      simp [Xs,joinP,mix,out j hj]
    · apply f.free _ oz
      intro j hj
      cases w : t j
      · simp [Zs,joinP,mix,out j w]
      · exact hz j (test_mem.mpr (by simp [free,hj,w]))
  rw [test_count] at n
  omega

theorem joint_floor (h : Strong ψ F) (r : exactRay ψ)
    {b} (sl : On s l) (small : bw s ≤ 11)
    (short : bw l ≤ 10 → b+2 ≤ bw l → 8 ≤ bw s)
    (all : ∀ t, On s t → On t l → Enc F t b) :
    rankFloor (bw l) + rankFloor (23 - bw s) ≤ 11 + b := by
  by_cases a : bw l ≤ 10
  · have e := all l sl (fun _ e => e)
    have c := capacity h r e a
    have x := short a
    have y := terminal_cut h r e
    have z := on_bw sl
    unfold rankFloor
    (repeat' split) <;> omega
  obtain ⟨p,t,f,st,tl,keep,full⟩ := pivot_cover sl
  have d := pivot_bound h r full (by omega)
  by_cases u : bw s ≤ 7
  · have pin : Pins s 0 := by
      refine ⟨[],by decide,?_⟩
      intro x dx ax _
      exact (minimal_zero x dx).resolve_right (by have := on_bw ax; omega)
    have cost := pivot_cost h r f keep pin (all t st tl)
    have eq : rankFloor (23 - bw s) = 11 := by unfold rankFloor; (repeat' split) <;> omega
    omega
  have cost := pivot_cost h r f keep (pin_one s small) (all t st tl)
  have eq : rankFloor (23 - bw s) = 10 := by unfold rankFloor; (repeat' split) <;> omega
  omega

end Phase2M.Ports
