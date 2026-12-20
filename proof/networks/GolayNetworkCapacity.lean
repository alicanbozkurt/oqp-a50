import Proof.GolayBellContraction
import Bound.Network

/-! EXP-088. Turn the rank bound for a general stabilizer diagram into an
encoding of all its simultaneous output rows in the sense of Brett Kuprel.
The integer parameter of Realized is an edge count identity. It does not
give a physical circuit for the diagram. -/
namespace Golay.NetworkCapacity
open Cut Cut.Site Tensor

def rows (c : Circuit) : Bound.Family := fun u => circuitP c (Bound.start u)

theorem strong (c : Circuit) (hc : ∀ l ∈ c.layers, l.valid) :
    Bound.Strong (output c) (rows c) := by
  have go (ls : List Layer) (v : ∀ l ∈ ls, l.valid) (ψ : Wave)
      (F : Bound.Family) (h : Bound.Strong ψ F) :
      Bound.Strong (ls.foldl applyLayer ψ) (fun u => ls.foldl roundP (F u)) := by
    induction ls generalizing ψ F with
    | nil => exact h
    | cons a t ih =>
      exact ih (fun l hl => v l (List.mem_cons_of_mem _ hl)) _ _
        (h.layer (v _ List.mem_cons_self))
  exact go c.layers hc _ _ (Bound.at_input.before c.before)

private theorem enumerate_code {α : Type} [DecidableEq α] (L : List α) (p : Bits → α)
    (k : Nat) (hs : L.length ≤ 2^k) (mem : ∀ u, p u ∈ L) :
    Bound.Code k (fun u v => p u = p v) := by
  have ok (u) := List.idxOf_lt_length_iff.mpr (mem u)
  refine ⟨fun u => L.idxOf (p u),fun u => Nat.lt_of_lt_of_le (ok u) hs,?_⟩
  intro u v huv
  have same := congrArg (fun i : Nat => L[i]?) huv
  simp only [List.getElem?_eq_getElem (ok u),List.getElem?_eq_getElem (ok v),
    List.getElem_idxOf,Option.some.injEq] at same
  exact same

theorem outside_code {c : Circuit} {D : Diagram} (h : Across D (finalRows c))
    (f : Cut.Paint) : Bound.Enc (rows c) (out f) (cost (trace D) f) := by
  let g := fun z => !f z
  let L := outputList (flattenCircuit c)
  let observe := restrictPa (out g)
  let seen := dedupList (L.map observe)
  have bound : seen.length ≤ 2 ^ (subsetCard (out g) + cost (trace D) g) := by
    apply limited h
    intro p hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    exact ⟨⟨u,hu⟩,rfl⟩
  have eq : cost (trace D) g = cost (trace D) f := by
    unfold cost
    congr 1
    apply List.map_congr_left
    intro e _
    change delta (!f e.1) (!f e.2) = _
    cases f e.1 <;> cases f e.2 <;> rfl
  have card : subsetCard (out g) + subsetCard (out f) = 23 := card_compl (out f)
  have ok (u : Bits) : observe (rows c u) ∈ seen := by
    apply (mem_dedupList _ _).mpr
    apply List.mem_map_of_mem
    refine List.mem_map.mpr ⟨Bound.start u, (pool_mem _ _).mpr ?_, ?_⟩
    · exact ⟨fun _ => rfl, fun i hi => False.elim (hi (List.mem_finRange i))⟩
    · exact applyAtomicP_foldl_eq_circuitP c _
  refine ⟨_, ?_, (enumerate_code seen (fun u => observe (rows c u)) _ bound ok).imp ?_⟩
  · rw [bw_eq_subsetCard,eq]; omega
  intro u v he i hi
  simpa only [observe, restrictPa, out, g, show f (leaf i) = false from hi, Bool.not_false,
    ite_true] using congrFun he i

def address : Site → Nat
  | leaf i => i.val
  | node n => n + 23

theorem unique {x y : Site} (h : address x = address y) : x = y := by
  cases x <;> cases y <;> simp only [address] at h
  · exact congrArg Site.leaf (Fin.ext h)
  · omega
  · omega
  · exact congrArg Site.node (Nat.add_right_cancel h)

def links (D : Diagram) : Bound.Net :=
  D.map fun p => ⟨address p.a, address p.b, 0⟩

theorem degree (D : Diagram) (s : Site) :
    Bound.deg (links D) (address s) = Tensor.load D (fun z => hit z s) := by
  have one (z : Site) : Bound.hit (address s) (address z) = hit z s := by
    by_cases h : s = z
    · simp [h,hit]
    · rw [Bound.hit_ne (fun he => h (unique he))]
      simp [hit,Ne.symm h]
  simp [links,Bound.deg,Bound.sum,Tensor.load,Function.comp_def,one]

theorem cut (D : Diagram) (f : Bound.Paint) :
    Bound.cut (links D) f = cost (trace D) (f ∘ address) := by
  have eq (a b : Bool) : Bound.diff a b = delta a b := by cases a <;> cases b <;> rfl
  simp [Bound.cut,Bound.sum,links,cost,trace,Function.comp_def,eq]

theorem realized {c : Circuit} (hc : ∀ l ∈ c.layers, l.valid) (v : exactRay (output c))
    {V D} (m : Minimum (finalRows c) V D) {n : Nat} (h : V.length + 23 = 2*n) :
    Bound.Realized (rows c) n := by
  let q (i : Wire) := address (leaf i)
  have hd (i : Wire) : Bound.deg (links D) (q i) = 1 :=
    (degree D _).trans (m.terminals hc v i)
  refine ⟨links D,q, ⟨fun _ _ e => Fin.ext e, ?_, ?_, ?_, ?_⟩,
    fun i => Nat.le_of_eq (hd i)⟩
  · intro e he
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp he
    rfl
  · intro z hz
    have big : 23 ≤ z := Nat.le_of_not_gt (fun lt => hz ⟨z,lt⟩ rfl)
    rw [show z = address (node (z-23)) from (Nat.sub_add_cancel big).symm,degree,m.cubic]
    rw [m.nd.count]
    split <;> simp
  · rw [total_eq hd]
    have edges := m.handshake hc v
    have terminals : total (fun _ => 1) = 23 := rfl
    rw [terminals]
    simp only [links,List.length_map]
    omega
  · intro f
    rw [cut]
    exact outside_code m.law (f ∘ address)

end Golay.NetworkCapacity
