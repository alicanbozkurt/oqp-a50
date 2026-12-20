import Proof.GolayCensusCoverage
import Proof.GolayCensusPages
namespace Phase2M.Coverage.Packed
open Golay Bound Bound.Short
open Bound.Check (get put lookup)

def code : List Nat → Nat
  | [] => 0
  | d::t => d + 64 * code t

theorem code_get (f : Nat → Nat) (n i : Nat) (hi : i < n) (h : ∀ j, j < n → f j < 64) :
    get (code ((List.range n).map f)) i = f i := by
  induction n generalizing f i with
  | zero => contradiction
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,code,Check.get]
    have small := h 0 (Nat.zero_lt_succ _)
    cases i with
    | zero =>
      rw [Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
    | succ i =>
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < 64),
        Nat.div_eq_of_lt small,Nat.zero_add]
      exact ih (f ∘ Nat.succ) i (by omega) (fun j hj => h _ (by omega))

theorem coded {d : Nat → Nat} {a} (c : Census d a) (t : volume d slots10 = 46) :
    Feasible (code (slots10.map d)) a := by
  have same (i) (hi : i < 10) : get (code (slots10.map d)) i = d i :=
    code_get d 10 i hi (fun j hj => Nat.lt_of_le_of_lt (group_cap c t j hj) (by decide))
  refine ⟨⟨?_,?_,c.symm,c.even,?_,?_⟩,?_⟩
  · intro i j ij hj
    rw [same _ hj,same _ (by omega)]
    exact c.sorted i j ij hj
  · intro i j k ij jk hk e
    rw [same _ hk,same _ (by omega)] at e
    exact c.ties i j k ij jk hk e
  · intro i hi; rw [same i hi,c.row i hi]
  · intro s hs
    have eq : volume (get (code (slots10.map d))) s = volume d s :=
      sum_eq fun i hi => same i (hs.2 i hi)
    rw [eq]
    exact c.cut s hs
  exact (sum_eq fun i hi => same i (Check.mem hi)).trans t

def Record.graphs (q : Record) := (run q.degree q.hints).rows
def listRows (p : Page) := p.flatMap Record.graphs
def totalWeight (p : Page) := sum p Record.weight

theorem list_length {p : Page} (ok : ready p = true) (small : totalWeight p < 100000000) :
    (listRows p).length = totalWeight p := by
  rw [listRows,List.length_flatMap]
  apply sum_eq
  intro r hr
  have e : (run r.degree r.hints).weight = r.weight :=
    eq_of_beq (List.all_eq_true.mp ok r hr)
  have u : (run r.degree r.hints).weight < 100000000 := by
    rw [e]; exact Nat.lt_of_le_of_lt (single_term hr _) small
  exact ((run _ _).count u).trans e

theorem list_member {p : Page} (ok : ready p = true) (small : totalWeight p < 100000000)
    {a d} (c : Feasible d a) (m : d ∈ p.map Record.degree) : ∃ q ∈ listRows p, Matches a q := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  have e : (run r.degree r.hints).weight = r.weight :=
    eq_of_beq (List.all_eq_true.mp ok r hr)
  have u : (run r.degree r.hints).weight < 100000000 := by
    rw [e]; exact Nat.lt_of_le_of_lt (single_term hr _) small
  obtain ⟨q,hq,t⟩ := Result.represent _ u (run_cover c _)
  exact ⟨q,List.mem_flatMap.mpr ⟨r,hr,hq⟩,t⟩

end Phase2M.Coverage.Packed
