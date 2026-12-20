#!/usr/bin/env python3
"""Generate `GolayHeptadTables.lean` verbatim from the
`verification/generators/hints/a50_core_heptad_discharge.py` certificate.
"""

from __future__ import annotations

from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "verification" / "generators" / "hints"))

import itertools
from a50_core_heptad_discharge import CERT, local_types, options, star_data


def main() -> int:
    T = local_types()
    assert len(T) == 73
    charges = CERT["edge_charges"]
    assert len(charges) == 378
    charge_map = {(i, j, m): v for i, j, m, v in charges}

    by_i: dict[int, list[tuple[int, int, int]]] = {}
    for i, j, m, v in charges:
        assert i < j
        by_i.setdefault(i, []).append((j, m, v))

    # Precompute per-chunk canonical stats `(count, tight)` so Lean kernel verifies exact `(27783, 7686)`!
    chunks = [(0, 10), (10, 20), (20, 30), (30, 40), (40, 50), (50, 60), (60, 67), (67, 73)]
    chunk_stats: list[tuple[int, int]] = []
    tot_c = 0
    tot_t = 0
    for a, b in chunks:
        cc = 0
        tt = 0
        for i in range(a, b):
            s, es = T[i]
            opts = [list(options(T, i, p)) for p in range(3)]
            for js in itertools.product(*opts):
                if any(es[p] == es[p + 1] and js[p] > js[p + 1] for p in range(2)):
                    continue
                h = star_data(T, i, js)
                if h is None:
                    continue
                tr = sum(
                    charge_map.get((min(i, j), max(i, j), m), 0)
                    * (1 if i < j else -1 if i > j else 0)
                    for (m, _t), j in zip(es, js)
                )
                slack = 102 + tr + 2 * h - 54 * s
                assert slack >= 0
                cc += 1
                if slack == 0:
                    tt += 1
        chunk_stats.append((cc, tt))
        tot_c += cc
        tot_t += tt
    assert (tot_c, tot_t) == (27783, 7686)

    lines: list[str] = []
    lines.append("/-! # EXP-071: Exact Finite Radius-Two Star Discharging Tables (73 Local Types, 27,783 Stars, 378 Charges)")
    lines.append("")
    lines.append("Zero `sorry`, zero `admit`, zero external trust, zero custom axioms.")
    lines.append("The kernel checks 41,145 port-ordered candidates. There are 27,783 canonical")
    lines.append("admissible radius-two stars after filtering (`decide +kernel`).")
    lines.append("-/")
    lines.append("")
    lines.append("namespace Golay")
    lines.append("namespace HeptadTables")
    lines.append("")
    lines.append("structure LocalType where")
    lines.append("  s : Nat")
    lines.append("  m0 : Nat")
    lines.append("  t0 : Nat")
    lines.append("  m1 : Nat")
    lines.append("  t1 : Nat")
    lines.append("  m2 : Nat")
    lines.append("  t2 : Nat")
    lines.append("  deriving DecidableEq")
    lines.append("")
    lines.append("/-- Exact 73 admissible unordered local vertex types in canonical enumeration order. -/")
    lines.append("def localTypeOf (i : Fin 73) : LocalType :=")
    lines.append("  match i.val with")
    for idx, (s, es) in enumerate(T):
        (m0, t0), (m1, t1), (m2, t2) = es
        lines.append(f"  | {idx} => ⟨{s}, {m0}, {t0}, {m1}, {t1}, {m2}, {t2}⟩")
    lines.append("  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩")
    lines.append("")
    lines.append("/-- Lookup canonical index in `Fin 73` for any sorted admissible local triple `(m0,t0) ≤ (m1,t1) ≤ (m2,t2)`. -/")
    lines.append("def findTypeId (m0 t0 m1 t1 m2 t2 : Nat) : Fin 73 :=")
    lines.append("  match m0, t0, m1, t1, m2, t2 with")
    for idx, (s, es) in enumerate(T):
        (m0, t0), (m1, t1), (m2, t2) = es
        lines.append(f"  | {m0}, {t0}, {m1}, {t1}, {m2}, {t2} => ⟨{idx}, by decide⟩")
    lines.append("  | _, _, _, _, _, _ => ⟨0, by decide⟩")
    lines.append("")
    lines.append("/-- Exact 378 nonzero upper-triangular integer edge charges `alphaPos i j m` (`i < j`). -/")
    lines.append("def alphaPos (i j m : Nat) : Int :=")
    lines.append("  match i with")
    for i in sorted(by_i):
        lines.append(f"  | {i} =>")
        lines.append("    match j, m with")
        for j, m, v in sorted(by_i[i]):
            lines.append(f"    | {j}, {m} => {v}")
        lines.append("    | _, _ => 0")
    lines.append("  | _ => 0")
    lines.append("")
    lines.append("/-- Antisymmetric integer transfer `alpha i j m = -alpha j i m` (`alpha i i m = 0`). -/")
    lines.append("def alpha (i j m : Nat) : Int :=")
    lines.append("  if i < j then alphaPos i j m")
    lines.append("  else if j < i then -(alphaPos j i m)")
    lines.append("  else 0")
    lines.append("")
    lines.append("theorem alpha_antisymm (i j m : Nat) : alpha i j m + alpha j i m = 0 := by")
    lines.append("  unfold alpha")
    lines.append("  by_cases h1 : i < j")
    lines.append("  · have h2 : ¬ (j < i) := by omega")
    lines.append("    simp [h1, h2]")
    lines.append("    omega")
    lines.append("  · by_cases h2 : j < i")
    lines.append("    · simp [h1, h2]")
    lines.append("      omega")
    lines.append("    · simp [h1, h2]")
    lines.append("")
    lines.append("/-- Remove one occurrence of `(m, s)` from the 3 ports of local type `L` and return")
    lines.append("    `(found, delta1, delta2)` where `delta_k = t_k - m_k`. -/")
    lines.append("def remTwo (L : LocalType) (m s : Nat) : Bool × Nat × Nat :=")
    lines.append("  if L.m0 == m && L.t0 == s then (true, L.t1 - L.m1, L.t2 - L.m2)")
    lines.append("  else if L.m1 == m && L.t1 == s then (true, L.t0 - L.m0, L.t2 - L.m2)")
    lines.append("  else if L.m2 == m && L.t2 == s then (true, L.t0 - L.m0, L.t1 - L.m1)")
    lines.append("  else (false, 0, 0)")
    lines.append("")
    lines.append("def portOptionOk (s m t hOther : Nat) (j : Fin 73) : Bool :=")
    lines.append("  let Lj := localTypeOf j")
    lines.append("  if Lj.s != t then false")
    lines.append("  else")
    lines.append("    let (ok, r1, r2) := remTwo Lj m s")
    lines.append("    ok && decide (s + t - m + hOther + max r1 r2 ≤ 7)")
    lines.append("")
    lines.append("def countGe7 (base v1 v2 v3 v4 v5 : Nat) : Nat :=")
    lines.append("  (if base + v1 ≥ 7 then 1 else 0) +")
    lines.append("  (if base + v2 ≥ 7 then 1 else 0) +")
    lines.append("  (if base + v3 ≥ 7 then 1 else 0) +")
    lines.append("  (if base + v4 ≥ 7 then 1 else 0) +")
    lines.append("  (if base + v5 ≥ 7 then 1 else 0)")
    lines.append("")
    lines.append("def countGe7Four (v1 v2 v3 v4 : Nat) : Nat :=")
    lines.append("  (if v1 ≥ 7 then 1 else 0) +")
    lines.append("  (if v2 ≥ 7 then 1 else 0) +")
    lines.append("  (if v3 ≥ 7 then 1 else 0) +")
    lines.append("  (if v4 ≥ 7 then 1 else 0)")
    lines.append("")
    lines.append("/-- Exact radius-2 star admissibility and extension charge `c_v = 2 * sum(H) - nsat`. -/")
    lines.append("def starCVal (i j0 j1 j2 : Fin 73) : Option Int :=")
    lines.append("  let L := localTypeOf i")
    lines.append("  let s := L.s")
    lines.append("  let res0 := L.t0 - L.m0")
    lines.append("  let res1 := L.t1 - L.m1")
    lines.append("  let res2 := L.t2 - L.m2")
    lines.append("  if !(portOptionOk s L.m0 L.t0 (max res1 res2) j0 &&")
    lines.append("       portOptionOk s L.m1 L.t1 (max res0 res2) j1 &&")
    lines.append("       portOptionOk s L.m2 L.t2 (max res0 res1) j2) then none")
    lines.append("  else")
    lines.append("    let (_, a0, b0) := remTwo (localTypeOf j0) L.m0 s")
    lines.append("    let (_, a1, b1) := remTwo (localTypeOf j1) L.m1 s")
    lines.append("    let (_, a2, b2) := remTwo (localTypeOf j2) L.m2 s")
    lines.append("    let c01 := countGe7 (s + res0 + res1) a0 b0 a1 b1 res2")
    lines.append("    let c02 := countGe7 (s + res0 + res2) a0 b0 a2 b2 res1")
    lines.append("    let c12 := countGe7 (s + res1 + res2) a1 b1 a2 b2 res0")
    lines.append("    if c01 > 1 || c02 > 1 || c12 > 1 then none")
    lines.append("    else")
    lines.append("      let sat0 := decide (s + L.t0 == L.m0 + 4)")
    lines.append("      let sat1 := decide (s + L.t1 == L.m1 + 4)")
    lines.append("      let sat2 := decide (s + L.t2 == L.m2 + 4)")
    lines.append("      let h0 := if sat0 then countGe7Four (4 + res1 + a1) (4 + res1 + b1) (4 + res2 + a2) (4 + res2 + b2) else 0")
    lines.append("      let h1 := if sat1 then countGe7Four (4 + res0 + a0) (4 + res0 + b0) (4 + res2 + a2) (4 + res2 + b2) else 0")
    lines.append("      let h2 := if sat2 then countGe7Four (4 + res0 + a0) (4 + res0 + b0) (4 + res1 + a1) (4 + res1 + b1) else 0")
    lines.append("      if h0 > 1 || h1 > 1 || h2 > 1 then none")
    lines.append("      else")
    lines.append("        let nsat : Int := (if sat0 then 1 else 0) + (if sat1 then 1 else 0) + (if sat2 then 1 else 0)")
    lines.append("        some (2 * ((h0 + h1 + h2 : Nat) : Int) - nsat)")
    lines.append("")
    lines.append("def starSlackNonneg (i j0 j1 j2 : Fin 73) : Bool :=")
    lines.append("  match starCVal i j0 j1 j2 with")
    lines.append("  | none => true")
    lines.append("  | some cv =>")
    lines.append("    let L := localTypeOf i")
    lines.append("    let tr := alpha i.val j0.val L.m0 + alpha i.val j1.val L.m1 + alpha i.val j2.val L.m2")
    lines.append("    decide (54 * (L.s : Int) ≤ 102 + tr + 2 * cv)")
    lines.append("")
    lines.append("def portOpts (i : Fin 73) (p : Fin 3) : List (Fin 73) :=")
    lines.append("  let L := localTypeOf i")
    lines.append("  let res0 := L.t0 - L.m0")
    lines.append("  let res1 := L.t1 - L.m1")
    lines.append("  let res2 := L.t2 - L.m2")
    lines.append("  let (m, t, hOther) :=")
    lines.append("    match p.val with")
    lines.append("    | 0 => (L.m0, L.t0, max res1 res2)")
    lines.append("    | 1 => (L.m1, L.t1, max res0 res2)")
    lines.append("    | _ => (L.m2, L.t2, max res0 res1)")
    lines.append("  (List.finRange 73).filter (portOptionOk L.s m t hOther)")
    lines.append("")
    lines.append("def checkCenterAllOrdered (i : Fin 73) : Bool :=")
    lines.append("  let o0 := portOpts i ⟨0, by decide⟩")
    lines.append("  let o1 := portOpts i ⟨1, by decide⟩")
    lines.append("  let o2 := portOpts i ⟨2, by decide⟩")
    lines.append("  o0.all (fun j0 => o1.all (fun j1 => o2.all (fun j2 => starSlackNonneg i j0 j1 j2)))")
    lines.append("")
    lines.append("def centerCanonStats (i : Fin 73) : Nat × Nat :=")
    lines.append("  let L := localTypeOf i")
    lines.append("  let eq01 := L.m0 == L.m1 && L.t0 == L.t1")
    lines.append("  let eq12 := L.m1 == L.m2 && L.t1 == L.t2")
    lines.append("  let o0 := portOpts i ⟨0, by decide⟩")
    lines.append("  let o1 := portOpts i ⟨1, by decide⟩")
    lines.append("  let o2 := portOpts i ⟨2, by decide⟩")
    lines.append("  o0.foldl (fun acc0 j0 =>")
    lines.append("    o1.foldl (fun acc1 j1 =>")
    lines.append("      if eq01 && j0.val > j1.val then acc1")
    lines.append("      else")
    lines.append("        o2.foldl (fun acc2 j2 =>")
    lines.append("          if eq12 && j1.val > j2.val then acc2")
    lines.append("          else")
    lines.append("            match starCVal i j0 j1 j2 with")
    lines.append("            | none => acc2")
    lines.append("            | some cv =>")
    lines.append("              let tr := alpha i.val j0.val L.m0 + alpha i.val j1.val L.m1 + alpha i.val j2.val L.m2")
    lines.append("              let slack := 102 + tr + 2 * cv - 54 * (L.s : Int)")
    lines.append("              (acc2.1 + 1, acc2.2 + if slack == 0 then 1 else 0)) acc1) acc0) (0, 0)")
    lines.append("")
    lines.append("def sumStats (l : List (Fin 73)) : Nat × Nat :=")
    lines.append("  l.foldl (fun acc i => let r := centerCanonStats i; (acc.1 + r.1, acc.2 + r.2)) (0, 0)")
    lines.append("")
    for ci, ((a, b), (cc, tt)) in enumerate(zip(chunks, chunk_stats)):
        lines.append(f"def chunkRange{ci} : List (Fin 73) := (List.finRange 73).filter (fun i => decide ({a} ≤ i.val ∧ i.val < {b}))")
        lines.append("set_option maxHeartbeats 16000000 in")
        lines.append(f"theorem chunk_ok_{ci} : chunkRange{ci}.all checkCenterAllOrdered = true := by decide +kernel")
        lines.append("set_option maxHeartbeats 16000000 in")
        lines.append(f"theorem chunk_stats_{ci} : sumStats chunkRange{ci} = ({cc}, {tt}) := by decide +kernel")
        lines.append("")

    lines.append("theorem all_centers_ok (i : Fin 73) : checkCenterAllOrdered i = true := by")
    lines.append("  have hlt := i.isLt")
    for ci, (a, b) in enumerate(chunks):
        lines.append(f"  by_cases hc{ci} : {a} ≤ i.val ∧ i.val < {b}")
        lines.append(f"  · exact (List.all_eq_true.mp chunk_ok_{ci}) i (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hc{ci}⟩)")
    lines.append("  omega")
    lines.append("")
    lines.append("/-- Exact verification that the 73 local types yield exactly `27,783` canonical radius-2 stars (`7,686` tight). -/")
    lines.append("theorem canonical_star_counts :")
    sum_expr_1 = " + ".join(f"(sumStats chunkRange{ci}).1" for ci in range(len(chunks)))
    sum_expr_2 = " + ".join(f"(sumStats chunkRange{ci}).2" for ci in range(len(chunks)))
    lines.append(f"    ({sum_expr_1}, {sum_expr_2}) = (27783, 7686) := by")
    rw_list = ", ".join(f"chunk_stats_{ci}" for ci in range(len(chunks)))
    lines.append(f"  rw [{rw_list}]")
    lines.append("  rfl")
    lines.append("")
    lines.append("/-- **Main Kernel Discharging Lemma (`EXP-071`)**:")
    lines.append("    For EVERY center type `i : Fin 73` and ANY three neighbor types `j0 j1 j2 : Fin 73`")
    lines.append("    satisfying `starCVal i j0 j1 j2 = some cv`,")
    lines.append("      `54 * s_i ≤ 102 + alpha(i, j0, m0) + alpha(i, j1, m1) + alpha(i, j2, m2) + 2 * cv`. -/")
    lines.append("theorem star_discharge_ineq (i j0 j1 j2 : Fin 73) (cv : Int)")
    lines.append("    (hval : starCVal i j0 j1 j2 = some cv) :")
    lines.append("    54 * ((localTypeOf i).s : Int) ≤")
    lines.append("      102 + alpha i.val j0.val (localTypeOf i).m0")
    lines.append("          + alpha i.val j1.val (localTypeOf i).m1")
    lines.append("          + alpha i.val j2.val (localTypeOf i).m2")
    lines.append("          + 2 * cv := by")
    lines.append("  have hok := all_centers_ok i")
    lines.append("  have hval_orig := hval")
    lines.append("  unfold starCVal at hval")
    lines.append("  dsimp only at hval")
    lines.append("  split at hval")
    lines.append("  · cases hval")
    lines.append("  · rename_i hports")
    lines.append("    have htr : (portOptionOk (localTypeOf i).s (localTypeOf i).m0 (localTypeOf i).t0")
    lines.append("                  (max ((localTypeOf i).t1 - (localTypeOf i).m1) ((localTypeOf i).t2 - (localTypeOf i).m2)) j0 &&")
    lines.append("                portOptionOk (localTypeOf i).s (localTypeOf i).m1 (localTypeOf i).t1")
    lines.append("                  (max ((localTypeOf i).t0 - (localTypeOf i).m0) ((localTypeOf i).t2 - (localTypeOf i).m2)) j1 &&")
    lines.append("                portOptionOk (localTypeOf i).s (localTypeOf i).m2 (localTypeOf i).t2")
    lines.append("                  (max ((localTypeOf i).t0 - (localTypeOf i).m0) ((localTypeOf i).t1 - (localTypeOf i).m1)) j2) = true := by")
    lines.append("      cases hb : (portOptionOk (localTypeOf i).s (localTypeOf i).m0 (localTypeOf i).t0")
    lines.append("                    (max ((localTypeOf i).t1 - (localTypeOf i).m1) ((localTypeOf i).t2 - (localTypeOf i).m2)) j0 &&")
    lines.append("                  portOptionOk (localTypeOf i).s (localTypeOf i).m1 (localTypeOf i).t1")
    lines.append("                    (max ((localTypeOf i).t0 - (localTypeOf i).m0) ((localTypeOf i).t2 - (localTypeOf i).m2)) j1 &&")
    lines.append("                  portOptionOk (localTypeOf i).s (localTypeOf i).m2 (localTypeOf i).t2")
    lines.append("                    (max ((localTypeOf i).t0 - (localTypeOf i).m0) ((localTypeOf i).t1 - (localTypeOf i).m1)) j2)")
    lines.append("      · simp [hb] at hports")
    lines.append("      · rfl")
    lines.append("    simp only [Bool.and_eq_true] at htr")
    lines.append("    obtain ⟨⟨hp0, hp1⟩, hp2⟩ := htr")
    lines.append("    have hm0 : j0 ∈ portOpts i ⟨0, by decide⟩ := List.mem_filter.mpr ⟨List.mem_finRange j0, hp0⟩")
    lines.append("    have hm1 : j1 ∈ portOpts i ⟨1, by decide⟩ := List.mem_filter.mpr ⟨List.mem_finRange j1, hp1⟩")
    lines.append("    have hm2 : j2 ∈ portOpts i ⟨2, by decide⟩ := List.mem_filter.mpr ⟨List.mem_finRange j2, hp2⟩")
    lines.append("    unfold checkCenterAllOrdered at hok")
    lines.append("    have h1 := (List.all_eq_true.mp hok) j0 hm0")
    lines.append("    have h2 := (List.all_eq_true.mp h1) j1 hm1")
    lines.append("    have h3 := (List.all_eq_true.mp h2) j2 hm2")
    lines.append("    unfold starSlackNonneg at h3")
    lines.append("    rw [hval_orig] at h3")
    lines.append("    dsimp only at h3")
    lines.append("    have hineq := of_decide_eq_true h3")
    lines.append("    omega")
    lines.append("")
    lines.append("def pairLe (m0 t0 m1 t1 : Nat) : Bool := decide (m0 < m1 ∨ (m0 = m1 ∧ t0 ≤ t1))")
    lines.append("")
    lines.append("def sortedLocalAdm (m0 t0 m1 t1 m2 t2 : Nat) : Bool :=")
    lines.append("  let s := m0 + m1 + m2")
    lines.append("  pairLe m0 t0 m1 t1 && pairLe m1 t1 m2 t2 &&")
    lines.append("  decide (s ≤ 3) &&")
    lines.append("  decide (m0 ≤ t0) && decide (m1 ≤ t1) && decide (m2 ≤ t2) &&")
    lines.append("  decide (s + t0 ≤ m0 + 4) && decide (s + t1 ≤ m1 + 4) && decide (s + t2 ≤ m2 + 4) &&")
    lines.append("  decide (s + t0 + t1 ≤ m0 + m1 + 5) &&")
    lines.append("  decide (s + t0 + t2 ≤ m0 + m2 + 5) &&")
    lines.append("  decide (s + t1 + t2 ≤ m1 + m2 + 5)")
    lines.append("")
    lines.append("set_option maxHeartbeats 2000000 in")
    lines.append("theorem localTypeOf_findTypeId :")
    lines.append("    ∀ (m0 m1 m2 : Fin 3) (t0 t1 t2 : Fin 4),")
    lines.append("      sortedLocalAdm m0.val t0.val m1.val t1.val m2.val t2.val = true →")
    lines.append("      localTypeOf (findTypeId m0.val t0.val m1.val t1.val m2.val t2.val) =")
    lines.append("        ⟨m0.val + m1.val + m2.val, m0.val, t0.val, m1.val, t1.val, m2.val, t2.val⟩ := by decide +kernel")
    lines.append("")
    lines.append("end HeptadTables")
    lines.append("end Golay")

    out = Path(sys.argv[1]) / "GolayHeptadTables.lean"
    out.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote {out.name} ({len(lines)} lines, chunk_stats={chunk_stats}, total=({tot_c}, {tot_t}))")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
