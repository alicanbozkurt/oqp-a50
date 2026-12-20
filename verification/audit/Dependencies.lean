import Lean
import Proof.GolayCensusConclusion

/- Inspection only. The verified modules never import this file.
   Traverse kernel declaration types and bodies, including opaque proofs. -/
open Lean

set_option maxHeartbeats 0 in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut queue : Array Name := #[`Golay.circuit_ge38, `Golay.circuit_minimum_ge38,
    `Golay.Tensor.minimum_size53, `Golay.Tensor.signed_network_size53,
    `Phase2M.Coverage.search9_17_eq_false]
  let mut i := 0
  let mut seen : NameSet := {}
  let isLocal := fun (mod : Name) =>
    ["A50", "Bound", "Proof", "lower37", "Finite"].contains mod.getRoot.toString
  let origin := fun (n : Name) =>
    match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none => Name.anonymous
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some decl := env.checked.get.find? n | throwError "unresolved {n}"
    let mod := origin n
    let refs := decl.getUsedConstantsAsSet.toArray.qsort Name.lt
    if let .axiomInfo _ := decl then
      IO.println s!"AXIOM\t{n}"
    if isLocal mod then
      let localRefs := refs.filter fun r => isLocal (origin r)
      IO.println (String.intercalate "\t" ([mod.toString, n.toString] ++ localRefs.toList.map Name.toString))
    for ref in refs do
      if !seen.contains ref then queue := queue.push ref
  IO.println s!"VISITED\t{seen.toArray.size}"
