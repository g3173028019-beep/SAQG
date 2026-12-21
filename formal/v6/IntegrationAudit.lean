import Lean
import SAQGProgress

open Lean Elab Command

/-- Transitive audit of all declarations in the authored modules. -/
elab "#audit_saqg" : command => do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let roots := ["Foundation.", "Dynamics.", "Quantum.", "Gravity.", "Causal.", "Release.", "SAQG."]
  let names := env.constants.fold (init := #[]) fun acc name ci =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let moduleName := toString env.header.moduleNames[idx]!
      if moduleName == "CalibrationChain" || moduleName == "FullBridge" || moduleName == "PartitionBridge" || moduleName == "UnifiedSpectrum" || moduleName == "UnifiedResponse" || roots.any (fun stem => stem.isPrefixOf moduleName) then acc.push (name, ci) else acc
    | none => acc
  if names.isEmpty then
    throwError "No matching declarations; module filter is invalid"
  let mut thms : Nat := 0
  for (name, info) in names.qsort (fun a b => Name.quickLt a.1 b.1) do
    if let .axiomInfo _ := info then
      throwError "Unexpected new axiom: {name}"
    let axioms ← Lean.collectAxioms name
    for a in axioms do
      unless allowed.contains a do
        throwError "Unexpected axiom {a}, used by {name}"
    if let .thmInfo _ := info then
      if !name.isInternal && !(toString name).startsWith "_private." then
        thms := thms + 1
        logInfo m!"AUDIT {name}: {axioms.toList}"
  logInfo m!"AUDIT OK: {names.size} declarations, {thms} public theorem declarations (includes generated declarations)"

#audit_saqg
