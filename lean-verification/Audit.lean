import Septic
import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of the whole imported library,
including private declarations and automatically generated declarations. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Septic).isPrefixOf mod then
      names := names ++ data.constNames
  if names.isEmpty then
    throwError "Septic is empty"
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unapproved axiom in Septic: {ax}"
  logInfo m!"Checked {names.size} declarations including generated ones. Axioms: {state.axioms}"
