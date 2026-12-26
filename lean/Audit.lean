import RandomWalks
import Lean.Util.CollectAxioms

open Lean

/-! Traverse all declarations in the imported RandomWalks modules, including
private auxiliary declarations. Keep the visited set across declarations. -/

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut visited : CollectAxioms.State := {}
  let mut count := 0
  let mut modules := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`RandomWalks).isPrefixOf name then
      modules := modules + 1
      for decl in data.constants do
        count := count + 1
        visited := (((CollectAxioms.collect decl.name).run env).run visited).2
  unless count > 0 do
    throwError "No project declarations found"
  for ax in visited.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {count} declarations in {modules} modules including the umbrella import"
  logInfo m!"Axioms used: {visited.axioms}"
