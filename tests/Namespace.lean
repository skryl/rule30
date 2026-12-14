import Rule30
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
Audit the union of all theorem dependencies, including private lemmas.
Lean's own collector reads declarations from the kernel environment.
Keeping one visited set avoids retracing a proof shared by many roots.
The individual dependency reports remain in Audit.lean.
-/
open Lean Elab Command

set_option maxHeartbeats 200000000 in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for (name, info) in env.constants do
    if info.isTheorem && (`Rule30).isPrefixOf (privateToUserName name) then
      let (_, next) := ((CollectAxioms.collect name).run env).run state
      state := next
      count := count + 1
  if count == 0 then throwError "No theorems found in Rule30"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do
      throwError "Unexpected axiom {name} in the dependencies of Rule30"
  logInfo m!"Checked {count} Rule30 theorems. Dependencies use {state.axioms.toList}"
