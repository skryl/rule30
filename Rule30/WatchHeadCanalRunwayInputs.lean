import Rule30.WatchHeadCanalRunwayAlarm
import Lean.Elab.Term

/-! Propose complete packed rows from the common preimage and
the supplied 37-bit high word. Concrete equalities to the encoder
are proved by kernel reduction in the adjoining files. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Lean Elab Term

elab "canalTop% " src:ident z:num : term => do
  let c ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo src)
  let some (.lit (.natVal a)) := c.value? | throwError "expected the initial preimage"
  return mkRawNatLit ((a % (1 <<< 66296)) ||| (z.getNat <<< 66296))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
