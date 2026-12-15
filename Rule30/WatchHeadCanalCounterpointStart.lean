import Rule30.WatchHeadCanalCounterpointField

/-! The two positive checks verify the actual value of each listed
tape site at the instant it is used. No overwritten value differs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint

set_option maxRecDepth 18000
set_option maxHeartbeats 35000000
set_option Elab.async false

theorem original (a b : Bool) :
    verify (outcome a b) true (routine a b) 0 (seed a b)=true := by
  cases a <;> cases b <;> decide +kernel

theorem shortCheck : ∀i : Fin 4,
    verify (firstCase i.val) false (early i.val) 0 (seed false true)=true := by
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
