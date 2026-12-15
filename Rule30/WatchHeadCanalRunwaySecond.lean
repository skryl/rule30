import Rule30.WatchHeadCanalRunwayInputs

/-! Full-ray certificates for secondVeto. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 120000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def secondVetoInput : Nat := canalTop% initial 0x1f5f68ec78
private theorem secondVetoValue : secondVetoInput=whole [true,true] := by decide +kernel
canalWalk secondVetoAt secondVetoInput 7058 1024
private def secondVetoEdit : Nat := laneCheckpoint% secondVetoAt 0 66333 66301
private theorem secondVetoApplied : secondVetoEdit=updated [true,true] 7058 5 := by
  rw [updated,←secondVetoValue,secondVetoAt_certified]
  decide +kernel
canalWalk secondVetoEnd secondVetoEdit 26090 1024

private theorem secondVetoCheck :
    Recognized (Ray.walk (updated [true,true] 7058 5) 26090) 3 775 sleeps := by
  rw [←secondVetoApplied,secondVetoEnd_certified]
  decide +kernel

theorem secondVeto : ¬Watched.alarm.eventually (edit n [true,true] 7058 5) :=
  (changed n [true,true] (t:=7058) (u:=26090) 5 (by decide)).reject
    (by decide) (by decide) secondVetoCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
