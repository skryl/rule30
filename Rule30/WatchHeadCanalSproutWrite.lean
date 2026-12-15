import Rule30.WatchHeadCanalSprout

/-! Full-ray certificates for writeLate, writeEarly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def writeLateInput : Nat := wireTop% initial 52454 0x3542d912870c6e
private theorem writeLateValue : writeLateInput=whole false true false := by decide +kernel
canalWalk writeLateAt writeLateInput 6 1024
private def writeLateEdit : Nat := laneCheckpoint% writeLateAt 0 52508 52489
private theorem writeLateApplied : writeLateEdit=updated false true false 6 35 := by
  rw [updated,←writeLateValue,writeLateAt_certified]
  decide +kernel
canalWalk writeLateEnd writeLateEdit 26221 1024

private theorem writeLateCheck :
    bed.Recognized (Ray.walk (updated false true false 6 35) 26221) 0 4 sleeps := by
  rw [←writeLateApplied,writeLateEnd_certified]
  decide +kernel

theorem writeLate : ¬Watched.alarm.eventually (edit n false true false 6 35) :=
  (changed n false true false (t:=6) (u:=26221) 35 (by decide)).reject (by decide) (by decide) writeLateCheck

private def writeEarlyInput : Nat := wireTop% initial 52454 0x3546d912870c6e
private theorem writeEarlyValue : writeEarlyInput=whole true true false := by decide +kernel
canalWalk writeEarlyAt writeEarlyInput 2 1024
private def writeEarlyEdit : Nat := laneCheckpoint% writeEarlyAt 0 52508 52489
private theorem writeEarlyApplied : writeEarlyEdit=updated true true false 2 35 := by
  rw [updated,←writeEarlyValue,writeEarlyAt_certified]
  decide +kernel
canalWalk writeEarlyEnd writeEarlyEdit 26225 1024

private theorem writeEarlyCheck :
    bed.Recognized (Ray.walk (updated true true false 2 35) 26225) 2 327 sleeps := by
  rw [←writeEarlyApplied,writeEarlyEnd_certified]
  decide +kernel

theorem writeEarly : ¬Watched.alarm.eventually (edit n true true false 2 35) :=
  (changed n true true false (t:=2) (u:=26225) 35 (by decide)).reject (by decide) (by decide) writeEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
