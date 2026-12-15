import Rule30.WatchHeadCanalSprout

/-! Full-ray certificates for birthLate, birthEarly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def birthLateInput : Nat := wireTop% initial 52454 0x3542d912870c6e
private theorem birthLateValue : birthLateInput=whole false true false := by decide +kernel
canalWalk birthLateAt birthLateInput 6166 1024
private def birthLateEdit : Nat := laneCheckpoint% birthLateAt 0 52508 52474
private theorem birthLateApplied : birthLateEdit=updated false true false 6166 20 := by
  rw [updated,←birthLateValue,birthLateAt_certified]
  decide +kernel
canalWalk birthLateEnd birthLateEdit 20061 1024

private theorem birthLateCheck :
    bed.Recognized (Ray.walk (updated false true false 6166 20) 20061) 2 444 sleeps := by
  rw [←birthLateApplied,birthLateEnd_certified]
  decide +kernel

theorem birthLate : ¬Watched.alarm.eventually (edit n false true false 6166 20) :=
  (changed n false true false (t:=6166) (u:=20061) 20 (by decide)).reject (by decide) (by decide) birthLateCheck

private def birthEarlyInput : Nat := wireTop% initial 52454 0x3546d912870c6e
private theorem birthEarlyValue : birthEarlyInput=whole true true false := by decide +kernel
canalWalk birthEarlyAt birthEarlyInput 6162 1024
private def birthEarlyEdit : Nat := laneCheckpoint% birthEarlyAt 0 52508 52474
private theorem birthEarlyApplied : birthEarlyEdit=updated true true false 6162 20 := by
  rw [updated,←birthEarlyValue,birthEarlyAt_certified]
  decide +kernel
canalWalk birthEarlyEnd birthEarlyEdit 20065 1024

private theorem birthEarlyCheck :
    bed.Recognized (Ray.walk (updated true true false 6162 20) 20065) 1 341 sleeps := by
  rw [←birthEarlyApplied,birthEarlyEnd_certified]
  decide +kernel

theorem birthEarly : ¬Watched.alarm.eventually (edit n true true false 6162 20) :=
  (changed n true true false (t:=6162) (u:=20065) 20 (by decide)).reject (by decide) (by decide) birthEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
