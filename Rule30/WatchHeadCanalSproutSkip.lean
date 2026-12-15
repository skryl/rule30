import Rule30.WatchHeadCanalSprout

/-! Full-ray certificates for skipLate, skipEarly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def skipLateInput : Nat := wireTop% initial 52454 0x3542d912870c6e
private theorem skipLateValue : skipLateInput=whole false true false := by decide +kernel
canalWalk skipLateAt skipLateInput 6166 1024
private def skipLateEdit : Nat := laneCheckpoint% skipLateAt 0 52508 52484
private theorem skipLateApplied : skipLateEdit=updated false true false 6166 30 := by
  rw [updated,←skipLateValue,skipLateAt_certified]
  decide +kernel
canalWalk skipLateEnd skipLateEdit 20061 1024

private theorem skipLateCheck :
    bed.Recognized (Ray.walk (updated false true false 6166 30) 20061) 1 198 sleeps := by
  rw [←skipLateApplied,skipLateEnd_certified]
  decide +kernel

theorem skipLate : ¬Watched.alarm.eventually (edit n false true false 6166 30) :=
  (changed n false true false (t:=6166) (u:=20061) 30 (by decide)).reject (by decide) (by decide) skipLateCheck

private def skipEarlyInput : Nat := wireTop% initial 52454 0x3546d912870c6e
private theorem skipEarlyValue : skipEarlyInput=whole true true false := by decide +kernel
canalWalk skipEarlyAt skipEarlyInput 6162 1024
private def skipEarlyEdit : Nat := laneCheckpoint% skipEarlyAt 0 52508 52484
private theorem skipEarlyApplied : skipEarlyEdit=updated true true false 6162 30 := by
  rw [updated,←skipEarlyValue,skipEarlyAt_certified]
  decide +kernel
canalWalk skipEarlyEnd skipEarlyEdit 20065 1024

private theorem skipEarlyCheck :
    bed.Recognized (Ray.walk (updated true true false 6162 30) 20065) 1 211 sleeps := by
  rw [←skipEarlyApplied,skipEarlyEnd_certified]
  decide +kernel

theorem skipEarly : ¬Watched.alarm.eventually (edit n true true false 6162 30) :=
  (changed n true true false (t:=6162) (u:=20065) 30 (by decide)).reject (by decide) (by decide) skipEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
