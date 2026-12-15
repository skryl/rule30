import Rule30.WatchHeadCanalSprout

/-! Full-ray certificates for stopLate, stopEarly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def stopLateInput : Nat := wireTop% initial 52454 0x3542d912870c6e
private theorem stopLateValue : stopLateInput=whole false true false := by decide +kernel
canalWalk stopLateAt stopLateInput 6550 1024
private def stopLateEdit : Nat := laneCheckpoint% stopLateAt 0 52508 52474
private theorem stopLateApplied : stopLateEdit=updated false true false 6550 20 := by
  rw [updated,←stopLateValue,stopLateAt_certified]
  decide +kernel
canalWalk stopLateEnd stopLateEdit 19677 1024

private theorem stopLateCheck :
    bed.Recognized (Ray.walk (updated false true false 6550 20) 19677) 1 237 sleeps := by
  rw [←stopLateApplied,stopLateEnd_certified]
  decide +kernel

theorem stopLate : ¬Watched.alarm.eventually (edit n false true false 6550 20) :=
  (changed n false true false (t:=6550) (u:=19677) 20 (by decide)).reject (by decide) (by decide) stopLateCheck

private def stopEarlyInput : Nat := wireTop% initial 52454 0x3546d912870c6e
private theorem stopEarlyValue : stopEarlyInput=whole true true false := by decide +kernel
canalWalk stopEarlyAt stopEarlyInput 6546 1024
private def stopEarlyEdit : Nat := laneCheckpoint% stopEarlyAt 0 52508 52474
private theorem stopEarlyApplied : stopEarlyEdit=updated true true false 6546 20 := by
  rw [updated,←stopEarlyValue,stopEarlyAt_certified]
  decide +kernel
canalWalk stopEarlyEnd stopEarlyEdit 19681 1024

private theorem stopEarlyCheck :
    bed.Recognized (Ray.walk (updated true true false 6546 20) 19681) 0 4 sleeps := by
  rw [←stopEarlyApplied,stopEarlyEnd_certified]
  decide +kernel

theorem stopEarly : ¬Watched.alarm.eventually (edit n true true false 6546 20) :=
  (changed n true true false (t:=6546) (u:=19681) 20 (by decide)).reject (by decide) (by decide) stopEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
