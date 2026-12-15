import Rule30.WatchHeadCanalSprout

/-! Full-ray certificates for crossLate, crossEarly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def crossLateInput : Nat := wireTop% initial 52454 0x3542d912870c6e
private theorem crossLateValue : crossLateInput=whole false true false := by decide +kernel
canalWalk crossLateAt crossLateInput 6546 1024
private def crossLateEdit : Nat := laneCheckpoint% crossLateAt 0 52508 52474
private theorem crossLateApplied : crossLateEdit=updated false true false 6546 20 := by
  rw [updated,←crossLateValue,crossLateAt_certified]
  decide +kernel
canalWalk crossLateEnd crossLateEdit 19681 1024

private theorem crossLateCheck :
    bed.Recognized (Ray.walk (updated false true false 6546 20) 19681) 1 144 sends := by
  rw [←crossLateApplied,crossLateEnd_certified]
  decide +kernel

theorem crossLate : Watched.Control.First (edit n false true false 6546 20) (3405172+129*n) := by
  rw [show 3405172+129*n=19681+(144+129*(26244+n-1)) by omega]
  exact (changed n false true false (t:=6546) (u:=19681) 20 (by decide)).report (by decide) (by decide) crossLateCheck

private def crossEarlyInput : Nat := wireTop% initial 52454 0x3546d912870c6e
private theorem crossEarlyValue : crossEarlyInput=whole true true false := by decide +kernel
canalWalk crossEarlyAt crossEarlyInput 6550 1024
private def crossEarlyEdit : Nat := laneCheckpoint% crossEarlyAt 0 52508 52474
private theorem crossEarlyApplied : crossEarlyEdit=updated true true false 6550 20 := by
  rw [updated,←crossEarlyValue,crossEarlyAt_certified]
  decide +kernel
canalWalk crossEarlyEnd crossEarlyEdit 19677 1024

private theorem crossEarlyCheck :
    bed.Recognized (Ray.walk (updated true true false 6550 20) 19677) 1 144 sends := by
  rw [←crossEarlyApplied,crossEarlyEnd_certified]
  decide +kernel

theorem crossEarly : Watched.Control.First (edit n true true false 6550 20) (3405168+129*n) := by
  rw [show 3405168+129*n=19677+(144+129*(26244+n-1)) by omega]
  exact (changed n true true false (t:=6550) (u:=19677) 20 (by decide)).report (by decide) (by decide) crossEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
