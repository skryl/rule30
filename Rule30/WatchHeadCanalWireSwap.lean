import Rule30.WatchHeadCanalWire

/-! Full-ray certificates for shiftEarly, shiftLate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def shiftEarlyInput : Nat := wireTop% initial 29378 0x1fae724ed38
private theorem shiftEarlyValue : shiftEarlyInput=whole true true false := by decide +kernel
canalWalk shiftEarlyAt shiftEarlyInput 3080 1024
private def shiftEarlyEdit : Nat := laneCheckpoint% shiftEarlyAt 0 29419 29405
private theorem shiftEarlyApplied : shiftEarlyEdit=updated true true false 3080 27 := by
  rw [updated,←shiftEarlyValue,shiftEarlyAt_certified]
  decide +kernel
canalWalk shiftEarlyEnd shiftEarlyEdit 11609 1024

private theorem shiftEarlyCheck :
    bed.Recognized (Ray.walk (updated true true false 3080 27) 11609) 1 133 sends := by
  rw [←shiftEarlyApplied,shiftEarlyEnd_certified]
  decide +kernel

theorem shiftEarly : Watched.Control.First (edit n true true false 3080 27) (1908945+129*n) := by
  rw [show 1908945+129*n=11609+(133+129*(14708+n-1)) by omega]
  exact (changed n true true false (t:=3080) (u:=11609) 27 (by decide)).report (by decide) (by decide) shiftEarlyCheck

private def shiftLateInput : Nat := wireTop% initial 29378 0x1faef24ed38
private theorem shiftLateValue : shiftLateInput=whole true true true := by decide +kernel
canalWalk shiftLateAt shiftLateInput 3080 1024
private def shiftLateEdit : Nat := laneCheckpoint% shiftLateAt 0 29419 29405
private theorem shiftLateApplied : shiftLateEdit=updated true true true 3080 27 := by
  rw [updated,←shiftLateValue,shiftLateAt_certified]
  decide +kernel
canalWalk shiftLateEnd shiftLateEdit 11609 1024

private theorem shiftLateCheck :
    bed.Recognized (Ray.walk (updated true true true 3080 27) 11609) 1 146 sends := by
  rw [←shiftLateApplied,shiftLateEnd_certified]
  decide +kernel

theorem shiftLate : Watched.Control.First (edit n true true true 3080 27) (1908958+129*n) := by
  rw [show 1908958+129*n=11609+(146+129*(14708+n-1)) by omega]
  exact (changed n true true true (t:=3080) (u:=11609) 27 (by decide)).report (by decide) (by decide) shiftLateCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
