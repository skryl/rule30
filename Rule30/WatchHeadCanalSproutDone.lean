import Rule30.WatchHeadCanalSprout

/-! Full-ray certificates for doneLate, doneEarly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def doneLateInput : Nat := wireTop% initial 52454 0x3542d112870c6e
private theorem doneLateValue : doneLateInput=whole false false false := by decide +kernel
canalWalk doneLateEnd doneLateInput 26227 1024

private theorem doneLateCheck :
    bed.Recognized (Ray.walk (whole false false false) 26227) 1 237 sleeps := by
  rw [←doneLateValue,doneLateEnd_certified]
  decide +kernel

theorem doneLate : ¬Watched.alarm.eventually (place n false false false) :=
  (output n false false false).reject (by decide) (by decide) doneLateCheck

private def doneEarlyInput : Nat := wireTop% initial 52454 0x3546d112870c6e
private theorem doneEarlyValue : doneEarlyInput=whole true false false := by decide +kernel
canalWalk doneEarlyEnd doneEarlyInput 26227 1024

private theorem doneEarlyCheck :
    bed.Recognized (Ray.walk (whole true false false) 26227) 1 315 sleeps := by
  rw [←doneEarlyValue,doneEarlyEnd_certified]
  decide +kernel

theorem doneEarly : ¬Watched.alarm.eventually (place n true false false) :=
  (output n true false false).reject (by decide) (by decide) doneEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
