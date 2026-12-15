import Rule30.WatchHeadCanalSprout

/-! Full-ray certificates for wildLate, wildEarly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def wildLateInput : Nat := wireTop% initial 52454 0x3542d152870c6e
private theorem wildLateValue : wildLateInput=whole false false true := by decide +kernel
canalWalk wildLateEnd wildLateInput 26227 1024

private theorem wildLateCheck :
    bed.Recognized (Ray.walk (whole false false true) 26227) 1 198 sleeps := by
  rw [←wildLateValue,wildLateEnd_certified]
  decide +kernel

theorem wildLate : ¬Watched.alarm.eventually (place n false false true) :=
  (output n false false true).reject (by decide) (by decide) wildLateCheck

private def wildEarlyInput : Nat := wireTop% initial 52454 0x3546d152870c6e
private theorem wildEarlyValue : wildEarlyInput=whole true false true := by decide +kernel
canalWalk wildEarlyEnd wildEarlyInput 26227 1024

private theorem wildEarlyCheck :
    bed.Recognized (Ray.walk (whole true false true) 26227) 1 354 sleeps := by
  rw [←wildEarlyValue,wildEarlyEnd_certified]
  decide +kernel

theorem wildEarly : ¬Watched.alarm.eventually (place n true false true) :=
  (output n true false true).reject (by decide) (by decide) wildEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
