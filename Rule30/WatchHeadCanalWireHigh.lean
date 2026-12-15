import Rule30.WatchHeadCanalWire

/-! Full-ray certificates for long, short, blankLate, blankEarly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def longInput : Nat := wireTop% initial 29378 0x1fae724ed38
private theorem longValue : longInput=whole true true false := by decide +kernel
canalWalk longEnd longInput 14689 1024

private theorem longCheck :
    bed.Recognized (Ray.walk (whole true true false) 14689) 1 146 sends := by
  rw [←longValue,longEnd_certified]
  decide +kernel

theorem long : Watched.Control.First (place n true true false) (1912038+129*n) := by
  rw [show 1912038+129*n=14689+(146+129*(14708+n-1)) by omega]
  exact (output n true true false).report (by decide) (by decide) longCheck

private def shortInput : Nat := wireTop% initial 29378 0x1faef24ed38
private theorem shortValue : shortInput=whole true true true := by decide +kernel
canalWalk shortEnd shortInput 14689 1024

private theorem shortCheck :
    bed.Recognized (Ray.walk (whole true true true) 14689) 1 133 sends := by
  rw [←shortValue,shortEnd_certified]
  decide +kernel

theorem short : Watched.Control.First (place n true true true) (1912025+129*n) := by
  rw [show 1912025+129*n=14689+(133+129*(14708+n-1)) by omega]
  exact (output n true true true).report (by decide) (by decide) shortCheck

private def blankLateInput : Nat := wireTop% initial 29378 0x1dae724ed38
private theorem blankLateValue : blankLateInput=whole false true false := by decide +kernel
canalWalk blankLateEnd blankLateInput 14689 1024

private theorem blankLateCheck :
    bed.Recognized (Ray.walk (whole false true false) 14689) 1 252 sleeps := by
  rw [←blankLateValue,blankLateEnd_certified]
  decide +kernel

theorem blankLate : ¬Watched.alarm.eventually (place n false true false) :=
  (output n false true false).reject (by decide) (by decide) blankLateCheck

private def blankEarlyInput : Nat := wireTop% initial 29378 0x1daef24ed38
private theorem blankEarlyValue : blankEarlyInput=whole false true true := by decide +kernel
canalWalk blankEarlyEnd blankEarlyInput 14689 1024

private theorem blankEarlyCheck :
    bed.Recognized (Ray.walk (whole false true true) 14689) 1 200 sleeps := by
  rw [←blankEarlyValue,blankEarlyEnd_certified]
  decide +kernel

theorem blankEarly : ¬Watched.alarm.eventually (place n false true true) :=
  (output n false true true).reject (by decide) (by decide) blankEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
