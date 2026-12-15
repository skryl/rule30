import Rule30.WatchHeadCanalWire

/-! Full-ray certificates for coldZero, coldOne, quietZero, quietOne. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def coldZeroInput : Nat := wireTop% initial 29378 0x1f8e724ed38
private theorem coldZeroValue : coldZeroInput=whole true false false := by decide +kernel
canalWalk coldZeroEnd coldZeroInput 14689 1024

private theorem coldZeroCheck :
    bed.Recognized (Ray.walk (whole true false false) 14689) 1 252 sleeps := by
  rw [←coldZeroValue,coldZeroEnd_certified]
  decide +kernel

theorem coldZero : ¬Watched.alarm.eventually (place n true false false) :=
  (output n true false false).reject (by decide) (by decide) coldZeroCheck

private def coldOneInput : Nat := wireTop% initial 29378 0x1f8ef24ed38
private theorem coldOneValue : coldOneInput=whole true false true := by decide +kernel
canalWalk coldOneEnd coldOneInput 14689 1024

private theorem coldOneCheck :
    bed.Recognized (Ray.walk (whole true false true) 14689) 1 304 sleeps := by
  rw [←coldOneValue,coldOneEnd_certified]
  decide +kernel

theorem coldOne : ¬Watched.alarm.eventually (place n true false true) :=
  (output n true false true).reject (by decide) (by decide) coldOneCheck

private def quietZeroInput : Nat := wireTop% initial 29378 0x1d8e724ed38
private theorem quietZeroValue : quietZeroInput=whole false false false := by decide +kernel
canalWalk quietZeroEnd quietZeroInput 14689 1024

private theorem quietZeroCheck :
    bed.Recognized (Ray.walk (whole false false false) 14689) 1 304 sleeps := by
  rw [←quietZeroValue,quietZeroEnd_certified]
  decide +kernel

theorem quietZero : ¬Watched.alarm.eventually (place n false false false) :=
  (output n false false false).reject (by decide) (by decide) quietZeroCheck

private def quietOneInput : Nat := wireTop% initial 29378 0x1d8ef24ed38
private theorem quietOneValue : quietOneInput=whole false false true := by decide +kernel
canalWalk quietOneEnd quietOneInput 14689 1024

private theorem quietOneCheck :
    bed.Recognized (Ray.walk (whole false false true) 14689) 1 239 sleeps := by
  rw [←quietOneValue,quietOneEnd_certified]
  decide +kernel

theorem quietOne : ¬Watched.alarm.eventually (place n false false true) :=
  (output n false false true).reject (by decide) (by decide) quietOneCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
