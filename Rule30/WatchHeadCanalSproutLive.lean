import Rule30.WatchHeadCanalSprout

/-! Full-ray certificates for late, early. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def lateInput : Nat := wireTop% initial 52454 0x3542d912870c6e
private theorem lateValue : lateInput=whole false true false := by decide +kernel
canalWalk lateEnd lateInput 26227 1024

private theorem lateCheck :
    bed.Recognized (Ray.walk (whole false true false) 26227) 1 365 sends := by
  rw [←lateValue,lateEnd_certified]
  decide +kernel

theorem late : Watched.Control.First (place n false true false) (3411939+129*n) := by
  rw [show 3411939+129*n=26227+(365+129*(26244+n-1)) by omega]
  exact (output n false true false).report (by decide) (by decide) lateCheck

private def earlyInput : Nat := wireTop% initial 52454 0x3546d912870c6e
private theorem earlyValue : earlyInput=whole true true false := by decide +kernel
canalWalk earlyEnd earlyInput 26227 1024

private theorem earlyCheck :
    bed.Recognized (Ray.walk (whole true true false) 26227) 1 144 sends := by
  rw [←earlyValue,earlyEnd_certified]
  decide +kernel

theorem early : Watched.Control.First (place n true true false) (3411718+129*n) := by
  rw [show 3411718+129*n=26227+(144+129*(26244+n-1)) by omega]
  exact (output n true true false).report (by decide) (by decide) earlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
