import Rule30.WatchHeadCanalRunwayInputs

/-! Full-ray certificates for late. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 120000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def lateInput : Nat := canalTop% initial 0x1f5e68ec78
private theorem lateValue : lateInput=whole [true,false] := by decide +kernel
canalWalk lateEnd lateInput 33148 1024

private theorem lateCheck :
    Recognized (Ray.walk (whole [true,false]) 33148) 1 385 sends := by
  rw [←lateValue,lateEnd_certified]
  decide +kernel

theorem late : Watched.Control.First (place n [true,false]) (4312592+129*n) := by
  rw [show 4312592+129*n=33148+(385+129*(33172+n-1)) by omega]
  exact (output n [true,false]).report (by decide) (by decide) lateCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
