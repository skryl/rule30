import Rule30.WatchHeadCanalRunwayInputs

/-! Full-ray certificates for early, both. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 120000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def earlyInput : Nat := canalTop% initial 0x1e5f68ec78
private theorem earlyValue : earlyInput=whole [false,true] := by decide +kernel
canalWalk earlyEnd earlyInput 33148 1024

private theorem earlyCheck :
    Recognized (Ray.walk (whole [false,true]) 33148) 1 138 sends := by
  rw [←earlyValue,earlyEnd_certified]
  decide +kernel

theorem early : Watched.Control.First (place n [false,true]) (4312345+129*n) := by
  rw [show 4312345+129*n=33148+(138+129*(33172+n-1)) by omega]
  exact (output n [false,true]).report (by decide) (by decide) earlyCheck

private def bothInput : Nat := canalTop% initial 0x1f5f68ec78
private theorem bothValue : bothInput=whole [true,true] := by decide +kernel
canalWalk bothEnd bothInput 33148 1024

private theorem bothCheck :
    Recognized (Ray.walk (whole [true,true]) 33148) 2 332 sends := by
  rw [←bothValue,bothEnd_certified]
  decide +kernel

theorem both : Watched.Control.First (place n [true,true]) (4312410+129*n) := by
  rw [show 4312410+129*n=33148+(332+129*(33172+n-2)) by omega]
  exact (output n [true,true]).report (by decide) (by decide) bothCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
