import Rule30.WatchHeadCanalRunwayInputs

/-! Full-ray certificates for zeroZero, zero, vacant. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 120000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def zeroZeroInput : Nat := canalTop% initial 0x1e5f48ec78
private theorem zeroZeroValue : zeroZeroInput=whole [false,false] := by decide +kernel
canalWalk zeroZeroEnd zeroZeroInput 33148 1024

private theorem zeroZeroCheck :
    Recognized (Ray.walk (whole [false,false]) 33148) 1 231 sleeps := by
  rw [←zeroZeroValue,zeroZeroEnd_certified]
  decide +kernel

theorem zeroZero : ¬Watched.alarm.eventually (place n [false,false]) :=
  (output n [false,false]).reject (by decide) (by decide) zeroZeroCheck

private def zeroInput : Nat := canalTop% initial 0x1e5f68ec34
private theorem zeroValue : zeroInput=whole [false] := by decide +kernel
canalWalk zeroEnd zeroInput 33148 1024

private theorem zeroCheck :
    Recognized (Ray.walk (whole [false]) 33148) 1 231 sleeps := by
  rw [←zeroValue,zeroEnd_certified]
  decide +kernel

theorem zero : ¬Watched.alarm.eventually (place n [false]) :=
  (output n [false]).reject (by decide) (by decide) zeroCheck

private def vacantInput : Nat := canalTop% initial 0x1e5f68ea78
private theorem vacantValue : vacantInput=whole [] := by decide +kernel
canalWalk vacantEnd vacantInput 33148 1024

private theorem vacantCheck :
    Recognized (Ray.walk (whole []) 33148) 0 11 sleeps := by
  rw [←vacantValue,vacantEnd_certified]
  decide +kernel

theorem vacant : ¬Watched.alarm.eventually (place n []) :=
  (output n []).reject (by decide) (by decide) vacantCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
