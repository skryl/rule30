import Rule30.WatchHeadCanalRunwayTwice

/-! A second edit restores a packet after a single-site veto. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 120000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def baseline : Nat := canalTop% initial 0x1f5e68ec78
private theorem encoded : baseline=whole [true,false] := by decide +kernel
canalWalk beforeFirst baseline 818 1024
private def firstEdit : Nat := laneCheckpoint% beforeFirst 0 66333 66314
private theorem firstApplied : firstEdit=updated [true,false] 818 18 := by
  rw [updated,←encoded,beforeFirst_certified]
  decide +kernel
canalWalk beforeSecond firstEdit 6272 1024
private def secondEdit : Nat := laneCheckpoint% beforeSecond 0 66333 66304
private theorem secondApplied : secondEdit=revised [true,false] 818 18 6272 8 := by
  rw [revised,←firstApplied,beforeSecond_certified]
  decide +kernel
canalWalk restored secondEdit 26058 1024

private theorem checked :
    Recognized (Ray.walk (revised [true,false] 818 18 6272 8) 26058) 2 267 sends := by
  rw [←secondApplied,restored_certified]
  decide +kernel

theorem lostParent : run (edit n [true,false] 818 18) 6272
    (root n+↑(8:Nat)+↑(7090:Nat))=true := by
  have h := altered n [true,false] 818 18 6272 8
  rw [←firstApplied,beforeSecond_certified,show 818+6272=7090 by decide] at h
  rw [h]
  decide +kernel

theorem restoreParent :
    Watched.Control.First (twice n [true,false] 818 18 6272 8) (4305255+129*n) := by
  rw [show 4305255+129*n=26058+(267+129*(33172+n-2)) by omega]
  exact (twiceReached n [true,false] (t:=818) (u:=6272) (d:=26058) 18 8 (by decide)).report
    (by decide) (by decide) checked

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
