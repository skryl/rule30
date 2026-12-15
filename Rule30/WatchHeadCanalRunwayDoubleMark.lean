import Rule30.WatchHeadCanalRunwayTwice

/-! A second edit restores a packet after a single-site veto. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 120000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def baseline : Nat := canalTop% initial 0x1f5f68ec78
private theorem encoded : baseline=whole [true,true] := by decide +kernel
canalWalk beforeFirst baseline 770 1024
private def firstEdit : Nat := laneCheckpoint% beforeFirst 0 66333 66320
private theorem firstApplied : firstEdit=updated [true,true] 770 24 := by
  rw [updated,←encoded,beforeFirst_certified]
  decide +kernel
canalWalk beforeSecond firstEdit 6288 1024
private def secondEdit : Nat := laneCheckpoint% beforeSecond 0 66333 66301
private theorem secondApplied : secondEdit=revised [true,true] 770 24 6288 5 := by
  rw [revised,←firstApplied,beforeSecond_certified]
  decide +kernel
canalWalk restored secondEdit 26090 1024

private theorem checked :
    Recognized (Ray.walk (revised [true,true] 770 24 6288 5) 26090) 1 138 sends := by
  rw [←secondApplied,restored_certified]
  decide +kernel

theorem lostMark : run (edit n [true,true] 770 24) 6288
    (root n+↑(5:Nat)+↑(7058:Nat))=false := by
  have h := altered n [true,true] 770 24 6288 5
  rw [←firstApplied,beforeSecond_certified,show 770+6288=7058 by decide] at h
  rw [h]
  decide +kernel

theorem restoreMark :
    Watched.Control.First (twice n [true,true] 770 24 6288 5) (4305287+129*n) := by
  rw [show 4305287+129*n=26090+(138+129*(33172+n-1)) by omega]
  exact (twiceReached n [true,true] (t:=770) (u:=6288) (d:=26090) 24 5 (by decide)).report
    (by decide) (by decide) checked

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
