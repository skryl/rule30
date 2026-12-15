import Rule30.WatchHeadCanalRunwayInputs

/-! Full-ray certificates for denyHead, denyMiss. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 120000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def denyHeadInput : Nat := canalTop% initial 0x1f5e68ec78
private theorem denyHeadValue : denyHeadInput=whole [true,false] := by decide +kernel
private def denyHeadEdit : Nat := laneCheckpoint% denyHeadInput 0 66333 66328
private theorem denyHeadApplied : denyHeadEdit=updated [true,false] 0 32 := by
  rw [updated,←denyHeadValue]
  decide +kernel
canalWalk denyHeadEnd denyHeadEdit 33148 1024

private theorem denyHeadCheck :
    Recognized (Ray.walk (updated [true,false] 0 32) 33148) 1 192 sleeps := by
  rw [←denyHeadApplied,denyHeadEnd_certified]
  decide +kernel

theorem denyHead : ¬Watched.alarm.eventually (edit n [true,false] 0 32) :=
  (changed n [true,false] (t:=0) (u:=33148) 32 (by decide)).reject
    (by decide) (by decide) denyHeadCheck

private def denyMissInput : Nat := canalTop% initial 0x1f5e68ec78
private theorem denyMissValue : denyMissInput=whole [true,false] := by decide +kernel
canalWalk denyMissAt denyMissInput 770 1024
private def denyMissEdit : Nat := laneCheckpoint% denyMissAt 0 66333 66320
private theorem denyMissApplied : denyMissEdit=updated [true,false] 770 24 := by
  rw [updated,←denyMissValue,denyMissAt_certified]
  decide +kernel
canalWalk denyMissEnd denyMissEdit 32378 1024

private theorem denyMissCheck :
    Recognized (Ray.walk (updated [true,false] 770 24) 32378) 1 192 sleeps := by
  rw [←denyMissApplied,denyMissEnd_certified]
  decide +kernel

theorem denyMiss : ¬Watched.alarm.eventually (edit n [true,false] 770 24) :=
  (changed n [true,false] (t:=770) (u:=32378) 24 (by decide)).reject
    (by decide) (by decide) denyMissCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
