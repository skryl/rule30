import Rule30.WatchHeadCanalRunwayInputs

/-! Full-ray certificates for one, denyOne. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 120000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def oneInput : Nat := canalTop% initial 0x1f5f68ec34
private theorem oneValue : oneInput=whole [true] := by decide +kernel
canalWalk oneEnd oneInput 33148 1024

private theorem oneCheck :
    Recognized (Ray.walk (whole [true]) 33148) 1 151 sends := by
  rw [←oneValue,oneEnd_certified]
  decide +kernel

theorem one : Watched.Control.First (place n [true]) (4312358+129*n) := by
  rw [show 4312358+129*n=33148+(151+129*(33172+n-1)) by omega]
  exact (output n [true]).report (by decide) (by decide) oneCheck

private def denyOneInput : Nat := canalTop% initial 0x1f5f68ec34
private theorem denyOneValue : denyOneInput=whole [true] := by decide +kernel
canalWalk denyOneAt denyOneInput 98 1024
private def denyOneEdit : Nat := laneCheckpoint% denyOneAt 0 66333 66320
private theorem denyOneApplied : denyOneEdit=updated [true] 98 24 := by
  rw [updated,←denyOneValue,denyOneAt_certified]
  decide +kernel
canalWalk denyOneEnd denyOneEdit 33050 1024

private theorem denyOneCheck :
    Recognized (Ray.walk (updated [true] 98 24) 33050) 1 257 sleeps := by
  rw [←denyOneApplied,denyOneEnd_certified]
  decide +kernel

theorem denyOne : ¬Watched.alarm.eventually (edit n [true] 98 24) :=
  (changed n [true] (t:=98) (u:=33050) 24 (by decide)).reject
    (by decide) (by decide) denyOneCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
