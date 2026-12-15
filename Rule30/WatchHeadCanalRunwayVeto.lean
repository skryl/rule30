import Rule30.WatchHeadCanalRunwayInputs

/-! Full-ray certificates for denyChild, denyEarly, denyBoth. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 120000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def denyChildInput : Nat := canalTop% initial 0x1f5e68ec78
private theorem denyChildValue : denyChildInput=whole [true,false] := by decide +kernel
canalWalk denyChildAt denyChildInput 7090 1024
private def denyChildEdit : Nat := laneCheckpoint% denyChildAt 0 66333 66304
private theorem denyChildApplied : denyChildEdit=updated [true,false] 7090 8 := by
  rw [updated,←denyChildValue,denyChildAt_certified]
  decide +kernel
canalWalk denyChildEnd denyChildEdit 26058 1024

private theorem denyChildCheck :
    Recognized (Ray.walk (updated [true,false] 7090 8) 26058) 1 205 sleeps := by
  rw [←denyChildApplied,denyChildEnd_certified]
  decide +kernel

theorem denyChild : ¬Watched.alarm.eventually (edit n [true,false] 7090 8) :=
  (changed n [true,false] (t:=7090) (u:=26058) 8 (by decide)).reject
    (by decide) (by decide) denyChildCheck

private def denyEarlyInput : Nat := canalTop% initial 0x1e5f68ec78
private theorem denyEarlyValue : denyEarlyInput=whole [false,true] := by decide +kernel
canalWalk denyEarlyAt denyEarlyInput 6 1024
private def denyEarlyEdit : Nat := laneCheckpoint% denyEarlyAt 0 66333 66317
private theorem denyEarlyApplied : denyEarlyEdit=updated [false,true] 6 21 := by
  rw [updated,←denyEarlyValue,denyEarlyAt_certified]
  decide +kernel
canalWalk denyEarlyEnd denyEarlyEdit 33142 1024

private theorem denyEarlyCheck :
    Recognized (Ray.walk (updated [false,true] 6 21) 33142) 2 425 sleeps := by
  rw [←denyEarlyApplied,denyEarlyEnd_certified]
  decide +kernel

theorem denyEarly : ¬Watched.alarm.eventually (edit n [false,true] 6 21) :=
  (changed n [false,true] (t:=6) (u:=33142) 21 (by decide)).reject
    (by decide) (by decide) denyEarlyCheck

private def denyBothInput : Nat := canalTop% initial 0x1f5f68ec78
private theorem denyBothValue : denyBothInput=whole [true,true] := by decide +kernel
canalWalk denyBothAt denyBothInput 770 1024
private def denyBothEdit : Nat := laneCheckpoint% denyBothAt 0 66333 66320
private theorem denyBothApplied : denyBothEdit=updated [true,true] 770 24 := by
  rw [updated,←denyBothValue,denyBothAt_certified]
  decide +kernel
canalWalk denyBothEnd denyBothEdit 32378 1024

private theorem denyBothCheck :
    Recognized (Ray.walk (updated [true,true] 770 24) 32378) 1 231 sleeps := by
  rw [←denyBothApplied,denyBothEnd_certified]
  decide +kernel

theorem denyBoth : ¬Watched.alarm.eventually (edit n [true,true] 770 24) :=
  (changed n [true,true] (t:=770) (u:=32378) 24 (by decide)).reject
    (by decide) (by decide) denyBothCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
