import Rule30.WatchHeadCanalRunwayInputs

/-! Full-ray certificates for denyBirth, denyParent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 120000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def denyBirthInput : Nat := canalTop% initial 0x1f5e68ec78
private theorem denyBirthValue : denyBirthInput=whole [true,false] := by decide +kernel
canalWalk denyBirthAt denyBirthInput 770 1024
private def denyBirthEdit : Nat := laneCheckpoint% denyBirthAt 0 66333 66314
private theorem denyBirthApplied : denyBirthEdit=updated [true,false] 770 18 := by
  rw [updated,←denyBirthValue,denyBirthAt_certified]
  decide +kernel
canalWalk denyBirthEnd denyBirthEdit 32378 1024

private theorem denyBirthCheck :
    Recognized (Ray.walk (updated [true,false] 770 18) 32378) 1 192 sleeps := by
  rw [←denyBirthApplied,denyBirthEnd_certified]
  decide +kernel

theorem denyBirth : ¬Watched.alarm.eventually (edit n [true,false] 770 18) :=
  (changed n [true,false] (t:=770) (u:=32378) 18 (by decide)).reject
    (by decide) (by decide) denyBirthCheck

private def denyParentInput : Nat := canalTop% initial 0x1f5e68ec78
private theorem denyParentValue : denyParentInput=whole [true,false] := by decide +kernel
canalWalk denyParentAt denyParentInput 818 1024
private def denyParentEdit : Nat := laneCheckpoint% denyParentAt 0 66333 66314
private theorem denyParentApplied : denyParentEdit=updated [true,false] 818 18 := by
  rw [updated,←denyParentValue,denyParentAt_certified]
  decide +kernel
canalWalk denyParentEnd denyParentEdit 32330 1024

private theorem denyParentCheck :
    Recognized (Ray.walk (updated [true,false] 818 18) 32330) 1 231 sleeps := by
  rw [←denyParentApplied,denyParentEnd_certified]
  decide +kernel

theorem denyParent : ¬Watched.alarm.eventually (edit n [true,false] 818 18) :=
  (changed n [true,false] (t:=818) (u:=32330) 18 (by decide)).reject
    (by decide) (by decide) denyParentCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
