import Rule30.WatchHeadCanalWire

/-! A mid-run program edit when the first data bit is zero. Both
unchanged programs are silent. The edit reports exactly for a final one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def unusedLowInput : Nat := wireTop% initial 29378 0x1d8e724ed38
private theorem unusedLowValue : unusedLowInput=whole false false false := by decide +kernel
canalWalk unusedLowAt unusedLowInput 7 1024
private def unusedLowEdit : Nat := laneCheckpoint% unusedLowAt 0 29419 29415
private theorem unusedLowApplied : unusedLowEdit=updated false false false 7 37 := by
  rw [updated,←unusedLowValue,unusedLowAt_certified]
  decide +kernel
canalWalk unusedLowEnd unusedLowEdit 14682 1024

private theorem unusedLowCheck :
    bed.Recognized (Ray.walk (updated false false false 7 37) 14682) 1 265 sleeps := by
  rw [←unusedLowApplied,unusedLowEnd_certified]
  decide +kernel

theorem unusedLow : ¬Watched.alarm.eventually (edit n false false false 7 37) :=
  (changed n false false false (t:=7) (u:=14682) 37 (by decide)).reject (by decide) (by decide) unusedLowCheck

private def unusedHighInput : Nat := wireTop% initial 29378 0x1f8e724ed38
private theorem unusedHighValue : unusedHighInput=whole true false false := by decide +kernel
canalWalk unusedHighAt unusedHighInput 7 1024
private def unusedHighEdit : Nat := laneCheckpoint% unusedHighAt 0 29419 29415
private theorem unusedHighApplied : unusedHighEdit=updated true false false 7 37 := by
  rw [updated,←unusedHighValue,unusedHighAt_certified]
  decide +kernel
canalWalk unusedHighEnd unusedHighEdit 14682 1024

private theorem unusedHighCheck :
    bed.Recognized (Ray.walk (updated true false false 7 37) 14682) 1 473 sleeps := by
  rw [←unusedHighApplied,unusedHighEnd_certified]
  decide +kernel

theorem unusedHigh : ¬Watched.alarm.eventually (edit n true false false 7 37) :=
  (changed n true false false (t:=7) (u:=14682) 37 (by decide)).reject (by decide) (by decide) unusedHighCheck

private def straySetInput : Nat := wireTop% initial 29378 0x1d8ef24ed38
private theorem straySetValue : straySetInput=whole false false true := by decide +kernel
canalWalk straySetAt straySetInput 7 1024
private def straySetEdit : Nat := laneCheckpoint% straySetAt 0 29419 29415
private theorem straySetApplied : straySetEdit=updated false false true 7 37 := by
  rw [updated,←straySetValue,straySetAt_certified]
  decide +kernel
canalWalk straySetEnd straySetEdit 14682 1024

private theorem straySetCheck :
    bed.Recognized (Ray.walk (updated false false true 7 37) 14682) 2 587 sends := by
  rw [←straySetApplied,straySetEnd_certified]
  decide +kernel

theorem straySet : Watched.Control.First (edit n false false true 7 37) (1912343+129*n) := by
  rw [show 1912343+129*n=14682+(587+129*(14708+n-2)) by omega]
  exact (changed n false false true (t:=7) (u:=14682) 37 (by decide)).report (by decide) (by decide) straySetCheck

private def strayClearInput : Nat := wireTop% initial 29378 0x1f8ef24ed38
private theorem strayClearValue : strayClearInput=whole true false true := by decide +kernel
canalWalk strayClearAt strayClearInput 7 1024
private def strayClearEdit : Nat := laneCheckpoint% strayClearAt 0 29419 29415
private theorem strayClearApplied : strayClearEdit=updated true false true 7 37 := by
  rw [updated,←strayClearValue,strayClearAt_certified]
  decide +kernel
canalWalk strayClearEnd strayClearEdit 14682 1024

private theorem strayClearCheck :
    bed.Recognized (Ray.walk (updated true false true 7 37) 14682) 1 354 sends := by
  rw [←strayClearApplied,strayClearEnd_certified]
  decide +kernel

theorem strayClear : Watched.Control.First (edit n true false true 7 37) (1912239+129*n) := by
  rw [show 1912239+129*n=14682+(354+129*(14708+n-1)) by omega]
  exact (changed n true false true (t:=7) (u:=14682) 37 (by decide)).report (by decide) (by decide) strayClearCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
