import Rule30.WatchHeadCanalWire

/-! Full-ray certificates for clearLate, clearEarly, setLate, setEarly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def clearLateInput : Nat := wireTop% initial 29378 0x1fae724ed38
private theorem clearLateValue : clearLateInput=whole true true false := by decide +kernel
canalWalk clearLateAt clearLateInput 7 1024
private def clearLateEdit : Nat := laneCheckpoint% clearLateAt 0 29419 29415
private theorem clearLateApplied : clearLateEdit=updated true true false 7 37 := by
  rw [updated,←clearLateValue,clearLateAt_certified]
  decide +kernel
canalWalk clearLateEnd clearLateEdit 14682 1024

private theorem clearLateCheck :
    bed.Recognized (Ray.walk (updated true true false 7 37) 14682) 1 226 sleeps := by
  rw [←clearLateApplied,clearLateEnd_certified]
  decide +kernel

theorem clearLate : ¬Watched.alarm.eventually (edit n true true false 7 37) :=
  (changed n true true false (t:=7) (u:=14682) 37 (by decide)).reject (by decide) (by decide) clearLateCheck

private def clearEarlyInput : Nat := wireTop% initial 29378 0x1faef24ed38
private theorem clearEarlyValue : clearEarlyInput=whole true true true := by decide +kernel
canalWalk clearEarlyAt clearEarlyInput 7 1024
private def clearEarlyEdit : Nat := laneCheckpoint% clearEarlyAt 0 29419 29415
private theorem clearEarlyApplied : clearEarlyEdit=updated true true true 7 37 := by
  rw [updated,←clearEarlyValue,clearEarlyAt_certified]
  decide +kernel
canalWalk clearEarlyEnd clearEarlyEdit 14682 1024

private theorem clearEarlyCheck :
    bed.Recognized (Ray.walk (updated true true true 7 37) 14682) 1 265 sleeps := by
  rw [←clearEarlyApplied,clearEarlyEnd_certified]
  decide +kernel

theorem clearEarly : ¬Watched.alarm.eventually (edit n true true true 7 37) :=
  (changed n true true true (t:=7) (u:=14682) 37 (by decide)).reject (by decide) (by decide) clearEarlyCheck

private def setLateInput : Nat := wireTop% initial 29378 0x1dae724ed38
private theorem setLateValue : setLateInput=whole false true false := by decide +kernel
canalWalk setLateAt setLateInput 7 1024
private def setLateEdit : Nat := laneCheckpoint% setLateAt 0 29419 29415
private theorem setLateApplied : setLateEdit=updated false true false 7 37 := by
  rw [updated,←setLateValue,setLateAt_certified]
  decide +kernel
canalWalk setLateEnd setLateEdit 14682 1024

private theorem setLateCheck :
    bed.Recognized (Ray.walk (updated false true false 7 37) 14682) 1 146 sends := by
  rw [←setLateApplied,setLateEnd_certified]
  decide +kernel

theorem setLate : Watched.Control.First (edit n false true false 7 37) (1912031+129*n) := by
  rw [show 1912031+129*n=14682+(146+129*(14708+n-1)) by omega]
  exact (changed n false true false (t:=7) (u:=14682) 37 (by decide)).report (by decide) (by decide) setLateCheck

private def setEarlyInput : Nat := wireTop% initial 29378 0x1daef24ed38
private theorem setEarlyValue : setEarlyInput=whole false true true := by decide +kernel
canalWalk setEarlyAt setEarlyInput 7 1024
private def setEarlyEdit : Nat := laneCheckpoint% setEarlyAt 0 29419 29415
private theorem setEarlyApplied : setEarlyEdit=updated false true true 7 37 := by
  rw [updated,←setEarlyValue,setEarlyAt_certified]
  decide +kernel
canalWalk setEarlyEnd setEarlyEdit 14682 1024

private theorem setEarlyCheck :
    bed.Recognized (Ray.walk (updated false true true 7 37) 14682) 1 133 sends := by
  rw [←setEarlyApplied,setEarlyEnd_certified]
  decide +kernel

theorem setEarly : Watched.Control.First (edit n false true true 7 37) (1912018+129*n) := by
  rw [show 1912018+129*n=14682+(133+129*(14708+n-1)) by omega]
  exact (changed n false true true (t:=7) (u:=14682) 37 (by decide)).report (by decide) (by decide) setEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
