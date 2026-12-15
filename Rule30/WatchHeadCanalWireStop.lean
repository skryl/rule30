import Rule30.WatchHeadCanalWire

/-! Full-ray certificates for vetoLate, vetoEarly, blockLate, blockEarly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def vetoLateInput : Nat := wireTop% initial 29378 0x1fae724ed38
private theorem vetoLateValue : vetoLateInput=whole true true false := by decide +kernel
canalWalk vetoLateAt vetoLateInput 3272 1024
private def vetoLateEdit : Nat := laneCheckpoint% vetoLateAt 0 29419 29395
private theorem vetoLateApplied : vetoLateEdit=updated true true false 3272 17 := by
  rw [updated,←vetoLateValue,vetoLateAt_certified]
  decide +kernel
canalWalk vetoLateEnd vetoLateEdit 11417 1024

private theorem vetoLateCheck :
    bed.Recognized (Ray.walk (updated true true false 3272 17) 11417) 1 265 sleeps := by
  rw [←vetoLateApplied,vetoLateEnd_certified]
  decide +kernel

theorem vetoLate : ¬Watched.alarm.eventually (edit n true true false 3272 17) :=
  (changed n true true false (t:=3272) (u:=11417) 17 (by decide)).reject (by decide) (by decide) vetoLateCheck

private def vetoEarlyInput : Nat := wireTop% initial 29378 0x1faef24ed38
private theorem vetoEarlyValue : vetoEarlyInput=whole true true true := by decide +kernel
canalWalk vetoEarlyAt vetoEarlyInput 3144 1024
private def vetoEarlyEdit : Nat := laneCheckpoint% vetoEarlyAt 0 29419 29397
private theorem vetoEarlyApplied : vetoEarlyEdit=updated true true true 3144 19 := by
  rw [updated,←vetoEarlyValue,vetoEarlyAt_certified]
  decide +kernel
canalWalk vetoEarlyEnd vetoEarlyEdit 11545 1024

private theorem vetoEarlyCheck :
    bed.Recognized (Ray.walk (updated true true true 3144 19) 11545) 1 291 sleeps := by
  rw [←vetoEarlyApplied,vetoEarlyEnd_certified]
  decide +kernel

theorem vetoEarly : ¬Watched.alarm.eventually (edit n true true true 3144 19) :=
  (changed n true true true (t:=3144) (u:=11545) 19 (by decide)).reject (by decide) (by decide) vetoEarlyCheck

private def blockLateInput : Nat := wireTop% initial 29378 0x1fae724ed38
private theorem blockLateValue : blockLateInput=whole true true false := by decide +kernel
canalWalk blockLateAt blockLateInput 3080 1024
private def blockLateEdit : Nat := laneCheckpoint% blockLateAt 0 29419 29395
private theorem blockLateApplied : blockLateEdit=updated true true false 3080 17 := by
  rw [updated,←blockLateValue,blockLateAt_certified]
  decide +kernel
canalWalk blockLateEnd blockLateEdit 11609 1024

private theorem blockLateCheck :
    bed.Recognized (Ray.walk (updated true true false 3080 17) 11609) 1 213 sleeps := by
  rw [←blockLateApplied,blockLateEnd_certified]
  decide +kernel

theorem blockLate : ¬Watched.alarm.eventually (edit n true true false 3080 17) :=
  (changed n true true false (t:=3080) (u:=11609) 17 (by decide)).reject (by decide) (by decide) blockLateCheck

private def blockEarlyInput : Nat := wireTop% initial 29378 0x1faef24ed38
private theorem blockEarlyValue : blockEarlyInput=whole true true true := by decide +kernel
canalWalk blockEarlyAt blockEarlyInput 3080 1024
private def blockEarlyEdit : Nat := laneCheckpoint% blockEarlyAt 0 29419 29397
private theorem blockEarlyApplied : blockEarlyEdit=updated true true true 3080 19 := by
  rw [updated,←blockEarlyValue,blockEarlyAt_certified]
  decide +kernel
canalWalk blockEarlyEnd blockEarlyEdit 11609 1024

private theorem blockEarlyCheck :
    bed.Recognized (Ray.walk (updated true true true 3080 19) 11609) 1 369 sleeps := by
  rw [←blockEarlyApplied,blockEarlyEnd_certified]
  decide +kernel

theorem blockEarly : ¬Watched.alarm.eventually (edit n true true true 3080 19) :=
  (changed n true true true (t:=3080) (u:=11609) 19 (by decide)).reject (by decide) (by decide) blockEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
