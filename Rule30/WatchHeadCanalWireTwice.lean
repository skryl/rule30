import Rule30.WatchHeadCanalWireSwap
import Rule30.WatchHeadCanalWireClock

/-! After a second-symbol edit, veto the mark at the other input's
reference site and tick. Both reference sites are guaranteed
by a physical clock on the corresponding intact input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
open Watched.Control.Motion.Vault (Ray.walk)
set_option exponentiation.threshold 80000

def twice (n : Nat) (b : Bool) (u k : Nat) :=
  flip (run (edit n true true b 3080 27) u) (root n+↑k+↑(3080+u:Nat))
def revised (b : Bool) (u k : Nat) :=
  Ray.walk (updated true true b 3080 27) u ^^^ 2^(29378+k)

theorem twiceReached (n : Nat) (b : Bool) {u d : Nat} (k : Nat) (h : 3080+u+d=14689) :
    bed.Segment n bed.T (run (twice n b u k) d) (Ray.walk (revised b u k) d) := by
  have q := (((((start n true true b).after 3080).changed 27).after u).changed k).after d
  rw [Nat.zero_add,h] at q
  exact q

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def fromLateInput : Nat := wireTop% initial 29378 0x1fae724ed38
private theorem fromLateValue : fromLateInput=whole true true false := by decide +kernel
canalWalk fromLateBorn fromLateInput 3080 1024
private def fromLateEdit : Nat := laneCheckpoint% fromLateBorn 0 29419 29405
private theorem fromLateApplied : fromLateEdit=updated true true false 3080 27 := by
  rw [updated,←fromLateValue,fromLateBorn_certified]
  decide +kernel
canalWalk fromLateCurrent fromLateEdit 64 1024
private def fromLateVeto : Nat := laneCheckpoint% fromLateCurrent 0 29419 29397
private theorem fromLateChanged : fromLateVeto=revised false 64 19 := by
  rw [revised,←fromLateApplied,fromLateCurrent_certified]
  decide +kernel
canalWalk fromLateEnd fromLateVeto 11545 1024

private theorem fromLateCheck :
    bed.Recognized (Ray.walk (revised false 64 19) 11545) 1 239 sleeps := by
  rw [←fromLateChanged,fromLateEnd_certified]
  decide +kernel

theorem fromLate : ¬Watched.alarm.eventually (twice n false 64 19) :=
  (twiceReached n false (u:=64) (d:=11545) 19 (by decide)).reject
    (by decide) (by decide) fromLateCheck

private def fromEarlyInput : Nat := wireTop% initial 29378 0x1faef24ed38
private theorem fromEarlyValue : fromEarlyInput=whole true true true := by decide +kernel
canalWalk fromEarlyBorn fromEarlyInput 3080 1024
private def fromEarlyEdit : Nat := laneCheckpoint% fromEarlyBorn 0 29419 29405
private theorem fromEarlyApplied : fromEarlyEdit=updated true true true 3080 27 := by
  rw [updated,←fromEarlyValue,fromEarlyBorn_certified]
  decide +kernel
canalWalk fromEarlyCurrent fromEarlyEdit 192 1024
private def fromEarlyVeto : Nat := laneCheckpoint% fromEarlyCurrent 0 29419 29395
private theorem fromEarlyChanged : fromEarlyVeto=revised true 192 17 := by
  rw [revised,←fromEarlyApplied,fromEarlyCurrent_certified]
  decide +kernel
canalWalk fromEarlyEnd fromEarlyVeto 11417 1024

private theorem fromEarlyCheck :
    bed.Recognized (Ray.walk (revised true 192 17) 11417) 1 252 sleeps := by
  rw [←fromEarlyChanged,fromEarlyEnd_certified]
  decide +kernel

theorem fromEarly : ¬Watched.alarm.eventually (twice n true 192 17) :=
  (twiceReached n true (u:=192) (d:=11417) 17 (by decide)).reject
    (by decide) (by decide) fromEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
