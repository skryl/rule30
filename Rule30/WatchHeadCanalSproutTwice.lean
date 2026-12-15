import Rule30.WatchHeadCanalSprout

/-! Earlier pulse edits followed by a second change on the actual
marked tap at the intact launch date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000

def twice (n : Nat) (a : Bool) (t j u : Nat) :=
  flip (run (edit n a true false t j) u) (root n+↑(20:Nat)+↑(t+u:Nat))
def revised (a : Bool) (t j u : Nat) :=
  Ray.walk (updated a true false t j) u ^^^ 2^52474

theorem twiceReached (n : Nat) (a : Bool) {t u d : Nat} (j : Nat) (h : t+u+d=26227) :
    bed.Segment n bed.T (run (twice n a t j u) d) (Ray.walk (revised a t j u) d) := by
  have q := (((((start n a true false).after t).changed j).after u).changed 20).after d
  rw [Nat.zero_add,h] at q
  exact q

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def writerTwiceLateInput : Nat := wireTop% initial 52454 0x3542d912870c6e
private theorem writerTwiceLateValue : writerTwiceLateInput=whole false true false := by decide +kernel
canalWalk writerTwiceLateBorn writerTwiceLateInput 6 1024
private def writerTwiceLateEdit : Nat := laneCheckpoint% writerTwiceLateBorn 0 52508 52489
private theorem writerTwiceLateApplied : writerTwiceLateEdit=updated false true false 6 35 := by
  rw [updated,←writerTwiceLateValue,writerTwiceLateBorn_certified]
  decide +kernel
canalWalk writerTwiceLateCurrent writerTwiceLateEdit 6544 1024
private def writerTwiceLateVeto : Nat := laneCheckpoint% writerTwiceLateCurrent 0 52508 52474
private theorem writerTwiceLateChanged : writerTwiceLateVeto=revised false 6 35 6544 := by
  rw [revised,←writerTwiceLateApplied,writerTwiceLateCurrent_certified]
  decide +kernel
canalWalk writerTwiceLateEnd writerTwiceLateVeto 19677 1024

private theorem writerTwiceLateCheck :
    bed.Recognized (Ray.walk (revised false 6 35 6544) 19677) 1 627 sleeps := by
  rw [←writerTwiceLateChanged,writerTwiceLateEnd_certified]
  decide +kernel

theorem writerTwiceLate : ¬Watched.alarm.eventually (twice n false 6 35 6544) :=
  (twiceReached n false (t:=6) (u:=6544) (d:=19677) 35 (by decide)).reject
    (by decide) (by decide) writerTwiceLateCheck

private def writerTwiceEarlyInput : Nat := wireTop% initial 52454 0x3546d912870c6e
private theorem writerTwiceEarlyValue : writerTwiceEarlyInput=whole true true false := by decide +kernel
canalWalk writerTwiceEarlyBorn writerTwiceEarlyInput 2 1024
private def writerTwiceEarlyEdit : Nat := laneCheckpoint% writerTwiceEarlyBorn 0 52508 52489
private theorem writerTwiceEarlyApplied : writerTwiceEarlyEdit=updated true true false 2 35 := by
  rw [updated,←writerTwiceEarlyValue,writerTwiceEarlyBorn_certified]
  decide +kernel
canalWalk writerTwiceEarlyCurrent writerTwiceEarlyEdit 6544 1024
private def writerTwiceEarlyVeto : Nat := laneCheckpoint% writerTwiceEarlyCurrent 0 52508 52474
private theorem writerTwiceEarlyChanged : writerTwiceEarlyVeto=revised true 2 35 6544 := by
  rw [revised,←writerTwiceEarlyApplied,writerTwiceEarlyCurrent_certified]
  decide +kernel
canalWalk writerTwiceEarlyEnd writerTwiceEarlyVeto 19681 1024

private theorem writerTwiceEarlyCheck :
    bed.Recognized (Ray.walk (revised true 2 35 6544) 19681) 2 574 sleeps := by
  rw [←writerTwiceEarlyChanged,writerTwiceEarlyEnd_certified]
  decide +kernel

theorem writerTwiceEarly : ¬Watched.alarm.eventually (twice n true 2 35 6544) :=
  (twiceReached n true (t:=2) (u:=6544) (d:=19681) 35 (by decide)).reject
    (by decide) (by decide) writerTwiceEarlyCheck

private def skipTwiceLateInput : Nat := wireTop% initial 52454 0x3542d912870c6e
private theorem skipTwiceLateValue : skipTwiceLateInput=whole false true false := by decide +kernel
canalWalk skipTwiceLateBorn skipTwiceLateInput 6166 1024
private def skipTwiceLateEdit : Nat := laneCheckpoint% skipTwiceLateBorn 0 52508 52484
private theorem skipTwiceLateApplied : skipTwiceLateEdit=updated false true false 6166 30 := by
  rw [updated,←skipTwiceLateValue,skipTwiceLateBorn_certified]
  decide +kernel
canalWalk skipTwiceLateCurrent skipTwiceLateEdit 384 1024
private def skipTwiceLateVeto : Nat := laneCheckpoint% skipTwiceLateCurrent 0 52508 52474
private theorem skipTwiceLateChanged : skipTwiceLateVeto=revised false 6166 30 384 := by
  rw [revised,←skipTwiceLateApplied,skipTwiceLateCurrent_certified]
  decide +kernel
canalWalk skipTwiceLateEnd skipTwiceLateVeto 19677 1024

private theorem skipTwiceLateCheck :
    bed.Recognized (Ray.walk (revised false 6166 30 384) 19677) 1 237 sleeps := by
  rw [←skipTwiceLateChanged,skipTwiceLateEnd_certified]
  decide +kernel

theorem skipTwiceLate : ¬Watched.alarm.eventually (twice n false 6166 30 384) :=
  (twiceReached n false (t:=6166) (u:=384) (d:=19677) 30 (by decide)).reject
    (by decide) (by decide) skipTwiceLateCheck

private def skipTwiceEarlyInput : Nat := wireTop% initial 52454 0x3546d912870c6e
private theorem skipTwiceEarlyValue : skipTwiceEarlyInput=whole true true false := by decide +kernel
canalWalk skipTwiceEarlyBorn skipTwiceEarlyInput 6162 1024
private def skipTwiceEarlyEdit : Nat := laneCheckpoint% skipTwiceEarlyBorn 0 52508 52484
private theorem skipTwiceEarlyApplied : skipTwiceEarlyEdit=updated true true false 6162 30 := by
  rw [updated,←skipTwiceEarlyValue,skipTwiceEarlyBorn_certified]
  decide +kernel
canalWalk skipTwiceEarlyCurrent skipTwiceEarlyEdit 384 1024
private def skipTwiceEarlyVeto : Nat := laneCheckpoint% skipTwiceEarlyCurrent 0 52508 52474
private theorem skipTwiceEarlyChanged : skipTwiceEarlyVeto=revised true 6162 30 384 := by
  rw [revised,←skipTwiceEarlyApplied,skipTwiceEarlyCurrent_certified]
  decide +kernel
canalWalk skipTwiceEarlyEnd skipTwiceEarlyVeto 19681 1024

private theorem skipTwiceEarlyCheck :
    bed.Recognized (Ray.walk (revised true 6162 30 384) 19681) 1 692 sleeps := by
  rw [←skipTwiceEarlyChanged,skipTwiceEarlyEnd_certified]
  decide +kernel

theorem skipTwiceEarly : ¬Watched.alarm.eventually (twice n true 6162 30 384) :=
  (twiceReached n true (t:=6162) (u:=384) (d:=19681) 30 (by decide)).reject
    (by decide) (by decide) skipTwiceEarlyCheck

private def birthTwiceLateInput : Nat := wireTop% initial 52454 0x3542d912870c6e
private theorem birthTwiceLateValue : birthTwiceLateInput=whole false true false := by decide +kernel
canalWalk birthTwiceLateBorn birthTwiceLateInput 6166 1024
private def birthTwiceLateEdit : Nat := laneCheckpoint% birthTwiceLateBorn 0 52508 52474
private theorem birthTwiceLateApplied : birthTwiceLateEdit=updated false true false 6166 20 := by
  rw [updated,←birthTwiceLateValue,birthTwiceLateBorn_certified]
  decide +kernel
canalWalk birthTwiceLateCurrent birthTwiceLateEdit 384 1024
private def birthTwiceLateVeto : Nat := laneCheckpoint% birthTwiceLateCurrent 0 52508 52474
private theorem birthTwiceLateChanged : birthTwiceLateVeto=revised false 6166 20 384 := by
  rw [revised,←birthTwiceLateApplied,birthTwiceLateCurrent_certified]
  decide +kernel
canalWalk birthTwiceLateEnd birthTwiceLateVeto 19677 1024

private theorem birthTwiceLateCheck :
    bed.Recognized (Ray.walk (revised false 6166 20 384) 19677) 1 289 sleeps := by
  rw [←birthTwiceLateChanged,birthTwiceLateEnd_certified]
  decide +kernel

theorem birthTwiceLate : ¬Watched.alarm.eventually (twice n false 6166 20 384) :=
  (twiceReached n false (t:=6166) (u:=384) (d:=19677) 20 (by decide)).reject
    (by decide) (by decide) birthTwiceLateCheck

private def birthTwiceEarlyInput : Nat := wireTop% initial 52454 0x3546d912870c6e
private theorem birthTwiceEarlyValue : birthTwiceEarlyInput=whole true true false := by decide +kernel
canalWalk birthTwiceEarlyBorn birthTwiceEarlyInput 6162 1024
private def birthTwiceEarlyEdit : Nat := laneCheckpoint% birthTwiceEarlyBorn 0 52508 52474
private theorem birthTwiceEarlyApplied : birthTwiceEarlyEdit=updated true true false 6162 20 := by
  rw [updated,←birthTwiceEarlyValue,birthTwiceEarlyBorn_certified]
  decide +kernel
canalWalk birthTwiceEarlyCurrent birthTwiceEarlyEdit 384 1024
private def birthTwiceEarlyVeto : Nat := laneCheckpoint% birthTwiceEarlyCurrent 0 52508 52474
private theorem birthTwiceEarlyChanged : birthTwiceEarlyVeto=revised true 6162 20 384 := by
  rw [revised,←birthTwiceEarlyApplied,birthTwiceEarlyCurrent_certified]
  decide +kernel
canalWalk birthTwiceEarlyEnd birthTwiceEarlyVeto 19681 1024

private theorem birthTwiceEarlyCheck :
    bed.Recognized (Ray.walk (revised true 6162 20 384) 19681) 2 509 sleeps := by
  rw [←birthTwiceEarlyChanged,birthTwiceEarlyEnd_certified]
  decide +kernel

theorem birthTwiceEarly : ¬Watched.alarm.eventually (twice n true 6162 20 384) :=
  (twiceReached n true (t:=6162) (u:=384) (d:=19681) 20 (by decide)).reject
    (by decide) (by decide) birthTwiceEarlyCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
