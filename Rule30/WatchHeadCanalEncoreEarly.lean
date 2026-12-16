import Rule30.WatchHeadCanalEncoreEdit

/-! Certified eastern neighborhoods for launch and lock tests. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
open Chime (Input key)
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def solidOff0110 : Nat := wireTop% solidOffCopy 51236 0x1a8dac0f7ee
private theorem solidOff0110_value : changed false false (false,true,true,false)=solidOff0110 := by
  rw [changed,solidOffCopy_eq]
  decide +kernel

canalWalk solidOff0110End solidOff0110 19844 1024
private theorem solidOff0110_check :
    bed.Recognized (Ray.walk (changed false false (false,true,true,false)) 19844) 0 9 sleeps := by
  rw [solidOff0110_value,solidOff0110End_certified]
  decide +kernel

theorem solidOff0110_lock : ¬Watched.alarm.eventually (revised n false false (false,true,true,false)) :=
  (altered n false false (false,true,true,false)).reject (by decide) (by decide) solidOff0110_check

private def missOff0110 : Nat := wireTop% missOffCopy 51236 0x1a8c34ca528
private theorem missOff0110_value : changed true false (false,true,true,false)=missOff0110 := by
  rw [changed,missOffCopy_eq]
  decide +kernel

canalWalk missOff0110End missOff0110 19844 1024
private theorem missOff0110_check :
    bed.Recognized (Ray.walk (changed true false (false,true,true,false)) 19844) 1 229 sleeps := by
  rw [missOff0110_value,missOff0110End_certified]
  decide +kernel

theorem missOff0110_lock : ¬Watched.alarm.eventually (revised n true false (false,true,true,false)) :=
  (altered n true false (false,true,true,false)).reject (by decide) (by decide) missOff0110_check

theorem forged (m : Bool) : ¬Watched.alarm.eventually (revised n m false key) := by
  cases m
  · exact solidOff0110_lock n
  exact missOff0110_lock n

def cut (m u : Bool) (t j : Nat) :=
  flip (run (place n m u) t) (root n+↑j+↑t)
private def updated (m u : Bool) (t j : Nat) :=
  Ray.walk (whole m u) t ^^^ 2^(51236+j)
private theorem reached (m u : Bool) {t v : Nat} (j : Nat) (h : t+v=25618) :
    bed.Segment n bed.T (run (cut n m u t j) v) (Ray.walk (updated m u t j) v) := by
  have q := (((start n m u).after t).changed j).after v
  rw [Nat.zero_add,h] at q
  exact q

canalWalk solidOnCut18Before solidOn 18 1024
private def solidOnCut18 : Nat := wireTop% solidOnCut18Before 51236 0x1a8dff2c392
private theorem solidOnCut18_value : updated false true 18 29=solidOnCut18 := by
  rw [updated,←solidOn_eq,solidOnCut18Before_certified]
  decide +kernel

canalWalk solidOnCut18End solidOnCut18 25600 1024
private theorem solidOnCut18_check :
    bed.Recognized (Ray.walk (updated false true 18 29) 25600) 0 9 sleeps := by
  rw [solidOnCut18_value,solidOnCut18End_certified]
  decide +kernel

theorem solidOnCut18_silent : ¬Watched.alarm.eventually (cut n false true 18 29) :=
  (reached n false true (t:=18) (v:=25600) 29 (by decide)).reject
    (by decide) (by decide) solidOnCut18_check

canalWalk missOnCut18Before missOn 18 1024
private def missOnCut18 : Nat := wireTop% missOnCut18Before 51236 0x1a8c1df9a34
private theorem missOnCut18_value : updated true true 18 29=missOnCut18 := by
  rw [updated,←missOn_eq,missOnCut18Before_certified]
  decide +kernel

canalWalk missOnCut18End missOnCut18 25600 1024
private theorem missOnCut18_check :
    bed.Recognized (Ray.walk (updated true true 18 29) 25600) 0 100 sleeps := by
  rw [missOnCut18_value,missOnCut18End_certified]
  decide +kernel

theorem missOnCut18_silent : ¬Watched.alarm.eventually (cut n true true 18 29) :=
  (reached n true true (t:=18) (v:=25600) 29 (by decide)).reject
    (by decide) (by decide) missOnCut18_check

canalWalk solidOffCut18Before solidOff 18 1024
private def solidOffCut18 : Nat := wireTop% solidOffCut18Before 51236 0x1a879ffd2d2
private theorem solidOffCut18_value : updated false false 18 29=solidOffCut18 := by
  rw [updated,←solidOff_eq,solidOffCut18Before_certified]
  decide +kernel

canalWalk solidOffCut18End solidOffCut18 25600 1024
private theorem solidOffCut18_check :
    bed.Recognized (Ray.walk (updated false false 18 29) 25600) 0 35 sleeps := by
  rw [solidOffCut18_value,solidOffCut18End_certified]
  decide +kernel

theorem solidOffCut18_silent : ¬Watched.alarm.eventually (cut n false false 18 29) :=
  (reached n false false (t:=18) (v:=25600) 29 (by decide)).reject
    (by decide) (by decide) solidOffCut18_check

canalWalk missOffCut18Before missOff 18 1024
private def missOffCut18 : Nat := wireTop% missOffCut18Before 51236 0x1a866c7ce9c
private theorem missOffCut18_value : updated true false 18 29=missOffCut18 := by
  rw [updated,←missOff_eq,missOffCut18Before_certified]
  decide +kernel

canalWalk missOffCut18End missOffCut18 25600 1024
private theorem missOffCut18_check :
    bed.Recognized (Ray.walk (updated true false 18 29) 25600) 0 9 sleeps := by
  rw [missOffCut18_value,missOffCut18End_certified]
  decide +kernel

theorem missOffCut18_silent : ¬Watched.alarm.eventually (cut n true false 18 29) :=
  (reached n true false (t:=18) (v:=25600) 29 (by decide)).reject
    (by decide) (by decide) missOffCut18_check

canalWalk solidOnCut382Before solidOn 382 1024
private def solidOnCut382 : Nat := wireTop% solidOnCut382Before 51236 0x1a844416af4
private theorem solidOnCut382_value : updated false true 382 23=solidOnCut382 := by
  rw [updated,←solidOn_eq,solidOnCut382Before_certified]
  decide +kernel

canalWalk solidOnCut382End solidOnCut382 25236 1024
private theorem solidOnCut382_check :
    bed.Recognized (Ray.walk (updated false true 382 23) 25236) 0 9 sleeps := by
  rw [solidOnCut382_value,solidOnCut382End_certified]
  decide +kernel

theorem solidOnCut382_silent : ¬Watched.alarm.eventually (cut n false true 382 23) :=
  (reached n false true (t:=382) (v:=25236) 23 (by decide)).reject
    (by decide) (by decide) solidOnCut382_check

canalWalk missOnCut382Before missOn 382 1024
private def missOnCut382 : Nat := wireTop% missOnCut382Before 51236 0x1a85d7ede4e
private theorem missOnCut382_value : updated true true 382 23=missOnCut382 := by
  rw [updated,←missOn_eq,missOnCut382Before_certified]
  decide +kernel

canalWalk missOnCut382End missOnCut382 25236 1024
private theorem missOnCut382_check :
    bed.Recognized (Ray.walk (updated true true 382 23) 25236) 0 9 sleeps := by
  rw [missOnCut382_value,missOnCut382End_certified]
  decide +kernel

theorem missOnCut382_silent : ¬Watched.alarm.eventually (cut n true true 382 23) :=
  (reached n true true (t:=382) (v:=25236) 23 (by decide)).reject
    (by decide) (by decide) missOnCut382_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
