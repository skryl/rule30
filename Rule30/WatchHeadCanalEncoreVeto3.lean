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

private def solidOn1011 : Nat := wireTop% solidOnCopy 51236 0x1a85d6b2c87
private theorem solidOn1011_value : changed false true (true,false,true,true)=solidOn1011 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn1011End solidOn1011 19844 1024
private theorem solidOn1011_check :
    bed.Recognized (Ray.walk (changed false true (true,false,true,true)) 19844) 1 229 sleeps := by
  rw [solidOn1011_value,solidOn1011End_certified]
  decide +kernel

theorem solidOn1011_lock : ¬Watched.alarm.eventually (revised n false true (true,false,true,true)) :=
  (altered n false true (true,false,true,true)).reject (by decide) (by decide) solidOn1011_check

private def solidOn1100 : Nat := wireTop% solidOnCopy 51236 0x1a85d6b8487
private theorem solidOn1100_value : changed false true (true,true,false,false)=solidOn1100 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn1100End solidOn1100 19844 1024
private theorem solidOn1100_check :
    bed.Recognized (Ray.walk (changed false true (true,true,false,false)) 19844) 0 9 sleeps := by
  rw [solidOn1100_value,solidOn1100End_certified]
  decide +kernel

theorem solidOn1100_lock : ¬Watched.alarm.eventually (revised n false true (true,true,false,false)) :=
  (altered n false true (true,true,false,false)).reject (by decide) (by decide) solidOn1100_check

private def solidOn1101 : Nat := wireTop% solidOnCopy 51236 0x1a85d6b8c87
private theorem solidOn1101_value : changed false true (true,true,false,true)=solidOn1101 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn1101End solidOn1101 19844 1024
private theorem solidOn1101_check :
    bed.Recognized (Ray.walk (changed false true (true,true,false,true)) 19844) 0 9 sleeps := by
  rw [solidOn1101_value,solidOn1101End_certified]
  decide +kernel

theorem solidOn1101_lock : ¬Watched.alarm.eventually (revised n false true (true,true,false,true)) :=
  (altered n false true (true,true,false,true)).reject (by decide) (by decide) solidOn1101_check

private def solidOn1110 : Nat := wireTop% solidOnCopy 51236 0x1a85d6ba487
private theorem solidOn1110_value : changed false true (true,true,true,false)=solidOn1110 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn1110End solidOn1110 19844 1024
private theorem solidOn1110_check :
    bed.Recognized (Ray.walk (changed false true (true,true,true,false)) 19844) 0 9 sleeps := by
  rw [solidOn1110_value,solidOn1110End_certified]
  decide +kernel

theorem solidOn1110_lock : ¬Watched.alarm.eventually (revised n false true (true,true,true,false)) :=
  (altered n false true (true,true,true,false)).reject (by decide) (by decide) solidOn1110_check

private def solidOn1111 : Nat := wireTop% solidOnCopy 51236 0x1a85d6bac87
private theorem solidOn1111_value : changed false true (true,true,true,true)=solidOn1111 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn1111End solidOn1111 19844 1024
private theorem solidOn1111_check :
    bed.Recognized (Ray.walk (changed false true (true,true,true,true)) 19844) 0 9 sleeps := by
  rw [solidOn1111_value,solidOn1111End_certified]
  decide +kernel

theorem solidOn1111_lock : ¬Watched.alarm.eventually (revised n false true (true,true,true,true)) :=
  (altered n false true (true,true,true,true)).reject (by decide) (by decide) solidOn1111_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
