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

private def solidOn0000 : Nat := wireTop% solidOnCopy 51236 0x1a85d6a0487
private theorem solidOn0000_value : changed false true (false,false,false,false)=solidOn0000 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn0000End solidOn0000 19844 1024
private theorem solidOn0000_check :
    bed.Recognized (Ray.walk (changed false true (false,false,false,false)) 19844) 0 9 sleeps := by
  rw [solidOn0000_value,solidOn0000End_certified]
  decide +kernel

theorem solidOn0000_lock : ¬Watched.alarm.eventually (revised n false true (false,false,false,false)) :=
  (altered n false true (false,false,false,false)).reject (by decide) (by decide) solidOn0000_check

private def solidOn0001 : Nat := wireTop% solidOnCopy 51236 0x1a85d6a0c87
private theorem solidOn0001_value : changed false true (false,false,false,true)=solidOn0001 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn0001End solidOn0001 19844 1024
private theorem solidOn0001_check :
    bed.Recognized (Ray.walk (changed false true (false,false,false,true)) 19844) 0 22 sleeps := by
  rw [solidOn0001_value,solidOn0001End_certified]
  decide +kernel

theorem solidOn0001_lock : ¬Watched.alarm.eventually (revised n false true (false,false,false,true)) :=
  (altered n false true (false,false,false,true)).reject (by decide) (by decide) solidOn0001_check

private def solidOn0010 : Nat := wireTop% solidOnCopy 51236 0x1a85d6a2487
private theorem solidOn0010_value : changed false true (false,false,true,false)=solidOn0010 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn0010End solidOn0010 19844 1024
private theorem solidOn0010_check :
    bed.Recognized (Ray.walk (changed false true (false,false,true,false)) 19844) 0 9 sleeps := by
  rw [solidOn0010_value,solidOn0010End_certified]
  decide +kernel

theorem solidOn0010_lock : ¬Watched.alarm.eventually (revised n false true (false,false,true,false)) :=
  (altered n false true (false,false,true,false)).reject (by decide) (by decide) solidOn0010_check

private def solidOn0011 : Nat := wireTop% solidOnCopy 51236 0x1a85d6a2c87
private theorem solidOn0011_value : changed false true (false,false,true,true)=solidOn0011 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn0011End solidOn0011 19844 1024
private theorem solidOn0011_check :
    bed.Recognized (Ray.walk (changed false true (false,false,true,true)) 19844) 0 9 sleeps := by
  rw [solidOn0011_value,solidOn0011End_certified]
  decide +kernel

theorem solidOn0011_lock : ¬Watched.alarm.eventually (revised n false true (false,false,true,true)) :=
  (altered n false true (false,false,true,true)).reject (by decide) (by decide) solidOn0011_check

private def solidOn0100 : Nat := wireTop% solidOnCopy 51236 0x1a85d6a8487
private theorem solidOn0100_value : changed false true (false,true,false,false)=solidOn0100 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn0100End solidOn0100 19844 1024
private theorem solidOn0100_check :
    bed.Recognized (Ray.walk (changed false true (false,true,false,false)) 19844) 0 9 sleeps := by
  rw [solidOn0100_value,solidOn0100End_certified]
  decide +kernel

theorem solidOn0100_lock : ¬Watched.alarm.eventually (revised n false true (false,true,false,false)) :=
  (altered n false true (false,true,false,false)).reject (by decide) (by decide) solidOn0100_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
