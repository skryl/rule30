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

private def solidOn0101 : Nat := wireTop% solidOnCopy 51236 0x1a85d6a8c87
private theorem solidOn0101_value : changed false true (false,true,false,true)=solidOn0101 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn0101End solidOn0101 19844 1024
private theorem solidOn0101_check :
    bed.Recognized (Ray.walk (changed false true (false,true,false,true)) 19844) 0 9 sleeps := by
  rw [solidOn0101_value,solidOn0101End_certified]
  decide +kernel

theorem solidOn0101_lock : ¬Watched.alarm.eventually (revised n false true (false,true,false,true)) :=
  (altered n false true (false,true,false,true)).reject (by decide) (by decide) solidOn0101_check

private def solidOn0111 : Nat := wireTop% solidOnCopy 51236 0x1a85d6aac87
private theorem solidOn0111_value : changed false true (false,true,true,true)=solidOn0111 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn0111End solidOn0111 19844 1024
private theorem solidOn0111_check :
    bed.Recognized (Ray.walk (changed false true (false,true,true,true)) 19844) 0 9 sleeps := by
  rw [solidOn0111_value,solidOn0111End_certified]
  decide +kernel

theorem solidOn0111_lock : ¬Watched.alarm.eventually (revised n false true (false,true,true,true)) :=
  (altered n false true (false,true,true,true)).reject (by decide) (by decide) solidOn0111_check

private def solidOn1000 : Nat := wireTop% solidOnCopy 51236 0x1a85d6b0487
private theorem solidOn1000_value : changed false true (true,false,false,false)=solidOn1000 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn1000End solidOn1000 19844 1024
private theorem solidOn1000_check :
    bed.Recognized (Ray.walk (changed false true (true,false,false,false)) 19844) 0 9 sleeps := by
  rw [solidOn1000_value,solidOn1000End_certified]
  decide +kernel

theorem solidOn1000_lock : ¬Watched.alarm.eventually (revised n false true (true,false,false,false)) :=
  (altered n false true (true,false,false,false)).reject (by decide) (by decide) solidOn1000_check

private def solidOn1001 : Nat := wireTop% solidOnCopy 51236 0x1a85d6b0c87
private theorem solidOn1001_value : changed false true (true,false,false,true)=solidOn1001 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn1001End solidOn1001 19844 1024
private theorem solidOn1001_check :
    bed.Recognized (Ray.walk (changed false true (true,false,false,true)) 19844) 0 9 sleeps := by
  rw [solidOn1001_value,solidOn1001End_certified]
  decide +kernel

theorem solidOn1001_lock : ¬Watched.alarm.eventually (revised n false true (true,false,false,true)) :=
  (altered n false true (true,false,false,true)).reject (by decide) (by decide) solidOn1001_check

private def solidOn1010 : Nat := wireTop% solidOnCopy 51236 0x1a85d6b2487
private theorem solidOn1010_value : changed false true (true,false,true,false)=solidOn1010 := by
  rw [changed,solidOnCopy_eq]
  decide +kernel

canalWalk solidOn1010End solidOn1010 19844 1024
private theorem solidOn1010_check :
    bed.Recognized (Ray.walk (changed false true (true,false,true,false)) 19844) 0 9 sleeps := by
  rw [solidOn1010_value,solidOn1010End_certified]
  decide +kernel

theorem solidOn1010_lock : ¬Watched.alarm.eventually (revised n false true (true,false,true,false)) :=
  (altered n false true (true,false,true,false)).reject (by decide) (by decide) solidOn1010_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
