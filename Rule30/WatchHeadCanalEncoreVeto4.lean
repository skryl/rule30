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

private def missOn0000 : Nat := wireTop% missOnCopy 51236 0x1a844c015e2
private theorem missOn0000_value : changed true true (false,false,false,false)=missOn0000 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn0000End missOn0000 19844 1024
private theorem missOn0000_check :
    bed.Recognized (Ray.walk (changed true true (false,false,false,false)) 19844) 1 385 sleeps := by
  rw [missOn0000_value,missOn0000End_certified]
  decide +kernel

theorem missOn0000_lock : ¬Watched.alarm.eventually (revised n true true (false,false,false,false)) :=
  (altered n true true (false,false,false,false)).reject (by decide) (by decide) missOn0000_check

private def missOn0001 : Nat := wireTop% missOnCopy 51236 0x1a844c01de2
private theorem missOn0001_value : changed true true (false,false,false,true)=missOn0001 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn0001End missOn0001 19844 1024
private theorem missOn0001_check :
    bed.Recognized (Ray.walk (changed true true (false,false,false,true)) 19844) 0 9 sleeps := by
  rw [missOn0001_value,missOn0001End_certified]
  decide +kernel

theorem missOn0001_lock : ¬Watched.alarm.eventually (revised n true true (false,false,false,true)) :=
  (altered n true true (false,false,false,true)).reject (by decide) (by decide) missOn0001_check

private def missOn0010 : Nat := wireTop% missOnCopy 51236 0x1a844c035e2
private theorem missOn0010_value : changed true true (false,false,true,false)=missOn0010 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn0010End missOn0010 19844 1024
private theorem missOn0010_check :
    bed.Recognized (Ray.walk (changed true true (false,false,true,false)) 19844) 0 9 sleeps := by
  rw [missOn0010_value,missOn0010End_certified]
  decide +kernel

theorem missOn0010_lock : ¬Watched.alarm.eventually (revised n true true (false,false,true,false)) :=
  (altered n true true (false,false,true,false)).reject (by decide) (by decide) missOn0010_check

private def missOn0011 : Nat := wireTop% missOnCopy 51236 0x1a844c03de2
private theorem missOn0011_value : changed true true (false,false,true,true)=missOn0011 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn0011End missOn0011 19844 1024
private theorem missOn0011_check :
    bed.Recognized (Ray.walk (changed true true (false,false,true,true)) 19844) 0 9 sleeps := by
  rw [missOn0011_value,missOn0011End_certified]
  decide +kernel

theorem missOn0011_lock : ¬Watched.alarm.eventually (revised n true true (false,false,true,true)) :=
  (altered n true true (false,false,true,true)).reject (by decide) (by decide) missOn0011_check

private def missOn0100 : Nat := wireTop% missOnCopy 51236 0x1a844c095e2
private theorem missOn0100_value : changed true true (false,true,false,false)=missOn0100 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn0100End missOn0100 19844 1024
private theorem missOn0100_check :
    bed.Recognized (Ray.walk (changed true true (false,true,false,false)) 19844) 0 9 sleeps := by
  rw [missOn0100_value,missOn0100End_certified]
  decide +kernel

theorem missOn0100_lock : ¬Watched.alarm.eventually (revised n true true (false,true,false,false)) :=
  (altered n true true (false,true,false,false)).reject (by decide) (by decide) missOn0100_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
