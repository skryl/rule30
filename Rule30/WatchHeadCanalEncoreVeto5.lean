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

private def missOn0101 : Nat := wireTop% missOnCopy 51236 0x1a844c09de2
private theorem missOn0101_value : changed true true (false,true,false,true)=missOn0101 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn0101End missOn0101 19844 1024
private theorem missOn0101_check :
    bed.Recognized (Ray.walk (changed true true (false,true,false,true)) 19844) 0 9 sleeps := by
  rw [missOn0101_value,missOn0101End_certified]
  decide +kernel

theorem missOn0101_lock : ¬Watched.alarm.eventually (revised n true true (false,true,false,true)) :=
  (altered n true true (false,true,false,true)).reject (by decide) (by decide) missOn0101_check

private def missOn0111 : Nat := wireTop% missOnCopy 51236 0x1a844c0bde2
private theorem missOn0111_value : changed true true (false,true,true,true)=missOn0111 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn0111End missOn0111 19844 1024
private theorem missOn0111_check :
    bed.Recognized (Ray.walk (changed true true (false,true,true,true)) 19844) 0 9 sleeps := by
  rw [missOn0111_value,missOn0111End_certified]
  decide +kernel

theorem missOn0111_lock : ¬Watched.alarm.eventually (revised n true true (false,true,true,true)) :=
  (altered n true true (false,true,true,true)).reject (by decide) (by decide) missOn0111_check

private def missOn1000 : Nat := wireTop% missOnCopy 51236 0x1a844c115e2
private theorem missOn1000_value : changed true true (true,false,false,false)=missOn1000 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn1000End missOn1000 19844 1024
private theorem missOn1000_check :
    bed.Recognized (Ray.walk (changed true true (true,false,false,false)) 19844) 0 9 sleeps := by
  rw [missOn1000_value,missOn1000End_certified]
  decide +kernel

theorem missOn1000_lock : ¬Watched.alarm.eventually (revised n true true (true,false,false,false)) :=
  (altered n true true (true,false,false,false)).reject (by decide) (by decide) missOn1000_check

private def missOn1001 : Nat := wireTop% missOnCopy 51236 0x1a844c11de2
private theorem missOn1001_value : changed true true (true,false,false,true)=missOn1001 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn1001End missOn1001 19844 1024
private theorem missOn1001_check :
    bed.Recognized (Ray.walk (changed true true (true,false,false,true)) 19844) 0 9 sleeps := by
  rw [missOn1001_value,missOn1001End_certified]
  decide +kernel

theorem missOn1001_lock : ¬Watched.alarm.eventually (revised n true true (true,false,false,true)) :=
  (altered n true true (true,false,false,true)).reject (by decide) (by decide) missOn1001_check

private def missOn1010 : Nat := wireTop% missOnCopy 51236 0x1a844c135e2
private theorem missOn1010_value : changed true true (true,false,true,false)=missOn1010 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn1010End missOn1010 19844 1024
private theorem missOn1010_check :
    bed.Recognized (Ray.walk (changed true true (true,false,true,false)) 19844) 0 9 sleeps := by
  rw [missOn1010_value,missOn1010End_certified]
  decide +kernel

theorem missOn1010_lock : ¬Watched.alarm.eventually (revised n true true (true,false,true,false)) :=
  (altered n true true (true,false,true,false)).reject (by decide) (by decide) missOn1010_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
