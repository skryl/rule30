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

private def missOn1011 : Nat := wireTop% missOnCopy 51236 0x1a844c13de2
private theorem missOn1011_value : changed true true (true,false,true,true)=missOn1011 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn1011End missOn1011 19844 1024
private theorem missOn1011_check :
    bed.Recognized (Ray.walk (changed true true (true,false,true,true)) 19844) 0 35 sleeps := by
  rw [missOn1011_value,missOn1011End_certified]
  decide +kernel

theorem missOn1011_lock : ¬Watched.alarm.eventually (revised n true true (true,false,true,true)) :=
  (altered n true true (true,false,true,true)).reject (by decide) (by decide) missOn1011_check

private def missOn1100 : Nat := wireTop% missOnCopy 51236 0x1a844c195e2
private theorem missOn1100_value : changed true true (true,true,false,false)=missOn1100 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn1100End missOn1100 19844 1024
private theorem missOn1100_check :
    bed.Recognized (Ray.walk (changed true true (true,true,false,false)) 19844) 0 9 sleeps := by
  rw [missOn1100_value,missOn1100End_certified]
  decide +kernel

theorem missOn1100_lock : ¬Watched.alarm.eventually (revised n true true (true,true,false,false)) :=
  (altered n true true (true,true,false,false)).reject (by decide) (by decide) missOn1100_check

private def missOn1101 : Nat := wireTop% missOnCopy 51236 0x1a844c19de2
private theorem missOn1101_value : changed true true (true,true,false,true)=missOn1101 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn1101End missOn1101 19844 1024
private theorem missOn1101_check :
    bed.Recognized (Ray.walk (changed true true (true,true,false,true)) 19844) 0 9 sleeps := by
  rw [missOn1101_value,missOn1101End_certified]
  decide +kernel

theorem missOn1101_lock : ¬Watched.alarm.eventually (revised n true true (true,true,false,true)) :=
  (altered n true true (true,true,false,true)).reject (by decide) (by decide) missOn1101_check

private def missOn1110 : Nat := wireTop% missOnCopy 51236 0x1a844c1b5e2
private theorem missOn1110_value : changed true true (true,true,true,false)=missOn1110 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn1110End missOn1110 19844 1024
private theorem missOn1110_check :
    bed.Recognized (Ray.walk (changed true true (true,true,true,false)) 19844) 0 9 sleeps := by
  rw [missOn1110_value,missOn1110End_certified]
  decide +kernel

theorem missOn1110_lock : ¬Watched.alarm.eventually (revised n true true (true,true,true,false)) :=
  (altered n true true (true,true,true,false)).reject (by decide) (by decide) missOn1110_check

private def missOn1111 : Nat := wireTop% missOnCopy 51236 0x1a844c1bde2
private theorem missOn1111_value : changed true true (true,true,true,true)=missOn1111 := by
  rw [changed,missOnCopy_eq]
  decide +kernel

canalWalk missOn1111End missOn1111 19844 1024
private theorem missOn1111_check :
    bed.Recognized (Ray.walk (changed true true (true,true,true,true)) 19844) 0 9 sleeps := by
  rw [missOn1111_value,missOn1111End_certified]
  decide +kernel

theorem missOn1111_lock : ¬Watched.alarm.eventually (revised n true true (true,true,true,true)) :=
  (altered n true true (true,true,true,true)).reject (by decide) (by decide) missOn1111_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
