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

canalWalk solidOnEnd solidOnCopy 19844 1024
private theorem solidOn_check :
    bed.Recognized (Ray.walk (whole false true) 25618) 1 175 sends := by
  rw [show 25618=5774+19844 by decide,←Dock.Seed.add,solidOnCopy_eq,solidOnEnd_certified]
  decide +kernel

canalWalk missOnEnd missOnCopy 19844 1024
private theorem missOn_check :
    bed.Recognized (Ray.walk (whole true true) 25618) 1 175 sends := by
  rw [show 25618=5774+19844 by decide,←Dock.Seed.add,missOnCopy_eq,missOnEnd_certified]
  decide +kernel

canalWalk solidOffEnd solidOffCopy 19844 1024
private theorem solidOff_check :
    bed.Recognized (Ray.walk (whole false false) 25618) 0 9 sleeps := by
  rw [show 25618=5774+19844 by decide,←Dock.Seed.add,solidOffCopy_eq,solidOffEnd_certified]
  decide +kernel

canalWalk missOffEnd missOffCopy 19844 1024
private theorem missOff_check :
    bed.Recognized (Ray.walk (whole true false) 25618) 0 9 sleeps := by
  rw [show 25618=5774+19844 by decide,←Dock.Seed.add,missOffCopy_eq,missOffEnd_certified]
  decide +kernel

theorem first (m : Bool) : Watched.Control.First (place n m true) (stamp n) := by
  rw [show stamp n=25618+(175+129*(25640+n-1)) by unfold stamp;omega]
  cases m
  · exact (output n false true).report (by decide) (by decide) solidOn_check
  exact (output n true true).report (by decide) (by decide) missOn_check

theorem silent (m : Bool) : ¬Watched.alarm.eventually (place n m false) := by
  cases m
  · exact (output n false false).reject (by decide) (by decide) solidOff_check
  exact (output n true false).reject (by decide) (by decide) missOff_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
