import Rule30.WatchHeadCanalForkLatch

/-! Kernel calculations for the normal trajectories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 40000
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option Elab.async false

variable (n : Nat)

private theorem emptyCheck :
    Recognized (Ray.walk (whole false false) 7090) 209 12 sleeps := by decide +kernel

theorem empty : ¬Watched.alarm.eventually (board n false false) :=
  (output n false false).reject (by decide) (by decide) emptyCheck

private theorem earlyCheck :
    Recognized (Ray.walk (whole false true) 7090) 216 55 sends := by decide +kernel

theorem early : Watched.Control.First (board n false true) (1036049+129*n) := by
  rw [show 1036049+129*n=7090+(55+129*(8192+n-216)) by omega]
  exact (output n false true).report (by decide) (by decide) earlyCheck

private theorem bothCheck :
    Recognized (Ray.walk (whole true true) 7090) 215 69 sends := by decide +kernel

theorem both : Watched.Control.First (board n true true) (1036192+129*n) := by
  rw [show 1036192+129*n=7090+(69+129*(8192+n-215)) by omega]
  exact (output n true true).report (by decide) (by decide) bothCheck

private theorem lateCheck :
    Recognized (Ray.walk (whole true false) 7090) 1 140 sends := by decide +kernel

theorem late : Watched.Control.First (board n true false) (1063869+129*n) := by
  rw [show 1063869+129*n=7090+(140+129*(8192+n-1)) by omega]
  exact (output n true false).report (by decide) (by decide) lateCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
