import Rule30.WatchHeadCanalForkLatch

/-! Kernel calculations for the edits trajectories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 40000
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option Elab.async false

variable (n : Nat)

private theorem blockedCheck :
    Recognized (Ray.walk (updated false true 6 17) 7084) 207 1 sleeps := by decide +kernel

theorem blocked : ¬Watched.alarm.eventually (edit n false true 6 17) :=
  (changed n false true (t:=6) (u:=7084) 17 (by decide)).reject (by decide) (by decide) blockedCheck

private theorem bypassCheck :
    Recognized (Ray.walk (updated true true 770 17) 6320) 215 69 sends := by decide +kernel

theorem bypass : Watched.Control.First (edit n true true 770 17) (1035422+129*n) := by
  rw [show 1035422+129*n=6320+(69+129*(8192+n-215)) by omega]
  exact (changed n true true (t:=770) (u:=6320) 17 (by decide)).report (by decide) (by decide) bypassCheck

private theorem parentCheck :
    Recognized (Ray.walk (updated true false 818 7) 6272) 181 1 sleeps := by decide +kernel

theorem parent : ¬Watched.alarm.eventually (edit n true false 818 7) :=
  (changed n true false (t:=818) (u:=6272) 7 (by decide)).reject (by decide) (by decide) parentCheck

private theorem missCheck :
    Recognized (Ray.walk (updated true false 770 17) 6320) 187 8 sleeps := by decide +kernel

theorem miss : ¬Watched.alarm.eventually (edit n true false 770 17) :=
  (changed n true false (t:=770) (u:=6320) 17 (by decide)).reject (by decide) (by decide) missCheck

private theorem birthCheck :
    Recognized (Ray.walk (updated true false 770 7) 6320) 187 8 sleeps := by decide +kernel

theorem birth : ¬Watched.alarm.eventually (edit n true false 770 7) :=
  (changed n true false (t:=770) (u:=6320) 7 (by decide)).reject (by decide) (by decide) birthCheck

private theorem childCheck :
    Recognized (Ray.walk (updated true false 7090 0) 0) 1 194 sleeps := by decide +kernel

theorem child : ¬Watched.alarm.eventually (edit n true false 7090 0) :=
  (changed n true false (t:=7090) (u:=0) 0 (by decide)).reject (by decide) (by decide) childCheck

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
