import Rule30.WatchHeadCanalRefrainEdit

/-! Full eastern ray, with a certified station pulse or a forward
invariant locking the gate for every possible later eastern input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
open Chime (Input key)
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

canalWalk releaseRow origin 12076 1024
private theorem hit :
    bed.Recognized (Ray.walk (whole true) 12076) 1 139 sends := by
  rw [←origin_eq,releaseRow_certified]
  decide +kernel

theorem first : Watched.Control.First (place n true) (stamp n) := by
  rw [show stamp n=12076+(139+129*(12101+n-1)) by unfold stamp;omega]
  exact (output n true).report (by decide) (by decide) hit

def control : Nat := wireTop% initial 24152 0x1ae871ea6a1
canalWalk controlRow control 12076 1024
private theorem lock :
    bed.Recognized (Ray.walk (whole false) 12076) 0 12 sleeps := by
  rw [show whole false=control by decide +kernel,controlRow_certified]
  decide +kernel

theorem silent : ¬Watched.alarm.eventually (place n false) :=
  (output n false).reject (by decide) (by decide) lock

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
