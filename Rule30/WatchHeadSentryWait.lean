import Rule30.WatchHeadSentryReadback

/-! Two ordinary runs and two diagnostic pin changes. There is no stopping time in the initial patch. The witness counts occur only in the proof. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

def rounds (b : Bool) : Nat := if b then 807 else 539
def tests (b : Bool) : Nat := if b then 258 else 245

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

private theorem one : inspect 861 (checkOutput true 807 258) (fuel true)=true := by
  decide +kernel

private theorem zero : inspect 861 (checkOutput false 539 245) (fuel false)=true := by
  decide +kernel

theorem verified (v : Bool) :
    signalAt (board v).x 861 v ∧
    outcome (board v).x v (17240+10*rounds v) ∧
    outcome (flip (run (board v).x 17233) 29) (!v) (7+10*tests v) := by
  have h : accept 861 (checkOutput v (rounds v) (tests v)) (fuel v)=true := by
    rw [←inspect_eq];cases v
    · exact zero
    exact one
  rw [placed]
  have g := control (lawful v) h
  rw [←Nat.add_assoc (20*861+13)] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
