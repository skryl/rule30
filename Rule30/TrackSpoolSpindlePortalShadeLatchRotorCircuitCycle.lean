import Rule30.TrackSpoolSpindlePortalShadeLatchRotorCircuitWiring
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedCycle

/-!
A finite patch with the same two exteriors for all lengths and choices
of operands. The second eight-state program converts the computed
score to an autonomous decision controlling every subsequent update.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle.Two.Cycle
open RingScan Carry Shadow.Control Counter Growth
open Grid.Revisit.ClockRail.Machine
open Quartet (Circuit)
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 6300

def terminal (c : Bool) (h : List Control.Act) (f : Query) :=
  bridge c (Feed.Weighted.Cycle.finish h f)
def board (x y z : Bool) (g : List Control.Act) (a : Query) (p : Circuit) (u v : Tape)
    (k : Nat) (c : Bool) (h : List Control.Act) (f : Query) :=
  Two.machine x y z g a p u v k (terminal c h f)
def result (x y z : Bool) (g : List Control.Act) (a : Query) (p : Circuit) (u v : Tape)
    (k : Nat) (c : Bool) (h : List Control.Act) (f : Query) :=
  f (Control.run h (Two.read p u v (decision x y z g a) k c))
def endTime (g : List Control.Act) (p : Circuit) (k : Nat) (h : List Control.Act) :=
  date g p k+2735+Control.ticks (pad h)+116
def endRay (g : List Control.Act) (p : Circuit) (k : Nat) (h : List Control.Act) :=
  site g p k+3690+Control.width (pad h)+187
def wall (g : List Control.Act) (p : Circuit) (k : Nat) (h : List Control.Act) :=
  endRay g p k h+713*((endTime g p k h+119)/120)

variable (x y z : Bool) (g : List Control.Act) (a : Query) (p : Circuit) (u v : Tape)
  (k : Nat) (c : Bool) (h : List Control.Act) (f : Query)

theorem epoch : endTime g p k h%15=7 := by
  have d := phaseAt g p k
  have e := (phase 0 h).1
  rw [show time 0 h=203+Control.ticks (pad h)+116 by rfl] at e
  unfold endTime
  omega

theorem inputs :
    board x y z g a p u v k c h f=stencil x y z g a p u v k (terminal c h f) :=
  projection x y z g a p u v k _

theorem state :
    drop (steps (board x y z g a p u v k c h f) (date g p k+2735+Control.ticks (pad h)))
      (site g p k+3690+Control.width (pad h))=
      join (Control.run h (Two.read p u v (decision x y z g a) k c)) (outlet f Race.tail) := by
  have e := act x y z g a p u v k (outlet f Race.tail) c (pad h)
  simp only [same] at e
  exact e

theorem first :
    Restart.At (steps (board x y z g a p u v k c h f) (endTime g p k h))
      (endRay g p k h) (0,result x y z g a p u v k c h f) Race.tail := by
  rw [endTime,steps_add]
  exact mark (by omega) (state x y z g a p u v k c h f)

theorem exterior :
    drop (board x y z g a p u v k c h f) (wall g p k h)=Race.Lock.phase 7 := by
  have e := Restart.Sync.recover (first x y z g a p u v k c h f).2.2
  rw [Race.Lock.phase,Race.Lock.bits,epoch] at e
  exact e

theorem running (j : Nat) :
    let b := result x y z g a p u v k c h f
    Restart.At (steps (board x y z g a p u v k c h f) (endTime g p k h+495*j))
      (endRay g p k h+713*j) (b.toNat*j,b) Race.tail := by
  have e := endless (first x y z g a p u v k c h f) j
  rw [←steps_add,Nat.zero_add] at e
  exact e

theorem visible (j : Nat) (l : 0<j) :
    let t := endTime g p k h+495*j
    let d := endRay g p k h+713*j-1
    Rule30.run (RingScan.row (board x y z g a p u v k c h f)) t (↑t-↑d)=
      result x y z g a p u v k c h f := by
  have e := AndWave.exactFront (running x y z g a p u v k c h f j).2.1
  rw [show endRay g p k h+713*j=endRay g p k h+713*j-1+1 by unfold endRay;omega] at e
  have r := forward_sample e (Nat.zero_le _)
  rw [run_eq,←steps_add,Nat.mul_zero,Nat.add_zero,←run_eq,atTime,Cascade.frame,Int.zero_add] at r
  have w (b : Bool) : (0 != b.toNat*j)=b := by
    cases b
    · simp
    simp [show 0≠j by omega]
  simpa only [w] using r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle.Two.Cycle
