import Rule30.TrackSpoolSpindlePortalShadeLatchRotorBitsWiring
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedCycle

/-!
An end-to-end positive input construction between fixed exteriors.
The first register reads three independent pins. Its predicate
initializes the running parity on count zero. The second register
reads the resulting count and parity, then feeds another predicate
to an unbounded sequence of ordinary increments.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle.Cycle
open RingScan Carry Shadow.Control Counter Growth
open Grid.Revisit.ClockRail.Machine
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 7300

def terminal (c : Bool) (h : List Control.Act) (f : Query) :=
  Feed.Weighted.redirect c (Feed.Weighted.Cycle.finish h f)
def board (x y z : Bool) (g : List Control.Act) (a : Query) (u : Quartet.Positive.Bits)
    (k : Nat) (c : Bool) (h : List Control.Act) (f : Query) :=
  Idle.machine x y z g a u k (terminal c h f)
def result (x y z : Bool) (g : List Control.Act) (a : Query) (u : Quartet.Positive.Bits)
    (k : Nat) (c : Bool) (h : List Control.Act) (f : Query) :=
  f (Control.run h (Idle.read u (decision x y z g a) k c))
def endTime (g : List Control.Act) (k : Nat) (h : List Control.Act) :=
  date g k+770+Control.ticks (pad h)+116
def endRay (g : List Control.Act) (k : Nat) (h : List Control.Act) :=
  site g k+1064+Control.width (pad h)+187
def wall (g : List Control.Act) (k : Nat) (h : List Control.Act) :=
  endRay g k h+713*((endTime g k h+119)/120)

variable (x y z : Bool) (g : List Control.Act) (a : Query) (u : Quartet.Positive.Bits)
  (k : Nat) (c : Bool) (h : List Control.Act) (f : Query)

theorem epoch : endTime g k h%15=7 := by
  have p := phaseAt g k
  have q := (phase 0 h).1
  rw [show time 0 h=203+Control.ticks (pad h)+116 by rfl] at q
  unfold endTime
  omega

theorem inputs (j : Nat) :
    board x y z g a u k c h f j=stencil x y z g a u k (terminal c h f) j :=
  projection x y z g a u k _ _

theorem state :
    drop (steps (board x y z g a u k c h f) (date g k+770+Control.ticks (pad h)))
      (site g k+1064+Control.width (pad h))=
      join (Control.run h (Idle.read u (decision x y z g a) k c)) (outlet f Race.tail) := by
  have e := act x y z g a u k (outlet f Race.tail) c (pad h)
  simp only [same] at e
  exact e

theorem first :
    Restart.At (steps (board x y z g a u k c h f) (endTime g k h))
      (endRay g k h) (0,result x y z g a u k c h f) Race.tail := by
  rw [endTime,steps_add]
  exact mark (by omega) (state x y z g a u k c h f)

theorem exterior :
    drop (board x y z g a u k c h f) (wall g k h)=Race.Lock.phase 7 := by
  have e := Restart.Sync.recover (first x y z g a u k c h f).2.2
  rw [Race.Lock.phase,Race.Lock.bits,epoch] at e
  exact e

theorem running (j : Nat) :
    let v := result x y z g a u k c h f
    Restart.At (steps (board x y z g a u k c h f) (endTime g k h+495*j))
      (endRay g k h+713*j) (v.toNat*j,v) Race.tail := by
  have e := endless (first x y z g a u k c h f) j
  rw [←steps_add,Nat.zero_add] at e
  exact e

theorem visible (j : Nat) (p : 0<j) :
    let t := endTime g k h+495*j
    let d := endRay g k h+713*j-1
    Rule30.run (RingScan.row (board x y z g a u k c h f)) t (↑t-↑d)=result x y z g a u k c h f := by
  have e := AndWave.exactFront (running x y z g a u k c h f j).2.1
  rw [show endRay g k h+713*j=endRay g k h+713*j-1+1 by unfold endRay;omega] at e
  have r := forward_sample e (Nat.zero_le _)
  rw [run_eq,←steps_add,Nat.mul_zero,Nat.add_zero,←run_eq,atTime,Cascade.frame,Int.zero_add] at r
  have v (b : Bool) : (0 != b.toNat*j)=b := by
    cases b
    · simp
    simp [show 0≠j by omega]
  simpa only [v] using r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle.Cycle
