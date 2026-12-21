import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedReturn

/-!
An arbitrary first eight-state computation, a positive parity and
tally field, then another arbitrary eight-state computation. The last
predicate gates every later increment from a fixed periodic supply.
All three computations use one initial row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed.Weighted.Cycle
open RingScan Carry Shadow.Control Counter Growth
open Grid.Revisit.ClockRail.Machine
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 7200

def finish (h : List Control.Act) (f : Query) := Control.load (pad h) (outlet f Race.tail)
def board (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query)
    (u : Quartet.Positive.Bits) (k : Nat) (c : Bool) (h : List Control.Act) (f : Query) :=
  reload z b g a u k c (finish h f)
def result (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query)
    (u : Quartet.Positive.Bits) (k : Nat) (c : Bool) (h : List Control.Act) (f : Query) :=
  f (Control.run h (second z b g a u k c))
def endTime (m : Nat) (g : List Control.Act) (k : Nat) (h : List Control.Act) :=
  date m g k+770+Control.ticks (pad h)+116
def endRay (m : Nat) (g : List Control.Act) (k : Nat) (h : List Control.Act) :=
  site m g k+1064+Control.width (pad h)+187
def border (m : Nat) (g : List Control.Act) (k : Nat) (h : List Control.Act) :=
  endRay m g k h+713*((endTime m g k h+119)/120)

variable (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query)
  (u : Quartet.Positive.Bits) (k : Nat) (c : Bool) (h : List Control.Act) (f : Query)

theorem epoch (m : Nat) : endTime m g k h%15=7 := by
  have p := (phase m g).1
  have q := (phase 0 h).1
  rw [show time 0 h=203+Control.ticks (pad h)+116 by rfl] at q
  unfold endTime date Quartet.Positive.Weight.tickAt tick
  omega

theorem start :
    Restart.At (steps (board z b g a u k c h f) (endTime z.length g k h))
      (endRay z.length g k h) (0,result z b g a u k c h f) Race.tail := by
  have q := operate z b g a u k c (outlet f Race.tail) (pad h)
  rw [same] at q
  rw [endTime,steps_add]
  exact mark (by omega) q

theorem signal :
    let t := endTime z.length g k h-4
    let n := endRay z.length g k h-20
    Rule30.run (RingScan.row (board z b g a u k c h f)) t (↑t-↑n)=result z b g a u k c h f := by
  have q := operate z b g a u k c (outlet f Race.tail) (pad h)
  rw [same] at q
  have p := (readout f (by omega) q).1
  rw [←steps_add,←run_eq,atTime,Cascade.frame,Int.zero_add] at p
  dsimp only
  rw [endTime,endRay,show ∀n:Nat,n+116-4=n+112 by intro n;omega,
    show ∀n:Nat,n+187-20=n+167 by intro n;omega]
  exact p

theorem exterior :
    drop (board z b g a u k c h f) (border z.length g k h)=Race.Lock.phase 7 := by
  have e := Restart.Sync.recover (start z b g a u k c h f).2.2
  rw [Race.Lock.phase,Race.Lock.bits,epoch] at e
  exact e

theorem running (j : Nat) :
    let v := result z b g a u k c h f
    Restart.At (steps (board z b g a u k c h f) (endTime z.length g k h+495*j))
      (endRay z.length g k h+713*j) (v.toNat*j,v) Race.tail := by
  have r := endless (start z b g a u k c h f) j
  rw [←steps_add,Nat.zero_add] at r
  exact r

theorem count (j r : Nat) (l : r≤(result z b g a u k c h f).toNat*j) :
    let t := endTime z.length g k h+495*j+15*r
    let d := endRay z.length g k h+713*j-1
    Rule30.run (RingScan.row (board z b g a u k c h f)) t (↑t-↑d)=
      (r != (result z b g a u k c h f).toNat*j) := by
  have p := AndWave.exactFront (running z b g a u k c h f j).2.1
  rw [show endRay z.length g k h+713*j=endRay z.length g k h+713*j-1+1 by
    unfold endRay;omega] at p
  have v := forward_sample p l
  rw [run_eq,←steps_add,←run_eq,atTime,Cascade.frame,Int.zero_add] at v
  exact v

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed.Weighted.Cycle
