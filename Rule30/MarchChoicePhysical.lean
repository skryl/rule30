import Rule30.MarchChoiceClock

namespace Rule30.MovingReel.March.Choice
open Mask (Gates plan)
open Log (Tape)
open Tap (ask drive)
open Toggle (frame boot)
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {n k j : Nat} {a b q : Bool}

/-!
The installed version uses no interventions. The contact version
assigns one input cell per round, after observing its value. -/
def board (s : Script) (q : Bool) (n : Nat) :=
  Mask.seed (program true) (line s) (4*n) false q
def terminal (q : Bool) := boot (plan (program false)) false q

def contact (s : Script) (q : Bool) (i : Nat) :=
  ask (drive (terminal q) (plan (program false)) (line s) i) (plan (program false) i) (-1)

def receive (s : Script) (q : Bool) (k : Nat) := contact s q (4*k+3)

variable (s : Script) (q : Bool)

theorem installed (i : Nat) :
    Mask.value (program true) (line s) false q i=state true s q i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Mask.value,state,ih];rfl

theorem written (i : Nat) :
    Tap.states false q (plan (program false)) (line s) i=state false s q i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Tap.states,state,ih];rfl

theorem live (l : k<n) :
    run (board s q n) (2166+2992*k) (-991-1372*↑k)=(s k).out (carry s q k) := by
  have e := Mask.command (program true) (line s) (4*n) false q
    (show 4*k+2<4*n by omega)
  have loc := Tap.mark (board s q n) (plan (program true)) (4*k+2)
  have c := Mask.clock (program true) (4*k+2)
  rw [c.1,c.2,show (plan (program true) (4*k+2)).delay=0 from rfl] at loc
  rw [show 52+748*(4*k+2)+618+52*0=2166+2992*k by omega,
    show -(↑(26+343*(4*k+2):Nat):Int)-279-26*↑(0:Nat)= -991-1372*↑k by omega] at loc
  rw [←loc,←answer true]
  rw [installed,(inputs s k).2.2.1] at e
  exact e

theorem pin (i : Nat) :
    contact s q i=gate false i (state false s q i) := by
  have r := Tap.ready (plan (program false)) false q (line s) i
  have e := (Tap.active (plan (program false)) false q (line s) i).1
  rw [r.read.1,r.read.2,written] at e
  unfold contact terminal
  exact e

theorem wire (k : Nat) :
    receive s q k=(s k).out (carry s q k) := by
  rw [receive,pin,←answer false]
  rfl

end Rule30.MovingReel.March.Choice
