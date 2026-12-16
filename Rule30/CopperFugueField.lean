import Rule30.CopperFugueTile

/-! Two independently generated address masks are staged from one finite patch. At the stage both masks are literal. The support bound uses their maximum only to place the genuine queue beyond both. -/
namespace Rule30.Copper.Fugue
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding clock base
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Dial
open Queue.Flare
open Mill (base trace double)
open Mill.Socket (Hit Quiet deadline)
open Queue.Flare.Drift.Meet (station)
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Loom (address fires)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

variable (P u : Word) (x : Ticket)

def rank := 8*x.length
def unit := Seal.period (table P) u*2^rank x
def A := Queue.Flare.Drift.Meet.station (17*unit P u x+address (left x))
def B := Queue.Flare.Drift.Meet.station (17*unit P u x+address (right P u x))
def edge := base (max (A P u x) (B P u x))+43

theorem separated : 0<A P u x ∧ 0<B P u x := by unfold A B Queue.Flare.Drift.Meet.station;omega

theorem equality : A P u x=B P u x ↔ accepted P u x := by
  rw [accepted,←Loom.distinguish]
  unfold A B Queue.Flare.Drift.Meet.station
  omega

theorem span : (9:Int)+34*↑(143*(3*unit P u x):Nat)≤edge P u x := by
  unfold edge A B Queue.Flare.Drift.Meet.station base
  omega

theorem low (z : Int) (l : z<(9:Int)+34*↑(143*(3*unit P u x):Nat)) :
    Loom.line (A P u x) (B P u x) z=Queue.Flare.bit (38+z) := by
  rw [Loom.line,Loom.left,Loom.right,decide_eq_false (by unfold A Queue.Flare.Drift.Meet.station base;omega),
    decide_eq_false (by unfold B Queue.Flare.Drift.Meet.station base;omega),Bool.xor_false,Bool.xor_false]
  rfl

def install : Seal.Layout where
  p := table P
  w := u
  d := edge P u x
  n := 3*unit P u x
  mask := Loom.line (A P u x) (B P u x)
  room := span P u x
  low := low P u x

def board := (install P u x).board
def moment := 429*unit P u x
def deadlineAt := moment P u x+deadline (A P u x)
def pin := Loom.contact (min (A P u x) (B P u x))
def code (P : Word) (x : Ticket) := Seal.encode (fun v => install P v x)

theorem output : (code P x).row u=board P u x := Seal.encoded _ _

theorem delay : (install P u x).delay=moment P u x := by
  change 143*(3*unit P u x)=429*unit P u x
  omega

theorem backward : (install P u x).rewind=board P u x := by
  apply Seal.Layout.inverse
  rw [delay,moment,unit,Nat.mul_left_comm]
  exact ⟨_,rfl⟩

theorem overlap : Loom.inputs (install P u x).stage (A P u x) (B P u x) := by
  intro z l
  exact (install P u x).stageEq z (show z<edge P u x by unfold edge base at *;omega)

theorem joined :
    run (board P u x) (moment P u x+10) (pin P u x)=decide (A P u x=B P u x) := by
  rw [board,←delay,run_add]
  exact (Loom.decision (overlap P u x) (separated P u x).1 (separated P u x).2).1

end Rule30.Copper.Fugue
