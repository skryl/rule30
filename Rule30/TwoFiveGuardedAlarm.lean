import Rule30.TwoFiveGuarded
import Rule30.TwoFiveReceiver

/-!
Stationary termination of any finite sequence of guarded operations.
Only the raw output bit is handed to the terminal device. Earlier
outputs, durations, and displacements need no common phase.
-/
namespace Rule30.Two.Feedback.Five.Guarded.Alarm
open Rotor.Front (shift)
open Recurrent Routing.Op

def offset (ds : List Tile) : Int := Receiver.site (ticks ds)-ticks ds+cells ds
def focus (ds : List Tile) (x : Row) : Row := fun i => x (i-offset ds)

def core (ds : List Tile) (d : Device) (q : Bool) : Row := fun i =>
  if i<0 then compile ds (Receiver.arm (ticks ds) d) i else if i=0 then q else decide (i=1)

def seed (ds : List Tile) (d : Device) (q : Bool) := focus ds (core ds d q)
def board (ds : List Tile) (d : Device) (q : Bool) :=
  Receiver.board (ticks ds) d (seed ds d q)
def size (ds : List Tile) (d : Device) :=
  Handoff.span (Receiver.rounds (ticks ds)) d+Handoff.delay (Receiver.rounds (ticks ds)) d

variable {ds : List Tile} {x : Row} {q : Bool} {d : Device}

theorem routed (a : LeftEq x (compile ds (Receiver.arm (ticks ds) d))) (g : x 1=true) :
    let z := run (focus ds x) (ticks ds)
    Valid x ds ∧ Receiver.Ready z (ticks ds) d ∧
    z (Receiver.site (ticks ds))=compute ds (x 0) := by
  obtain ⟨r,h,b,_⟩ := go ds a g
  have e : Receiver.focus (ticks ds) (run (focus ds x) (ticks ds))=
      after x (ticks ds) (cells ds) := by
    funext i
    unfold Receiver.focus focus after shift Ruler.frame
    rw [translate]
    congr 1;unfold offset;omega
  refine ⟨r,show LeftEq _ _ by rw [e];exact h,?_⟩
  have u := (congrFun e 0).trans b
  rwa [Receiver.focus,Int.zero_add] at u

theorem contact (ds : List Tile) (d : Device) (q : Bool) :
    let z := run (seed ds d q) (ticks ds)
    Valid (core ds d q) ds ∧ Receiver.Ready z (ticks ds) d ∧
    z (Receiver.site (ticks ds))=compute ds q :=
  routed (x:=core ds d q) (fun i hi => if_pos hi) (by simp [core])

theorem pulse (ds : List Tile) (d : Device) (q : Bool) (t : Nat) :
    detector.fires (run (board ds d q) t) ↔
    t=Receiver.date (ticks ds) d ∧ d.action (Receiver.result (compute ds q))=0 := by
  rw [board,Receiver.pulse (contact ds d q).2.1,(contact ds d q).2.2]

theorem edited (ds : List Tile) (d : Device) (q : Bool) (t : Nat) :
    let v := toggle (run (seed ds d q) (ticks ds)) (Receiver.site (ticks ds))
    detector.fires (run (Receiver.board (ticks ds) d v) t) ↔
      ticks ds+t=Receiver.date (ticks ds) d ∧ d.action (Receiver.result (!(compute ds q)))=0 := by
  dsimp only
  rw [Receiver.edited (contact ds d q).2.1,(contact ds d q).2.2]

theorem exterior (ds : List Tile) (d : Device) (q : Bool) :
    Pad.Fixed (seed ds d q) (size ds d) ∧
    ∀ i : Int, offset ds+1<i → seed ds d q i=false := by
  refine ⟨Handoff.exterior (Receiver.live (contact ds d q).2.1),?_⟩
  intro i hi
  rw [seed,focus,core,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem oneSite (ds : List Tile) (d : Device) (i : Int) :
    board ds d true i≠board ds d false i ↔ i=6*↑(size ds d)+offset ds := by
  unfold board Receiver.board Handoff.board Wall.place seed focus core size
  split
  · simp;omega
  split
  · simp;omega
  simp;omega

end Rule30.Two.Feedback.Five.Guarded.Alarm
