import Rule30.PentaSpliceSignalLogic
import Rule30.TwoFiveDevice

/-! A fixed-time test and update. The five-state circuit only
uses this step's truth table, its mode and the next operand
for choosing the empty representation. -/
namespace Rule30.Penta.Splice.Signal
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet Device)
open Chime (Source)
set_option Elab.async false
variable {x y : Row} {u : Source} {i : Nat} {b c d : Bool} {s : Option Bool}

def read (a : Five.State) : Option Bool :=
  if (packet a).testBit 7 then none else some ((packet a).testBit 5)

def action (u : Source) (i : Nat) (a : Five.State) :=
  before (bit u (i+1)) (update u i (read a))

def report (a : Five.State) := state ((packet a).testBit 3)
def loadMap (f : Five.State → Five.State) (y : Row) := Dense.load (Device.map f).tape y

theorem mapRun {a : Five.State} {f : Five.State → Five.State}
    (h : Held x (loadMap f y) a) :
    Held (Recurrent.frame x 10) y (f a) := by
  have q := (Device.map f).run h
  rw [Device.apply_map,show (Device.map f).tape.length=10 from Device.cost_map f] at q
  exact q

theorem apply (h : Held x (loadMap (action u i) y) (after s)) :
    Held (Recurrent.frame x 10) y (before (bit u (i+1)) (update u i s)) := by
  have q := mapRun h
  rw [action,show read (after s)=s by rcases s with _|(_|_) <;> rfl] at q
  exact q

theorem release (h : Held x (loadMap report y) (before b s)) :
    Held (Recurrent.frame x 10) y (state s.isNone) := by
  have q := mapRun h
  rw [report,show (packet (before b s)).testBit 3=s.isNone by
    rcases s with _|(_|_) <;> cases b <;> rfl] at q
  exact q

def block (u : Source) (i : Nat) (y : Row) :=
  deck (bit u i) (loadMap (action u i) y)

theorem transfer (h : Held x (block u i y) (before (bit u i) s)) :
    Held (Recurrent.frame (turn x) 10) y (before (bit u (i+1)) (advance u i s)) :=
  apply (delivered h)

theorem override (h : Held x (block u i y) (before (bit u i) (some d))) (c : Bool) :
    Held (Recurrent.frame (Recurrent.frame (set x c) 4) 10) y
      (before (bit u (i+1)) (update u i (some c))) :=
  apply (accept h c)

end Rule30.Penta.Splice.Signal
