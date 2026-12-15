import Rule30.DoubleTapeDispatchDebit

/-! One physical cycle. An incoming command debits a digit. Its
written low bit drives a register and the copied carry feeds the
next guarded command. Both lines support either polarity. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
open Ruler
open Routing.Op (LeftEq Pins)
open Two.Feedback.Five
set_option Elab.async false

def source (c b : Bool) (target : Row) := prepare c (release c (c ^^ b) target)
def period (c : Bool) := 5376+ticks c
def span (c : Bool) := 10752+width c
def destination (x : Row) (c : Bool) := Guarded.after x (period c) (span c)
def altered (x : Row) (c : Bool) :=
  Guarded.after (swapped (issue x) c) (ticks c-35) (width c)
def copied (x : Row) (c : Bool) := wire (frame (issue x) 7) 0 c

def Round (x : Row) (c : Bool) :=
  Paid (later x 608) c (x 0) ∧
  Transfer (issue x) c (x 0 ^^ c) ∧
  copied x c=(due (later x 608) 6 ^^ (!c))

variable {x y : Row} {c b : Bool} {k : Nat}

theorem source.pins (c b : Bool) (h : Pins x k y) :
    Pins (source c b x) (span c+k) (source c b y) := by
  rw [span,Nat.add_assoc]
  exact prepare.pins _ (release.pins _ _ h)

theorem send (a : LeftEq x (source c b y)) (g : x 1=true) :
    Round x c ∧ Reached (destination x c) y (x 0 ^^ b) ∧
    Reached (altered x c) y (!(x 0 ^^ b)) := by
  obtain ⟨d,l,f⟩ := prepare.send a g
  obtain ⟨tr,s,u⟩ := release.send l f
  rw [issue.time,Guarded.after_after,
    show (x 0 ^^ c ^^ (c ^^ b))=(x 0 ^^ b) by cases x 0 <;> cases c <;> cases b <;> decide] at s
  rw [show ((! (x 0 ^^ c)) ^^ (c ^^ b))=(!(x 0 ^^ b)) by
    cases x 0 <;> cases c <;> cases b <;> decide] at u
  refine ⟨⟨d,tr,?_⟩,s,u⟩
  rw [copied,tr.2.1,d.2.2.2.1]
  cases x 0 <;> cases c <;> decide

def tile (c b : Bool) : Guarded.Tile where
  ticks := period c
  cells := span c
  pos := by unfold span;omega
  act q := q ^^ b
  make := source c b
  Observed x := Round x c
  preserve := source.pins _ _
  send := by
    intro x y a g
    have h := Loop.send a g
    exact ⟨h.1,h.2.1⟩

theorem emit (a : LeftEq x (source c b y)) (g : x 1=true) :
    destination x c 0=(copied x c ^^ (c ^^ b)) ∧
    altered x c 0=(!destination x c 0) := by
  obtain ⟨h,s,u⟩ := send a g
  rw [s.2.1,u.2.1,copied,h.2.1.2.1]
  cases x 0 <;> cases c <;> cases b <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
