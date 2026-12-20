import Rule30.GridRevisitPhaseForkWakeSubtractFront
import Rule30.LampStopBorrowTriplePacket

/-!
Four short routing words convert a single arriving command into the
initial controls of the three-stage subtractor. Each mode supplies
one and the same physical operand for both command values.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Three
open LampStop.Borrow
open LampStop.Borrow.Triple
open Diagonal (Digit)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4500

inductive Mode where
  | one
  | two
  | middle
  | both
def route : Mode → List Digit
  | .one => [0,3,0,0,0,0,3,3,3,0,3,3,0,3].map digit
  | .two => [0,0,3,3,0,3,3,3,3,3,0,0,0,0].map digit
  | .middle => [2,3,0,0,0,2,1,3,0].map digit
  | .both => [0,0,0,0,2,3,0,0,0,0,2,1,3,0].map digit
def first : Mode → Bool → Bool
  | .one,c | .two,c => c
  | _,_ => true
def second : Mode → Bool → Bool
  | .one,_ | .two,_ => false
  | _,c => c
def third : Mode → Bool → Bool
  | .one,_ => false
  | .middle,_ => true
  | _,c => c

def code (f : Mode) (w : List Bool) := route f ++ Triple.program w
def source (f : Mode) (a m : Nat) (w : List Bool) := Route.source a m (code f w)
def contact (f : Mode) (a m : Nat) (w : List Bool) := Route.contact a m (code f w)
def date (f : Mode) (a m : Nat) (w : List Bool) := Route.date a m (code f w)
def start (f : Mode) := (route f).length

theorem check (f : Mode) (c : Bool) :
    trim (process (Front.initial c) (route f))=key (first f c) (second f c) (third f c) := by
  cases f <;> cases c <;> decide +kernel

theorem ready (f : Mode) (a m : Nat) (w : List Bool) (c : Bool) :
    Ready (contact f a m w c) Route.ray (start f) (first f c) (second f c) (third f c) w := by
  have h := (Route.ready a m (code f w) c).data
  obtain ⟨s,e⟩ := follow (n:=9) (route f) (Triple.program w) h
  rw [Nat.zero_add,trimmed _ _ (by cases f <;> decide),Front.stagger] at s
  rw [Nat.zero_add] at e
  refine ⟨e,?_,?_⟩
  · unfold Valid;cases f <;> cases c <;> decide
  rw [contact,start,s,check]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Three
