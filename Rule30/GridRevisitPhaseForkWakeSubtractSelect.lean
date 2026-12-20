import Rule30.GridRevisitPhaseForkWakeSubtractReset

/-!
A fixed 20-pair instruction chooses either of two control settings
from one incoming bit. All 25 choices are supported. The five settings
arm no stage, one chosen stage, or the first and third stages.
A separate constant word arms all three stages.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Reset
open LampStop.Borrow
open LampStop.Borrow.Triple
open Diagonal (Digit)
set_option maxHeartbeats 10000000
set_option maxRecDepth 4500

inductive Choice where
  | clear
  | first
  | middle
  | last
  | both

def Choice.g : Choice → Bool
  | .first | .both => true
  | _ => false
def Choice.h : Choice → Bool
  | .middle => true
  | _ => false
def Choice.r : Choice → Bool
  | .last | .both => true
  | _ => false

def select : Choice → Choice → List Digit
  | .clear,.clear => [0,0,0,0,0,0,0,0,1,1,2,1,2,1,2,1,2,0,0,0].map digit
  | .clear,.first => [0,0,0,3,0,0,3,0,0,3,3,3,3,3,3,0,3,3,0,3].map digit
  | .clear,.middle => [0,0,0,0,0,0,3,0,3,0,1,2,2,0,2,3,2,1,3,3].map digit
  | .clear,.last => [0,0,0,0,0,0,0,3,0,1,2,2,0,2,0,2,1,2,0,0].map digit
  | .clear,.both => [0,0,0,0,3,0,3,3,3,0,3,0,3,3,3,0,3,3,0,3].map digit
  | .first,.clear => [0,3,0,3,0,0,3,0,0,3,3,3,3,3,3,0,3,3,0,3].map digit
  | .first,.first => [0,0,0,0,0,0,0,0,1,2,1,2,1,2,1,2,0,1,2,3].map digit
  | .first,.middle => [0,0,0,3,0,3,0,0,3,0,0,3,3,0,3,0,0,3,0,3].map digit
  | .first,.last => [0,0,3,0,0,3,0,0,3,0,3,0,0,0,0,0,0,3,0,3].map digit
  | .first,.both => [0,0,0,0,0,0,0,0,3,0,1,0,3,2,1,2,0,1,2,3].map digit
  | .middle,.clear => [0,0,0,0,0,0,0,0,3,0,1,2,2,0,2,3,2,1,3,3].map digit
  | .middle,.first => [0,0,0,0,0,3,0,0,3,0,0,3,3,0,3,0,0,3,0,3].map digit
  | .middle,.middle => [0,0,0,0,0,0,0,0,1,1,2,1,2,1,2,3,2,1,3,3].map digit
  | .middle,.last => [0,0,0,0,0,0,3,0,1,0,3,2,0,0,0,0,1,1,2,0].map digit
  | .middle,.both => [0,0,0,0,0,0,3,0,0,3,0,0,3,0,0,0,0,3,0,3].map digit
  | .last,.clear => [0,0,0,0,0,0,3,0,3,0,2,2,0,0,0,2,1,2,0,0].map digit
  | .last,.first => [3,0,3,0,0,3,0,0,3,0,3,0,0,0,0,0,0,3,0,3].map digit
  | .last,.middle => [0,0,0,0,0,3,0,3,0,2,2,3,0,3,2,3,1,0,1,2].map digit
  | .last,.last => [0,0,0,0,0,0,0,1,2,1,2,1,2,1,2,2,3,2,2,0].map digit
  | .last,.both => [0,3,0,3,3,0,3,0,3,3,0,3,3,3,3,3,0,0,0,0].map digit
  | .both,.clear => [0,0,0,0,3,0,3,3,3,0,0,0,3,3,3,0,3,3,0,3].map digit
  | .both,.first => [0,0,0,0,0,0,0,0,3,0,1,0,3,2,2,0,0,1,2,3].map digit
  | .both,.middle => [0,0,0,0,0,3,0,3,3,0,0,3,0,0,3,0,3,3,0,3].map digit
  | .both,.last => [0,0,0,3,3,0,3,0,3,3,0,3,3,3,3,3,0,0,0,0].map digit
  | .both,.both => [0,0,0,0,0,0,0,0,0,0,1,1,2,1,2,1,2,1,2,3].map digit

def allThree := [0,0,0,0,0,0,0,1,1,2,1,2,1,2,1,0,2,2,0,3].map digit

def choose (a b : Choice) (c : Bool) := if c then b else a

theorem size (a b : Choice) : (select a b).length=20 := by
  cases a <;> cases b <;> rfl

theorem checked (a b : Choice) (c : Bool) :
    let d := choose a b c
    Mask.check c (select a b) (key d.g d.h d.r)=true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

variable {x : Row} {j : Int} {c : Bool} {v : List Digit} {w : List Bool}
variable {a b : Choice}

theorem selected (p : Port x j c (select a b ++ v)) :
    let d := choose a b c
    Reads x (j-1) 20 v ∧ trim (line x j 20 9)=key d.g d.h d.r := by
  have h := Mask.pass p (checked a b c)
  rw [size] at h
  exact h

theorem begin (p : Port x j c (select a b ++ (Triple.program w ++ v))) :
    let d := choose a b c
    Ready x j 20 d.g d.h d.r w := by
  obtain ⟨s,e⟩ := selected p
  refine ⟨?_,?_,e⟩
  · intro i l
    rw [s _ (by rw [List.length_append];omega),List.getElem_append_left l]
  have h (d : Choice) : Valid d.g d.h d.r := by cases d <;> unfold Valid <;> decide
  exact h _

theorem constant (p : Port x j c (allThree ++ v)) :
    Reads x (j-1) 20 v ∧ trim (line x j 20 9)=key true true true :=
  Mask.pass p (show Mask.check c allThree (key true true true)=true by
    cases c <;> decide +kernel)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Reset
