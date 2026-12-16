import Rule30.PentaRailSource
import Rule30.PentaDriveFeedback
import Rule30.TwoFeedbackFiveDwell

namespace Rule30.Penta.Cord
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove)
open Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}

abbrev Ready (x : Row) (s : Digit) := Held x profile s

/-- The only non-Rule 30 operation in this model is assigning one
physical site. Its value will be fixed or a literal tap reading. -/
def set (x : Row) (b : Bool) : Row := fun i => if i= -1 then b else x i

theorem replace (x : Row) (b : Bool) (i : Int) (l : i≠ -1) : set x b i=x i := if_neg l

theorem zero (h : Ready x s) : Live x [false] profile s :=
  ⟨h.base.trans (Five.Dwell.hold 1).symm,h.data⟩

theorem supply (h : Ready x s) (b : Bool) :
    Live (set x b) [b] profile s := by
  have a := zero h
  have k := a.command
  cases b
  · have p : set x false=x := by
      funext i
      by_cases e : i= -1
      · rw [set,if_pos e,e,k]
      exact replace _ _ _ e
    rwa [p]
  have p : set x true=Recurrent.toggle x (-1) := by
    funext i
    rw [set,Recurrent.toggle]
    by_cases e : i= -1
    · rw [if_pos e,if_pos e,e,k];rfl
    rw [if_neg e,if_neg e]
  rw [p]
  exact a.reverse

/-- Two possible write times, both on the same cell. Early uses
the ordinary command pin. Late starts with the unaltered clock. -/
inductive Input where
  | early (bit : Bool)
  | late (bit : Bool)

def first (x : Row) : Input → Row
  | .early b => set x b
  | .late _ => x

def second (x : Row) : Input → Row
  | .early b => run (first x (.early b)) 8
  | .late b => set (run x 8) b

def step (x : Row) (a : Input) : Row := fun j => run (second x a) 31 (j-18)
def tap (x : Row) (b : Bool) : Pair := (run (set x b) 8 (-1),run (set x b) 7 0)

theorem ordinary (x : Row) (b : Bool) :
    step x (.early b)=Recurrent.frame (set x b) 3 := by
  funext j
  rw [step,second,first,←run_add]
  rfl

end Rule30.Penta.Cord
