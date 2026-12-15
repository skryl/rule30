import Rule30.TwoFeedbackRear

/-!
The first two bits return every eight clock turns. The rear
bit alternates, yielding an uncoupled 16-turn storage cycle.
At the writer's exit a single raw bit can invert that memory
while leaving all earlier sites and the future tape unchanged.
-/
namespace Rule30.Two.Feedback.Control.Rear
open Recurrent Recurrent.Line Packet Plan.Packed Routing Routing.Op Stride

private def half (l : Level) (b : Bool) := [
  "31333313331333313333333333333333133333",
  "13333133331331333333333333333333313333",
  "13313333333333333333333133333333113333",
  "13333311333313333333333313333333333333",
  "13333133333311333333333313333333333333",
  "133333333333333331333333333333333333",
  "11333333313333333333333133331333333333",
  "31133333313313133333333333333333333333"][l.val+if b then 0 else 4]!

private theorem half_ok (l : Level) (b : Bool) :
    finalCheck 8 439 (packet l b) (packet l (!b)) (Stride.parse (half l b))=true := by
  decide +revert +kernel

variable {x y : Row} {l : Level} {b : Bool}

theorem Port.halfTurn (a : Port x (Line.clock 8 y) l b) : Port (frame x 8) y l (!b) :=
  finish a.base a.data (by decide) (half_ok l b)

theorem Port.wait (a : Port x (Line.clock 16 y) l b) : Port (frame x 16) y l b := by
  rw [show 16=8+8 by decide,Line.clock_add] at a
  have g := a.halfTurn.halfTurn
  rw [Bool.not_not,← frame_add] at g
  exact g

theorem Port.store (n : Nat) (a : Port x (Line.clock (16*n) y) l b) :
    Port (frame x (16*n)) y l b := by
  induction n generalizing x with
  | zero => rw [Nat.mul_zero,frame_zero];exact a
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,Line.clock_add] at a
    rw [Nat.mul_succ,Nat.add_comm,frame_add]
    exact ih a.wait

theorem Port.tap (a : Port x y 2 b) : x 365=b := by
  have h : ∀ b : Bool, (packet 2 b).testBit 365=b := by decide +kernel
  exact (a.data 365 (by decide)).symm.trans (h b)

def edit (x : Row) := toggle x 365

theorem single (r : Row) (i : Int) : edit r i≠r i ↔ i=365 := toggle_one _ _ _

private def edited (b : Bool) := [
  "333333333333333333333333333333333333333333313333133333333331333331313333333333333313333333333333333333333333",
  "11333333333333333333333333333333333131333333333333333333333333333331331333333333313333333313333333331333333333"][if b then 0 else 1]!

private theorem edited_ok (b : Bool) :
    finalCheck 24 439 (packet 2 b ^^^ (1 <<< 365)) (packet 2 b)
      (Stride.parse (edited b))=true := by decide +revert +kernel

theorem Port.intervene (a : Port x (Line.clock 24 y) 2 b) :
    Port (frame (edit x) 24) y 2 b := by
  have base : LeftEq (edit x) (Line.clock 24 y) := by
    intro i hi
    rw [edit,toggle,if_neg (by omega),a.base _ hi]
  exact finish base (changed a.data 365) (by decide) (edited_ok b)

theorem Port.plain (a : Port x (Line.clock 24 y) 2 b) :
    Port (frame x 24) y 2 (!b) := by
  rw [show 24=16+8 by decide,Line.clock_add] at a
  rw [show 24=16+8 by decide,frame_add]
  exact a.wait.halfTurn

end Rule30.Two.Feedback.Control.Rear
