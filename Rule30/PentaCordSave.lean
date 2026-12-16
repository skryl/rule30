import Rule30.PentaCordAlarm
import Rule30.PentaCordOutput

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

def store := Print.glyph true 0
def saved (x : Row) := read (record x store)
def passed (x : Row) := play x (plain store)

/-- Five literal wires of the saved phase in launch order. -/
def pins (w : Frame) : Word :=
  [(pair w 1).1,(pair w 3).1,(pair w 0).2,(pair w 2).2,(pair w 3).1]

theorem saving (h : Ready x s) :
    saved x=Rail.frame (some s) ∧ Ready (passed x) s := by
  constructor
  · rw [saved,agree h,store,copied,(show ∀q : Digit, q+0=q by decide) s]
    rfl
  have g := runPlain h store
  rw [store,Print.restored] at g
  exact g

theorem returns (s : Digit) :
    value 0 (plain (pins (Rail.frame (some s))))=s := by decide +revert +kernel

def resume (x : Row) (D : List Frame) : Row :=
  let u := Recurrent.frame (inspect (passed x) D) 3
  play u (reset ++ plain (pins (saved x)))

theorem restored (h : Ready x s) (D : List Frame) : Ready (resume x D) s := by
  obtain ⟨a,g⟩ := saving h
  have f := valid g (start ++ (scan D ++ [Input.early false,Input.early false]))
  have k := valid (zero f).next (reset++plain (pins (saved x)))
  have neutral (u : Digit) : value u (reset++plain (pins (saved x)))=s := by
    rw [value_append,clean,a,returns]
  rw [neutral] at k
  unfold resume inspect
  exact k

end Rule30.Penta.Cord
