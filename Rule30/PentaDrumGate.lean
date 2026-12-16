import Rule30.PentaCordSource

namespace Rule30.Penta.Drum
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove dual)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}
open Cord (Ready runPlain record play plain symbol step tap)
variable {z : Slot} {p q : Pair}

/-- All assignments occur at the beginning of the same 39-tick period. -/
def runBits (x : Row) (w : Word) := play x (plain w)

def logic (u v : Pair) : Word :=
  [false,false,u.2,v.2,true,v.1,false,u.1]

def gate (x : Row) (u v : Pair) : Row × Pair :=
  let w := logic u v
  (runBits x w,record x w 3)

theorem boolean (b c : Bool) :
    eval (logic (dual b) (dual c)) 0=0 ∧
    symbol (logic (dual b) (dual c)) 0 3=dual (b && c) := by
  decide +revert +kernel

theorem andGate (h : Ready x 0) (b c : Bool) :
    Ready (gate x (dual b) (dual c)).1 0 ∧
    (gate x (dual b) (dual c)).2=dual (b && c) := by
  have a := runPlain h (logic (dual b) (dual c))
  rw [(boolean b c).1] at a
  refine ⟨a,?_⟩
  dsimp only [gate]
  rw [Cord.agree h,(boolean b c).2]

def swap (p : Pair) : Pair := (p.2,p.1)

theorem invert (b : Bool) : swap (dual b)=dual (!b) := by cases b <;> rfl


end Rule30.Penta.Drum
