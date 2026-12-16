import Rule30.PentaTriadSource
import Rule30.PentaDrumMatch

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
abbrev Bits := List Bool

def phase (q : Bool) : Digit := if q then 1 else 0

/-- Five copies of the same bit. A zero does nothing. A one
interchanges phases two and four. -/
def call (b : Bool) : Bits := [b,b,b,b,b]

/-- An XOR on the two states used at token boundaries. -/
def swap (b : Bool) : Bits := [false,b,false,b,b]

theorem identity (s : Digit) : eval (call false) s=s := by decide +revert +kernel
theorem stay (s : Digit) : eval (swap false) s=s := by decide +revert +kernel

theorem flip (b q : Bool) : eval (swap b) (phase q)=phase (xor q b) := by
  decide +revert +kernel

def front (r : Bool) : Bits :=
  if r then [false,false] else [false,false,false,false]

def back (r : Bool) : Bits :=
  if r then [false,false,false] else [false]

theorem test (b r q : Bool) :
    let s := eval (call b) (eval (front r) (phase q))
    beam false s=(decide (q=r) && b) ∧
    eval (back r) (eval (call b) s)=phase q := by
  decide +revert +kernel

theorem low (h : Ready x s) : Cord.set x false=x := by
  have g := (Cord.zero h).command
  funext i
  by_cases e : i= -1
  · rw [Cord.set,if_pos e,e,g]
  exact Cord.replace _ _ _ e


end Rule30.Penta.Tern
