import Rule30.PentaDriveGlyph

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

/-- Phase 3 and 4 differ just at site 7. -/
def state (b : Bool) : Digit := if b then 4 else 3

def result (p c : Bool) := if p then c else !c
def op (p b d : Bool) := result p (b || d)

def low (p : Bool) := if p then 12537 else 12505

/-- The three high bits are supplied by the preceding gate. -/
def key (p c : Bool) := low p + (if c then 393216 else 131072)

def codes (p c : Bool) := [key p c,140453,140453,140453]
def bundle (p c : Bool) (y : Row) := Dense.load (codes p c) y

theorem safe (p c : Bool) :
    Dense.safe (key p c)=true := by decide +revert +kernel

theorem guarded (p c : Bool) :
    (codes p c).all Dense.safe=true := by
  rw [codes,List.all_cons,safe]
  decide +kernel

def segment (p : Bool) : Op := ⟨13,18,key p false,10⟩

theorem guard (p : Bool) : (segment p).Safe := by
  constructor
  · exact Nat.le_of_lt (by change 10<13;decide)
  · change 18≤20;decide
  · change ∀i : Fin 4,∀j : Fin 256,(segment p).guard i.val j.val=true
    decide +revert +kernel


end Rule30.Penta.Splice
