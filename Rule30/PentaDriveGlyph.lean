import Rule30.PentaDriveLasting

namespace Rule30.Penta.Drive
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Live Held packet act eval compose)
open Print (stepBy pulse)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : List Bool} {s r a : Digit} {b : Bool}

theorem downstream {a : Digit}
    (h : Live x (b::(u++(Print.glyph true a ++ v))) y s) :
    Print.window (stepBy (stepBy x 1) u.length) 8 ≠
    Print.window (stepBy (alternate x) u.length) 8 := by
  have normal : Live (stepBy x 1) (u++(Print.glyph true a ++ v)) y (act b s) := h.next
  have first : Live (stepBy (stepBy x 1) u.length) (Print.glyph true a ++ v) y
      (Five.eval u (act b s)) := normal.execute
  have second : Live (stepBy (alternate x) u.length) (Print.glyph true a ++ v) y
      (Five.eval u (other b s)) := (feedback h).execute
  rw [Print.printed first,Print.printed second]
  have inj : ∀ i j k : Digit,Print.mask true (i+k)=Print.mask true (j+k) → i=j := by
    decide +kernel
  exact fun e => persists u _ _ (different b s) (inj _ _ _ e)

theorem entry (x : Row) (j : Nat) :
    pulse (alternate x) j=
      run (switch x) (39*(j+1)) (-1-18*↑(j+1:Nat)) := by
  rw [Print.physical]
  unfold alternate Recurrent.frame resume
  rw [Recurrent.translate,←run_add,Recurrent.translate,←run_add]
  congr 1 <;> omega


end Rule30.Penta.Drive
