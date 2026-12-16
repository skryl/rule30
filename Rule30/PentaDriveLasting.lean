import Rule30.PentaDriveFeedback

namespace Rule30.Penta.Drive
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Live Held packet act eval compose)
open Print (stepBy pulse)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : List Bool} {s r a : Digit} {b : Bool}

theorem persists (u : List Bool) (a r : Digit) (h : a≠r) :
    eval u a≠eval u r := by
  induction u generalizing a r with
  | nil => exact h
  | cons b u ih =>
    rw [Five.eval,Five.eval]
    have same : ∀ (b : Bool) (p q : Digit),act b p=act b q → p=q := by decide +kernel
    exact ih _ _ (fun e => h (same b _ _ e))

theorem causal (h : Live x (b::(u++v)) y s) :
    Print.phase (stepBy (stepBy x 1) u.length)≠
    Print.phase (stepBy (alternate x) u.length) := by
  have normal : Live (stepBy x 1) (u++v) y (act b s) := h.next
  have a := Print.phaseRead normal.execute.data
  have c := Print.phaseRead (feedback h).execute.data
  exact fun e => persists u _ _ (different b s) (a.symm.trans (e.trans c))


theorem coordinate (x : Row) (j : Nat) (i : Int) :
    stepBy (alternate x) j i =
    run (Recurrent.toggle (run x 8) (-1)) (31+39*j) (i-18-18*↑j) := by
  unfold stepBy alternate Recurrent.frame resume
  rw [Recurrent.translate,←run_add,Recurrent.translate,←run_add]
  unfold switch
  congr 1 <;> omega


end Rule30.Penta.Drive
