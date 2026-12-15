import Rule30.TwoFeedbackRearRead
import Rule30.TwoFeedbackRearWrite
import Rule30.TwoFeedbackRearClock

/-!
A rear-only handoff and a closed two-input NAND gate. The two
copies of the output return at exactly the next gate's two input
sites, in the format needed for its full physical transition.
-/
namespace Rule30.Two.Feedback.Control.Rear
open Recurrent Recurrent.Line

variable {x y : Row} {l : Level} {b c : Bool}

abbrev Twin (r t : Row) (p h : Bool) := Port r t (pair false p) h

theorem Twin.signals (a : Twin x y b c) : x 40=false ∧ x 77=b ∧ x 403=c := by
  have h := a.read
  rw [(read_bits _ _).1,(read_bits _ _).2] at h
  exact h

def gate (t : Row) := Line.clock 8 (Read.tape t)

theorem Twin.nand (a : Twin x (gate y) b c) :
    Twin (frame x 310) y (!(b && c)) (!(b && c)) := by
  have h := Read.all a.halfTurn
  rw [← frame_add,show Read.select (pair false b) (!c)=(!(b && c)) by
    cases b <;> cases c <;> rfl] at h
  exact h

theorem Twin.fanout (a : Twin x (gate y) b c) :
    run x 4030 (77-1860)=(!(x 77 && x 403)) ∧ run x 4030 (403-1860)=(!(x 77 && x 403)) := by
  rw [a.signals.2.1,a.signals.2.2]
  exact a.nand.signals.2

def rest (t : Row) := Line.clock 24 (Read.tape t)
def bridge (n : Nat) (t : Row) := Write.tape (Line.clock (16*n) (rest t))

/-- Store the result for any whole number of cycles. The first
365 sites at handoff are independent of the computed bit. -/
theorem Port.saved (n : Nat) (a : Port x (bridge n y) l b) :
    Port (frame x (164+16*n)) (rest y) 2 (low l || high l) := by
  rw [frame_add]
  exact Port.store n (Write.transfer a)

/-- Ordinary route from the two front bits, through the distant
memory, to both input sites of the next NAND. -/
theorem Port.nor (n : Nat) (a : Port x (bridge n y) l b) :
    Twin (frame x (490+16*n)) y (!(low l || high l)) (!(low l || high l)) := by
  have h := Read.transfer (a.saved n).plain
  rw [← frame_add,← frame_add,show 164+16*n+24+302=490+16*n by omega] at h
  exact h

/-- Inverting the one site that stores the computed answer after
the delay reverses both output copies. -/
theorem Port.test (n : Nat) (a : Port x (bridge n y) l b) :
    let r := frame x (164+16*n)
    r 365=(low l || high l) ∧ r 403=(low l || high l) ∧
    Twin (frame r 326) y (!r 365) (!r 365) ∧
    Twin (frame (edit r) 326) y (r 365) (r 365) := by
  have m := a.saved n
  dsimp only
  rw [m.tap]
  refine ⟨rfl,m.read.2.2,?_,?_⟩
  · rw [show 326=24+302 by decide,frame_add]
    exact Read.transfer m.plain
  rw [show 326=24+302 by decide,frame_add]
  exact Read.transfer m.intervene

end Rule30.Two.Feedback.Control.Rear
