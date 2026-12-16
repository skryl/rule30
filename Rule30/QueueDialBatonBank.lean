import Rule30.QueueDialBatonClock

/-! Five consecutive late pins carry a full paired digit. Their order uses only the block clock and a fixed digit displacement. -/
namespace Rule30.Penta.Dial.Baton
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Print (stepBy pulse)
open Rail (Slot Frame Pair dual)
open Cord (Ready)
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {s r a : Digit} {b : Bool} {u v w : Word} {P A B : Tape}

def lane (t : Nat) (a d : Digit) : Nat := (2*(4+a-d)-turn t : Digit).val
def wire (x : Row) (t : Nat) (a d : Digit) := Rail.tap x (t+lane t a d)
def bank (x : Row) (t : Nat) (a : Digit) :=
  [wire x t a 0,wire x t a 1,wire x t a 2,wire x t a 3,wire x t a 4]

theorem bound (t : Nat) (a d : Digit) : lane t a d<5 := Fin.isLt _

theorem lanes (t : Nat) (a d e : Digit) : lane t a d=lane t a e ↔ d=e :=
  (by decide +kernel : ∀j z p q:Digit,
    (2*(4+z-p)-j : Digit).val=(2*(4+z-q)-j : Digit).val ↔ p=q) _ _ _ _

theorem clocked (s a d : Digit) (t : Nat) :
    phase s (t+lane t a d)=4 ↔ s+a=d := by
  have f : turn (t+lane t a d)=turn t+(2*(4+a-d)-turn t) := by
    apply Fin.ext
    simp only [turn,lane,Fin.add_def]
    omega
  rw [phase,f]
  exact (by decide +kernel : ∀j z p q:Digit,z+3*(j+(2*(4+p-q)-j))=4 ↔ z+p=q) _ _ _ _

theorem pair (h : Ready x s) (t : Nat) (a d : Digit) :
    wire x t a d=dual (decide (s+a=d)) := by
  rw [wire,lamp h]
  simp only [clocked]

theorem frame (h : Ready x s) (t : Nat) (a : Digit) :
    bank x t a=Rail.frame (some (s+a)) := by
  simp only [bank,pair h]
  generalize s+a=q
  exact (by decide +kernel : ∀z:Digit,
    [dual (decide (z=0)),dual (decide (z=1)),dual (decide (z=2)),
     dual (decide (z=3)),dual (decide (z=4))]=Rail.frame (some z)) q

theorem tag (a t : Digit) (n : Nat) : phase a n=4 ↔ a+t=4+t-3*turn n := by
  exact (by decide +kernel : ∀z p k:Digit,z+3*k=4 ↔ z+p=4+p-3*k) _ _ _

theorem direct (h : Ready x s) (t : Nat) (a : Digit) :
    Rail.tap x t=Rail.pair (Rail.frame (some (s+a))) (4+a-3*turn t : Digit).val := by
  rw [lamp h,Rail.data]
  simp only [tag s a,Rail.held,Option.some.injEq]

theorem consumed (h : Ready x s) (t : Nat) (a d : Digit) :
    let u := t+lane t a d
    let y := stepBy x u
    let b := decide (s+a=d)
    Ready y (phase s u) ∧ Cord.step y (.late b)=stepBy x (u+1) ∧
    Print.phase (stepBy x (u+1))≠Print.phase (Cord.step y (.late (!b))) := by
  have p : pulse x (t+lane t a d)=decide (s+a=d) := congrArg Prod.fst (pair h t a d)
  dsimp only
  rw [←p];exact accepted h _

end Rule30.Penta.Dial.Baton
