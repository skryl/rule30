import Rule30.PentaPrintInstall

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry
open RelayGate (pin zero)

def width (P : Tape) (n : Nat) := (RelayGate.Mark.ray (length P n)+15).toNat

theorem span (P : Tape) (n : Nat) : width P n=8430+1617*(cost P*n+8) := by
  unfold width RelayGate.Mark.ray length RelayGate.pin RelayGate.zero RelayGate.port RelayGate.stage
    RelayGate.shift RelayGate.ticks Shell.base Shell.distance Canal.site
  omega

def install (P : Tape) (s : Digit) (A : Tape) : Shell.Strip where
  x := seed P s A
  width := width P A.length
  left := Shell.start (RelayGate.deliver (RelayGate.Mark.waiting (program P s A) true))
  right := by
    intro i l
    let a := RelayGate.Mark.ray (program P s A).length
    rw [width,←size P s A] at l
    change ↑(a+15).toNat < i at l
    have h := RelayGate.Mark.above (program P s A) true (i-a).toNat
    rw [show RelayGate.Mark.ray (program P s A).length+↑(i-a).toNat=i by change a+_=i;omega] at h
    refine h.trans (Nat.testBit_lt_two_pow ?_)
    exact Nat.lt_of_lt_of_le (show RelayGate.Mark.roof true<2^16 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))


end Rule30.Penta.Print
