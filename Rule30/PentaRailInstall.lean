import Rule30.PentaRailSweep

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}
open RelayGate (board zero pin)

def program (P : Tape) (s : Digit) (L : List Slot) := move (s+1) ++ commands P L
def length (P : Tape) (n : Nat) := 8 + width P*n
def seed (P : Tape) (s : Digit) (L : List Slot) :=
  RelayGate.Mark.physical (program P s L) true
def start (P : Tape) (n : Nat) (x : Row) := board x 196 (length P n) 8

theorem budget (P : Tape) (s : Digit) (L : List Slot) :
    (program P s L).length=length P L.length := by
  rw [program,List.length_append,Print.moveLength,size];rfl

theorem launch (P : Tape) (s : Digit) (L : List Slot) :
    ∃y,Live (start P L.length (seed P s L)) (commands P L) y s := by
  have h := RelayGate.launch (u:=move (s+1)) (v:=commands P L)
    (RelayGate.Mark.waiting (program P s L) true) (budget P s L)
  have e := RelayGate.Mark.contact (program P s L) true
  rw [budget] at e
  rw [Print.moveLength,e,Print.moveValue] at h
  rw [show RelayGate.initial true+(s+1)=s from
    (show ∀q : Digit, RelayGate.initial true+(q+1)=q by decide) s] at h
  exact ⟨_,h⟩


open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry
open RelayGate (pin zero)

def extentAt (P : Tape) (n : Nat) := (RelayGate.Mark.ray (length P n)+15).toNat

theorem footprint (P : Tape) (n : Nat) : extentAt P n=8430+1617*(width P*n+8) := by
  unfold extentAt RelayGate.Mark.ray length RelayGate.pin RelayGate.zero RelayGate.port RelayGate.stage
    RelayGate.shift RelayGate.ticks Shell.base Shell.distance Canal.site
  omega

def install (P : Tape) (s : Digit) (L : List Slot) : Shell.Strip where
  x := seed P s L
  width := extentAt P L.length
  left := Shell.start (RelayGate.deliver (RelayGate.Mark.waiting (program P s L) true))
  right := by
    intro i l
    let a := RelayGate.Mark.ray (program P s L).length
    rw [extentAt,←budget P s L] at l
    change ↑(a+15).toNat < i at l
    have h := RelayGate.Mark.above (program P s L) true (i-a).toNat
    rw [show RelayGate.Mark.ray (program P s L).length+↑(i-a).toNat=i by change a+_=i;omega] at h
    refine h.trans (Nat.testBit_lt_two_pow ?_)
    exact Nat.lt_of_lt_of_le (show RelayGate.Mark.roof true<2^16 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))




end Rule30.Penta.Rail
