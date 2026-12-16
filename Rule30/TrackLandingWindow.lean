import Rule30.TrackUniformBeam

namespace Rule30.TrackLanding
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open Latch (table)
open TrackTriplet (init first moment arm samples stream rest arrival pulses)
open TrackChime (adjust)
open TrackOrigin (board literal)
open TrackUniform (row tick bit pin stepSize turn gate retry base)
open TrackChime.Beat (Routed)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

/-- One window contains exactly 143 authentic readouts. Each slot adds
35 full returns to the same tap. No choice of slot changes the bit. -/
abbrev Slot := Fin 143

def stride (P w : Word) (i : Nat) := 140 * stepSize P w i
def delay (P w : Word) (i : Nat) (s : Slot) := stride P w i * (24+s.val)
def date (P w : Word) (i : Nat) (s : Slot) := tick P w i + delay P w i s
def site (P w : Word) (i : Nat) (s : Slot) := pin P w i + (delay P w i s:Int)

theorem factor (P w : Word) (i : Nat) (s : Slot) :
    delay P w i s=(gate P w).P*(2^(3*i+2)*(35*(24+s.val))) := by
  rw [delay,stride,TrackUniform.stepSize,Nat.pow_add,show 140=2^2*35 by decide]
  ac_rfl

theorem repeats (P w : Word) (i : Nat) (s : Slot) :
    delay P w i s%35=0 ∧ delay P w i s%2097152=0 := by
  constructor
  · rw [delay,stride,Nat.mul_assoc]
    omega
  rw [factor]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (TrackUniform.lattice P w) _)

theorem physical (h : Latch.Emitter P w H) (i : Nat) (s : Slot) :
    run (row P w) (date P w i s) (site P w i s)=bit P w i := by
  let a := (gate P w).tap (3*i+1)
  let t := first w+moment P w i+retry i
  let u := 2^(3*i+2)*(35*(24+s.val))
  have f : Ruler.frame (row P w) (date P w i s)=(gate P w).stream (t+u) := by
    rw [date,Ruler.add,TrackUniform.actual h,factor]
    exact (gate P w).offset _ _
  have r : site P w i s=a+↑(date P w i s) := by
    unfold site pin date a
    omega
  rw [r]
  change Ruler.frame _ _ a = Ruler.frame _ _ a
  rw [f,TrackUniform.actual h]
  exact (gate P w).periodic t _ _ _ ((gate P w).decreasing (by omega))

end Rule30.TrackLanding
