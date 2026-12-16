import Rule30.TrackOriginClock
import Rule30.ForwardLoomB75MeterTrack

namespace Rule30.TrackOrigin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {u v w P : Word} {k i j s t n : Nat} {d : Int}

open ForwardLoom.B75.Meter (Schedule Ready slot triple divides latchWide)
open TrackClock (reports)
variable (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

/-- All literal dates have the same remainder one, regardless of
the input. One constant delay puts every delivery on a meter return. -/
def delivered (k : Nat) := 524287 + literalClock q s k

theorem supply : Schedule (delivered q s) := by
  refine ⟨?_,fun k=>Nat.add_lt_add_left (rises (live q s) k) _⟩
  intro k
  have d := divides (latchWide Latch.Script.P)
  have h : 524288 ∣ (panel Latch.Script.program).P := d
  have e : 524288 ∣ TrackClock.repeatClock q s k :=
    Nat.dvd_trans h (Nat.dvd_mul_right _ _)
  rw [delivered,literalClock,date (live q s k),age,scale]
  change 524288 ∣ 524287 + (_ * (panel Latch.Script.program).P * _ + 1 +
    _ * TrackClock.repeatClock q s k)
  rw [←Nat.add_assoc,←Nat.add_assoc,Nat.add_right_comm 524287 _ 1]
  exact Nat.dvd_add (Nat.dvd_add (Nat.dvd_refl _)
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd h _) _))
    (Nat.dvd_mul_left_of_dvd e _)

theorem supplied {x : Row} (ready : Ready x (slot 0)) (k : Nat) :
    (∃j,triple x (fun i=>delivered q s (k+i)) j) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (((supply q s).late k).detect ready).trans
    ((TrackClock.translated (fun j=>literalClock q s (k+j)) 524287).trans (late q s k))

end Rule30.TrackOrigin
