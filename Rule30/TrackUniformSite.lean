import Rule30.TrackUniformWalker

namespace Rule30.TrackUniform
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open Latch (table)
open TrackTriplet (init first moment arm samples stream rest arrival pulses)
open TrackChime (adjust)
open TrackOrigin (board literal)
open Walker (Hands)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

/-- A retry is far enough beyond the previous visit that every contact
lies strictly to its east. This estimate does not assume a bound on the
payload or on the command number. -/
def offset (P w : Word) (i : Nat) :=
  (gate P w).e.distance ((gate P w).i+(3*i+1))

theorem tap (P w : Word) (i : Nat) :
    (gate P w).tap (3*i+1) = -(offset P w i:Int) := by
  change 0-(offset P w i:Int)=_
  omega

theorem radius (P w : Word) (i : Nat) :
    offset P w i<4*((gate P w).P*2^(3*i)) := by
  have a := ((gate P w).e.bounds ((gate P w).i+(3*i+1))).2
  change _<2*((gate P w).e.period*2^((gate P w).i+(3*i+1))) at a
  rw [Nat.pow_add,Nat.pow_succ,←Nat.mul_assoc (gate P w).e.period,←Nat.mul_assoc _ _ 2] at a
  exact Nat.lt_of_lt_of_eq a (by
    change 2*(((gate P w).P*2^(3*i))*2)=_
    omega)

def base (P w : Word) (i : Nat) :=
  (gate P w).P * (first w+moment P w i)+1
def stepSize (P w : Word) (i : Nat) := (gate P w).P * 2^(3*i)

theorem locate (h : Latch.Emitter P w H) (i : Nat) :
    base P w i + 136*stepSize P w i < pin P w i ∧
    (pin P w i:Int) ≤ base P w i + 140*stepSize P w i := by
  have a : offset P w i<4*stepSize P w i := radius P w i
  have b : tick P w i=base P w i+140*stepSize P w i := by
    rw [date h,delay,Nat.mul_add,Nat.mul_left_comm _ 140]
    unfold base stepSize
    omega
  rw [pin,tap,b]
  omega

theorem positive (h : Latch.Emitter P w H) (i : Nat) : 0<pin P w i := by
  have := (locate h i).1
  omega

theorem moving (h : Latch.Emitter P w H) (a : i<j) : pin P w i<pin P w j := by
  have l := (locate h i).2
  have r := (locate h j).1
  have b : base P w i≤base P w j := Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.le_of_lt (TrackTriplet.increasing P w a)) _)) _
  have v : 8*stepSize P w i ≤ stepSize P w j := by
    rw [stepSize,stepSize,Nat.mul_left_comm 8]
    apply Nat.mul_le_mul_left
    rw [show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Rule30.TrackUniform
