import Rule30.TrackUniformSite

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

/-- A full turn of the
receiver comprises exactly 35 blocks of 2^21 Rule 30 ticks each. -/
def turn := 35 * 2097152

/-- Delivery at constant speed toward the west, with one fixed startup
latency. The lag counts extra complete turns. These are target dates
for a wire, with no assertion yet that such a wire exists. -/
def delivery (P w : Word) (lag i : Nat) :=
  tick P w i + (turn-1) + turn*((pin P w i).toNat+lag)

def received (P w : Word) (lag t : Nat) :=
  ∃i,bit P w i=true ∧ delivery P w lag i=t

theorem orderedDelivery (h : Latch.Emitter P w H) (lag : Nat) (a : i<j) :
    delivery P w lag i<delivery P w lag j := by
  have u := ordered h a
  have r := moving h a
  unfold delivery turn
  omega

theorem slots (h : Latch.Emitter P w H) (lag i : Nat) :
    ∃n,TrackChime.Trio.date 0 n = delivery P w lag i := by
  have e : 2097152 ∣ (gate P w).P*(first w+moment P w i+retry i) :=
    Nat.dvd_mul_right_of_dvd (lattice P w) _
  refine ⟨delivery P w lag i/2097152,?_⟩
  unfold delivery turn TrackChime.Trio.date
  rw [date h]
  omega

theorem phase (h : Latch.Emitter P w H) (lag i : Nat) :
    delivery P w lag i%35=arrival P w (adjust w) i%35 := by
  have e : (gate P w).P*(first w+moment P w i+retry i)%35 =
      11*(first w+moment P w i+retry i)%35 := by
    rw [Nat.mul_mod,residue,←show 11%35=11 from rfl,←Nat.mul_mod]
  have z : adjust w=11*first w%35 := rfl
  have a : retry i%35=0 := Nat.mul_mod_left _ _
  have s := TrackTriplet.scaled P (moment P w i)
  rw [delivery,date h,arrival,TrackTriplet.physical,z]
  unfold turn
  omega

/-- The return speed is fixed.
The proposed straight paths do not meet while travelling west. -/
def passing (P w : Word) (i : Nat) (x : Int) :=
  tick P w i + turn*(pin P w i-x).toNat

theorem separatePaths (h : Latch.Emitter P w H) (e : i<j) (x : Int) (a : x≤pin P w i) :
    passing P w i x + turn < passing P w j x := by
  have := moving h e
  have := ordered h e
  unfold passing turn
  omega

theorem reaches (P w : Word) (i : Nat) :
    passing P w i 0+(turn-1)=delivery P w 0 i := by
  unfold delivery passing turn
  omega

end Rule30.TrackUniform
