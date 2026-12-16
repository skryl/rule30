import Rule30.DoubleRelayBobbinTrackAlignWalk
import Rule30.DoubleRelayBobbinTrackLatchMissing

/-! Every read arrives at a receiver block at the right phase after
the same 35·2^21−1 ordinary ticks, including the very first command. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Align
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open Rotor.Front.Pair.Compass
open Queue (panel data launch)
open TrackOrigin (board)
open TrackTriplet (init moment samples)
open Latch (table)
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {P u v w : Word} {H : Prop} {a b c i j k n : Nat}

open TrackChime (adjust)
open TrackTriplet (arrival)

def block := 2097152
def span := 35*block
def delay := span-1

def stamp (P w : Word) (i : Nat) := date (table P) (init w) i
def contact (P w : Word) (i : Nat) := bit (table P) (init w) i
def receipt (P w : Word) (i : Nat) := stamp P w i+delay

theorem live (h : Latch.Emitter P w H) (i : Nat) : line (table P) (init w) i≠[] :=
  h.ongoing i

theorem actual (h : Latch.Emitter P w H) (i : Nat) :
    contact P w i=samples P w i :=
  (genuine (live h i)).trans (Walker.true_bit _ _ i (live h i)).symm

theorem formula (h : Latch.Emitter P w H) (i : Nat) :
    receipt P w i=span+factor (init w)*((panel (table P)).P*
      (launch 0 (init w)+moment P w i)) := by
  rw [receipt,stamp,time (live h i),TrackTriplet.physical,age,scale,Nat.mul_assoc,
      Nat.mul_add (panel (table P)).P,Nat.mul_add (factor (init w))]
  unfold delay span block
  omega

theorem divided (P : Word) : (panel (table P)).P%block=0 := by
  rw [TrackTriplet.ticks P,show 192*P.length+284=21+(192*P.length+263) by omega,
    Nat.pow_add,show 2^21=2097152 from rfl,block]
  omega

theorem aligned (h : Latch.Emitter P w H) (i : Nat) :
    receipt P w i%block=0 := by
  rw [formula h,Nat.add_mod,span,Nat.mul_mod_left,Nat.zero_add,←Nat.mul_assoc,
    Nat.mul_mod,Nat.mul_mod (factor _),divided,Nat.mul_zero,Nat.zero_mod,Nat.zero_mul]
  rfl

theorem phase (h : Latch.Emitter P w H) (i : Nat) :
    receipt P w i%35=arrival P w (adjust w) i%35 := by
  rw [formula h,Nat.add_mod,span,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod,
      Nat.mul_mod,neutral,Nat.one_mul,Nat.mod_mod,TrackTriplet.scaled,arrival,
      TrackTriplet.physical,Nat.add_mod,TrackTriplet.scaled]
  change (11*(_+_)%35)=((11*launch 0 (init w)%35)%35+_)%35
  rw [Nat.mul_add,Nat.mod_mod,Nat.add_mod (11*launch 0 (init w))]

theorem order (h : Latch.Emitter P w H) (d : i<j) :
    receipt P w i<receipt P w j := by
  rw [receipt,receipt,stamp,stamp]
  exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le (grows (live h) i)
    (Latch.Missing.ordered (grows (live h)) _ _ d)) _

end Rule30.DoubleRelay.Bobbin.Track.Align
