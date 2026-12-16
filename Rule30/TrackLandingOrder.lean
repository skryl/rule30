import Rule30.TrackLandingCover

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

theorem range (P w : Word) (i : Nat) (s : Slot) :
    3360 * stepSize P w i ≤ delay P w i s ∧
    delay P w i s ≤ 23240 * stepSize P w i := by
  have a := Nat.mul_le_mul_left (stride P w i) (show 24≤24+s.val by omega)
  have b := Nat.mul_le_mul_left (stride P w i) (show 24+s.val≤166 by omega)
  unfold delay stride
  unfold stride at a b
  omega

theorem bounds (h : Latch.Emitter P w H) (i : Nat) (s : Slot) :
    base P w i + 3496*stepSize P w i < site P w i s ∧
    site P w i s < date P w i s ∧
    date P w i s ≤ base P w i + 23380*stepSize P w i := by
  have f := (TrackUniform.locate h i).1
  have r := range P w i s
  have v := TrackUniform.margin P w i
  have u : tick P w i = base P w i + 140*stepSize P w i := by
    rw [TrackUniform.date h,TrackUniform.delay,Nat.mul_add,Nat.mul_left_comm _ 140]
    unfold base stepSize
    omega
  rw [site,date]
  have e : pin P w i<tick P w i := by
    rw [pin,TrackUniform.tap]
    omega
  omega

theorem separation (h : Latch.Emitter P w H) (a : i<j) (r s : Slot) :
    date P w i r < site P w j s := by
  have l := bounds h i r
  have u := bounds h j s
  have v : base P w i≤base P w j := Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.le_of_lt (TrackTriplet.increasing P w a)) _)) _
  have z : 8*stepSize P w i ≤ stepSize P w j := by
    rw [stepSize,stepSize,Nat.mul_left_comm 8]
    apply Nat.mul_le_mul_left
    rw [show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem moving (h : Latch.Emitter P w H) (a : i<j) (r s : Slot) :
    site P w i r < site P w j s ∧ date P w i r < date P w j s := by
  have l := bounds h i r
  have u := bounds h j s
  have v := separation h a r s
  omega

theorem position (h : Latch.Emitter P w H) (i : Nat) (s : Slot) :
    0<site P w i s := by
  have := (bounds h i s).1
  omega

end Rule30.TrackLanding
