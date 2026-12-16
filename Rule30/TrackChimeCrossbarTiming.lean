import Rule30.TrackChimeCrossbarCausal

namespace Rule30.TrackChime.Crossbar
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Spindle (P)
open Weave (Machine State)

/-! Input length and sender distance can both grow while
the stationary observation precedes every scheduled moving read. -/

open TrackUniform (stepSize)

variable (m r : Nat) (a b : Bool) (i : Nat)

theorem magnitude : 73+1024*L m<stepSize P (input m a b) i := by
  rw [stepSize,TrackUniform.period]
  apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  rw [TrackTriplet.ticks]
  apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have z := (TrackUniform.size (input m a b)).1
  rw [width] at z
  exact Nat.lt_trans (by omega)
    (Nat.lt_two_pow_self (n:=(TrackUniform.pack (input m a b)).length+1))

theorem predicts (l : r≤L m) : deadline r<(mount m r a b).tick i := by
  have := many m
  have := magnitude m a b i
  have := (mount m r a b).interval (source m a b) i
  unfold deadline J
  omega

theorem growth : m<J m ∧ m<(input m a b).length ∧ m≤L m := by
  have := many m
  rw [width]
  unfold J
  omega

end Rule30.TrackChime.Crossbar
