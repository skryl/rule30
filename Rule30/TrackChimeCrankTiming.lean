import Rule30.TrackChimeCrankRead

namespace Rule30.TrackChime.Crank
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! Arrival precedes every moving event read. -/

open Spindle (P)
open TrackUniform (stepSize)
variable {U u : Word} {H : Prop} (a : Mount U u)

theorem Mount.timing (g : Latch.Emitter U u H) (i : Nat) :
    a.tick i=(TrackUniform.gate U u).P*(TrackTriplet.first u+
      TrackTriplet.moment U u i+Cycle.pause a.device (3*i)) := by
  rw [Mount.tick,a.follows g,Mount.date,TrackTriplet.moment,
    Nat.add_assoc (TrackTriplet.first u) (TrackTriplet.arm U u i).elapsed]

theorem Mount.interval (g : Latch.Emitter U u H) (i : Nat) :
    Cycle.Board.base U u i+140*stepSize U u i≤a.tick i ∧
    a.tick i≤Cycle.Board.base U u i+210*stepSize U u i := by
  rw [a.timing g,Nat.mul_add,Cycle.Board.base,stepSize,Cycle.pause,Nat.pow_succ,
    ←Nat.mul_assoc (TrackUniform.gate U u).P,←Nat.mul_assoc (TrackUniform.gate U u).P]
  unfold Cycle.count
  split <;> omega

variable (m : Nat) (b : Bool) (i : Nat)

theorem magnitude : S m*17<stepSize P (word m b) i := by
  rw [stepSize,TrackUniform.period]
  apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  rw [TrackTriplet.ticks]
  apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have a := (TrackUniform.size (word m b)).1
  rw [size] at a
  exact Nat.lt_trans (by omega) (Nat.lt_two_pow_self (n:=(TrackUniform.pack (word m b)).length+1))

theorem predicts : due m+47<(mount m b).tick i := by
  have := alignment m
  have := room m
  have := large m
  have := magnitude m b i
  have := (mount m b).interval (source m b) i
  unfold due
  unfold T destination J at *
  omega

end Rule30.TrackChime.Crank
