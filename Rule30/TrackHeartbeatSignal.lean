import Rule30.TrackHeartbeatSparse
import Rule30.TrackHeartbeatLatch
import Rule30.DoubleRelayBobbinTrackLatchOrder

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Neither command stream can be emitted as raw hits of one
level on a blank-west row, even when the transmitter is free to
suppress any number of desired hits. -/

open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Latch
open TrackClock (gap)

variable {P v : Word} {H : Prop}

theorem ordered (P v : Word) (launch : Bool) : Ordered (Clock.trace P v launch) := by
  intro j k h
  induction k with
  | zero => rw [show j=0 by omega];exact Nat.le_refl _
  | succ k ih =>
    by_cases s : j=k+1
    · rw [s];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (Clock.rising P v launch k))

theorem rare (e : Emitter P v H) (launch : Bool) : Sparse (Clock.trace P v launch) := by
  refine ⟨1,fun j => ?_⟩
  rw [Nat.mul_one]
  apply Nat.le_trans _ (show gap (Clock.trace P v launch) j≤Clock.trace P v launch (j+1)
    from Nat.sub_le _ _)
  rw [Order.duration e]
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.le_trans (Order.base _)
    (Nat.le_add_right _ (Order.extra launch))))
  rw [Order.unit,Nat.pow_mul]
  exact Nat.le_mul_of_pos_left _ ((Rotor.Front.Pair.Compass.Queue.panel _).e.positive _)

theorem signal (e : Emitter P v H) (launch : Bool)
    {x : Row} {z : Int} (d : Center.Edge x z) (i : Int) (b : Bool) (W T : Nat) :
    ∃t,T≤t ∧ run x t i=b ∧ ∀j,t+W<Clock.trace P v launch j ∨
      Clock.trace P v launch j+W<t :=
  stray d (ordered P v launch) (rare e launch) i b W T

end Rule30.TrackHeartbeat
