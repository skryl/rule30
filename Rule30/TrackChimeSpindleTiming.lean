import Rule30.TrackChimeSpindleRead

namespace Rule30.TrackChime.Spindle
open Rule30.DoubleRelay.Bobbin.Track
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! The alarm is an unbounded-latency input prediction. The
first match completes before *any* scheduled moving read. -/

open TrackUniform (gate stepSize)
open Cycle.Board (base)

variable (m : Nat) (b : Bool) (i : Nat)

theorem timing :
    tick m b i=period m b*(TrackTriplet.first (word m b)+
      TrackTriplet.moment P (word m b) i+Cycle.pause (device m b) (3*i)) := by
  rw [tick,follows,date,TrackTriplet.moment,
    Nat.add_assoc (TrackTriplet.first (word m b)) (TrackTriplet.arm P (word m b) i).elapsed]

theorem interval :
    base P (word m b) i+140*stepSize P (word m b) i≤tick m b i ∧
    tick m b i≤base P (word m b) i+210*stepSize P (word m b) i := by
  rw [timing,period,Nat.mul_add,base,stepSize,Cycle.pause,Nat.pow_succ,
    ←Nat.mul_assoc (gate P (word m b)).P,←Nat.mul_assoc (gate P (word m b)).P]
  unfold Cycle.count
  split <;> omega

theorem magnitude : 55*scale m<stepSize P (word m b) i := by
  rw [stepSize,TrackUniform.period]
  apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  rw [TrackTriplet.ticks]
  apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have a := (TrackUniform.size (word m b)).1
  rw [size] at a
  exact Nat.lt_trans (by omega) (Nat.lt_two_pow_self (n:=(TrackUniform.pack (word m b)).length+1))

theorem earlier : due m+47<tick m b i := by
  have := alignment m
  have := large m
  have := magnitude m b i
  have := interval m b i
  unfold due
  unfold marker at *
  omega

theorem limits (j : Nat) :
    -(2:Int)*↑(period m b*2^j:Nat)-191≤(device m b).tap j ∧ (device m b).tap j≤599 := by
  let c := device m b
  have h : c.distance j≤seek m b (period m b*2^j) :=
    (Odometer.first_spec (c.delta j) (c.B j)).1
  have a : seek m b (period m b*2^j)≤2*(period m b*2^j)+790 :=
    (Odometer.first_spec ..).1
  change _≤(599:Int)-↑(c.distance j) ∧ (599:Int)-↑(c.distance j)≤599
  omega

theorem locate :
    (base P (word m b) i:Int)+135*stepSize P (word m b) i≤pin m b i ∧
    pin m b i≤(base P (word m b) i:Int)+211*stepSize P (word m b) i := by
  have a := limits m b (3*i+1)
  have g : period m b*2^(3*i+1)=stepSize P (word m b) i*2 := by
    rw [Nat.pow_succ,←Nat.mul_assoc];rfl
  rw [g] at a
  have := large m
  have := magnitude m b i
  have := interval m b i
  unfold pin
  omega

theorem ordered (j : Nat) (l : i<j) :
    tick m b i<tick m b j ∧ pin m b i<pin m b j := by
  have g : base P (word m b) i≤base P (word m b) j := Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.le_of_lt (TrackTriplet.increasing _ _ l)) _)
  have v : 8*stepSize P (word m b) i≤stepSize P (word m b) j := by
    rw [stepSize,stepSize,Nat.mul_left_comm 8]
    apply Nat.mul_le_mul_left
    rw [show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := magnitude m b i
  have := (interval m b i).2
  have := (interval m b j).1
  have := (locate m b i).2
  have := (locate m b j).1
  omega

end Rule30.TrackChime.Spindle
