import Rule30.TrackChimeShortCause

/-! On the nonerasing interpreter both probes lose their beat. Their
relative dates are the depths of two consecutive dyadic taps. -/
namespace Rule30.TrackChime.Short
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open DoubleRelay.Bobbin.Track hiding frame
open TrackUniform (gate retry)
set_option Elab.async false
set_option maxHeartbeats 1500000

def period (P w : Word) (i : Nat) := Pulse.Pair.span P w 1 i
def delayed (P w : Word) (i : Nat) := (-(clock P w).tap (slot i+1)-1).toNat
def offset (r : Nat) := 140*r
def visit (P w : Word) (i r : Nat) := start P w i+offset r*period P w i
def partner (P w : Word) (i r : Nat) := visit P w i r+35*period P w i
def duration (P w : Word) (i : Nat) (b : Bool) := if b then lag P w i else delayed P w i

theorem delayBound (P w : Word) (i : Nat) :
    lag P w i<delayed P w i ∧ delayed P w i≤2*period P w i+6 ∧
    (clock P w).tap (slot i+1)+↑(delayed P w i)= -1 := by
  have a := boundsAt P w i
  have b := (clock P w).decrease (slot i)
  have e := floor P w (slot i+1)
  rw [stepSize,Nat.pow_succ,←Nat.mul_assoc] at e
  have z : (gate P w).P*2^(slot i)=period P w i := rfl
  rw [z] at e
  unfold ray at a
  unfold delayed
  omega

theorem odd (c : Clock) (j k : Nat) (l : k%2=1) :
    Pulse.Signal c.x (c.P*2^j*k) (c.tap j) true := by
  have e := c.stride 0 j k
  rw [Clock.zero,decide_eq_true l,Nat.zero_add] at e
  rw [Nat.mul_assoc]
  constructor
  · exact e
  intro u d
  have f := c.periodic 0 j k u d
  rw [Clock.zero,Nat.zero_add] at f
  exact f

variable {P w : Word} {H : Prop}

theorem opening (h : Latch.Emitter P w H) (i : Nat) :
    start P w i=period P w i*(body (TrackTriplet.rest P w i)/2+72) := by
  let k := body (TrackTriplet.rest P w i)/2+72
  have z : TrackTriplet.first w+TrackTriplet.moment P w i+retry i=2^(3*i+1)*k := by
    rw [TrackUniform.stamp h,Nat.pow_succ,Nat.mul_assoc]
    have := twice (TrackTriplet.rest P w i)
    unfold k
    exact congrArg (Nat.mul (2^(3*i))) (by omega)
  rw [start,Pulse.dated,z,Nat.mul_assoc,period,Pulse.Pair.span,
    Nat.pow_add 2 (3*i+1) (12*1),Nat.mul_assoc (gate P w).P,
    Nat.mul_right_comm _ k]
  rfl

theorem residue4 (h : Latch.Emitter P w H) (i : Nat) :
    (body (TrackTriplet.rest P w i)/2+72)%4=2+(TrackTriplet.samples P w i).toNat := by
  have e : TrackTriplet.rest P w i≠[] := h.ongoing i
  rw [TrackTriplet.valid h]
  change _=2+((TrackTriplet.rest P w i).headD false).toNat
  cases z : TrackTriplet.rest P w i with
  | nil => exact False.elim (e z)
  | cons b w => cases b <;> simp [body,Bool.toNat] <;> omega

theorem front (P w : Word) (i k : Nat) (l : k%2=1) :
    Pulse.Signal (row P w) (period P w i*k) (ray P w i) true := by
  have f := odd (clock P w) (slot i) k l
  rw [show (clock P w).x=row P w from rfl,show (clock P w).P=(gate P w).P from rfl] at f
  exact f

theorem rear (P w : Word) (i k : Nat) (l : k%4=2) :
    Pulse.Signal (row P w) (period P w i*k) ((clock P w).tap (slot i+1)) true := by
  have f := odd (clock P w) (slot i+1) (k/2) (by omega)
  rw [show (clock P w).x=row P w from rfl,show (clock P w).P=(gate P w).P from rfl,
    Nat.pow_succ,←Nat.mul_assoc,Nat.mul_assoc _ 2,show 2*(k/2)=k by omega] at f
  exact f

end Rule30.TrackChime.Short
