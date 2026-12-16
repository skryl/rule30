import Rule30.TrackPrismSensors

namespace Rule30.TrackPrism
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open TrackNext (site ray folded shift)

def sample (u : Word) (j a : Nat) := raw u a (depth u (j+2))

def choose (u : Word) (j : Nat) := if sample u j (2*2^j) then 7 else 5

def lamp (u : Word) (j A : Nat) := sample u j (A+choose u j*2^j)

theorem zeroSample (u : Word) (j : Nat) : sample u j 0=true := by
  simp only [sample,raw,Nat.zero_add,origin,Int.natCast_zero,Int.add_zero]
  exact TrackStripe.high u _

theorem quarter (u : Word) (j a m : Nat) :
    sample u j (a+2^(j+2)*m)=(sample u j a ^^ decide (m%2=1)) := by
  unfold sample
  rw [folded,folded,Nat.add_right_comm a,shift]

theorem multiple (u : Word) (j m : Nat) :
    sample u j (2^(j+2)*m)= !decide (m%2=1) := by
  have w := quarter u j 0 m
  rw [Nat.zero_add,zeroSample,Bool.true_xor] at w;exact w

theorem twice (u : Word) (j m : Nat) :
    sample u j (2^j*(2+4*m))=(sample u j (2*2^j) ^^ decide (m%2=1)) := by
  rw [show 2^j*(2+4*m)=2*2^j+2^(j+2)*m by
    rw [Nat.pow_add,show (2:Nat)^2=4 by rfl,Nat.mul_assoc,Nat.mul_add,Nat.mul_comm (2^j) 2],
    quarter]

theorem direct (u : Word) (j : Nat) (v : Word) :
    raw u (launch j v+2^j) (depth u (j+1))=bit v := by
  cases v with
  | cons b v => exact (TrackStripe.dual (u:=u) (j:=j) (b:=b) (v:=v) rfl).1.literal
  | nil =>
    rw [Queue.vacant,Queue.repeated]
    have y := TrackNext.shift u (delay (depth u (j+1))) j 1
    have q := TrackStripe.high u (depth u (j+1))
    rw [Nat.mul_one,decide_eq_true (by decide),Bool.xor_true] at y
    rw [folded,Nat.add_comm,y,TrackNext.ray,TrackNext.site,q];rfl

end Rule30.TrackPrism
