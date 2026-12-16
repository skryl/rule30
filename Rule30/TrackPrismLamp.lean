import Rule30.TrackPrismSample

namespace Rule30.TrackPrism
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

theorem emptyLamp (u : Word) (j : Nat) : lamp u j (launch j [])=true := by
  rw [lamp,choose,Queue.vacant]
  cases v : sample u j (2*2^j)
  · rw [if_neg (by decide),show 2^j+5*2^j=2^j*(2+4*1) by omega,twice,v];rfl
  rw [if_pos rfl,show 2^j+7*2^j=2^(j+2)*2 by
    rw [Nat.pow_add,show (2:Nat)^2=4 by rfl];omega,multiple];rfl

theorem lowLamp (u : Word) (j : Nat) (v : Word) :
    lamp u j (launch j (false::v))=false := by
  rw [lamp,choose,Queue.formula,Queue.body,Bool.toNat_false]
  cases y : sample u j (2*2^j)
  · rw [if_neg (by decide),Nat.mul_comm 5,←Nat.mul_add,
      show 4+2*0+8*body v+1+5=2+4*(2+2*body v) by omega,
      twice,y,decide_eq_false (by omega)];rfl
  rw [if_pos rfl,Nat.mul_comm 7,←Nat.mul_add,
    show 4+2*0+8*body v+1+7=4*(3+2*body v) by omega,←Nat.mul_assoc,
    show 2^j*4=2^(j+2) by rw [Nat.pow_add],multiple,decide_eq_true (by omega)];rfl

theorem highLamp (u : Word) (j : Nat) (v : Word) :
    lamp u j (launch j (true::v))=false := by
  rw [lamp,choose,Queue.formula,Queue.body,Bool.toNat_true]
  cases y : sample u j (2*2^j)
  · rw [if_neg (by decide),Nat.mul_comm 5,←Nat.mul_add,
      show 4+2*1+8*body v+1+5=4*(3+2*body v) by omega,←Nat.mul_assoc,
      show 2^j*4=2^(j+2) by rw [Nat.pow_add],multiple,decide_eq_true (by omega)];rfl
  rw [if_pos rfl,Nat.mul_comm 7,←Nat.mul_add,
    show 4+2*1+8*body v+1+7=2+4*(3+2*body v) by omega,twice,y,
    decide_eq_true (by omega)];rfl

theorem calibrated (u : Word) (j : Nat) (v : Word) :
    lamp u j (launch j v)=true ↔ v=[] := by
  cases v with
  | nil => exact iff_of_true (emptyLamp ..) rfl
  | cons b v => cases b <;> simp [lowLamp,highLamp]

theorem single (u : Word) (j : Nat) (v : Word) :
    lamp u j (launch j v)=true ↔ OpenTo u (probe j (launch j v)) (depth u (j+2)) := by
  rw [calibrated,admits]

end Rule30.TrackPrism
