import Rule30.LampStopCarrier29Meter

/-! Length-only zero padding aligns the clock. Cost is linear in the original length plus the selected weight. -/
namespace Rule30.LampStop.Carrier29.Meter
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def lift (m : Nat) : Nat → Nat
  | 0 => m
  | i+1 => let r := lift m i
           if 2^(i+1) ∣ 40+61*r then r else r+2^i

theorem lifted (m i : Nat) :
    m≤lift m i ∧ lift m i<m+2^i ∧ 2^i ∣ 40+61*lift m i := by
  induction i with
  | zero => simp [lift]
  | succ i ih =>
    obtain ⟨a,b,e⟩ := ih
    rw [lift]
    split
    · rename_i h
      exact ⟨a,by rw [Nat.pow_succ];omega,h⟩
    rename_i h
    obtain ⟨q,u⟩ := e
    have o : q=2*(q/2)+1 := by
      by_cases p : q%2=0
      · exact False.elim (h ⟨q/2,by rw [Nat.pow_succ,Nat.mul_assoc,←show q=2*(q/2) by omega,u]⟩)
      omega
    refine ⟨by omega,by rw [Nat.pow_succ];omega, q/2+31,?_⟩
    have r : 2^i*q=2^i*(2*(q/2))+2^i := by
      calc
        _=2^i*(2*(q/2)+1) := congrArg (fun k => 2^i*k) o
        _=_ := by rw [Nat.mul_add,Nat.mul_one]
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_add 2 (q/2),Nat.mul_add (2^i)]
    rw [Nat.mul_add 61,Nat.mul_comm 61 (2^i)]
    omega

def slots (i n : Nat) := 19+29*lift ((n+9)/29) i
def pad (i : Nat) (v : List Bool) := v ++ List.replicate (slots i v.length-v.length) false

theorem room (i n : Nat) : n≤slots i n ∧ slots i n<n+29*2^i := by
  have a := lifted ((n+9)/29) i
  unfold slots
  omega

theorem length (i : Nat) (v : List Bool) : (pad i v).length=slots i v.length := by
  rw [pad,List.length_append,List.length_replicate]
  have a := (room i v.length).1
  omega

theorem aligned (i : Nat) (v : List Bool) : offset (pad i v)%29=2 := by
  rw [offset,length,slots]
  omega

end Rule30.LampStop.Carrier29.Meter
