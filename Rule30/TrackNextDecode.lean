import Rule30.TrackNextPhase

namespace Rule30.TrackNext
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)

theorem address (j : Nat) (b : Bool) (v : Word) :
    launch j (b::v)=3*2^j+2^(j+1)*(1+b.toNat+4*body v) := by
  rw [Queue.formula,Queue.body,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 3,
    ←Nat.mul_add]
  congr 1;omega

theorem delta (j : Nat) (b : Bool) (v : Word) :
    3*2^j<launch j (b::v) := by
  rw [address]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) (by omega))

/-- The current head is recoverable at *any* common time offset
from both the first reading of this contact and the current launch. -/
theorem decode (u : Word) (j t : Nat) (b : Bool) (v : Word) :
    (ray u (launch j (b::v)+t) j == ray u (3*2^j+t) j)=b := by
  rw [address,show 3*2^j+2^(j+1)*(1+b.toNat+4*body v)+t=
      3*2^j+t+2^(j+1)*(1+b.toNat+4*body v) by omega,shift]
  cases b
  · rw [Bool.toNat_false,decide_eq_true (by omega),Bool.xor_true]
    cases ray u (3*2^j+t) j <;> rfl
  rw [Bool.toNat_true,decide_eq_false (by omega),Bool.xor_false]
  exact beq_self_eq_true _

def read (u : Word) (a j : Nat) :=
  raw u a (depth u (j+1)) == raw u (3*2^j) (depth u (j+1))

theorem head (u : Word) (j : Nat) (b : Bool) (v : Word) :
    read u (launch j (b::v)) j=b := by
  rw [read,folded,folded,decode]

theorem earlier (u : Word) (j : Nat) (b : Bool) (v : Word) :
    3*2^j+delay (depth u (j+1))≤launch j (b::v) := by
  have f := TrackStripe.near u j
  have y := Nat.mul_le_mul_left (2^(j+1)) (show 1≤1+b.toNat+4*body v by omega)
  rw [Nat.mul_one,Nat.pow_succ] at y
  rw [address,Nat.pow_succ];unfold delay;omega

end Rule30.TrackNext
