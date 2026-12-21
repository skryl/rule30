import Rule30.BobbinLogicTailPrimeEpochStreamTiles

/-!
A packed calculation of independent bounded western prefixes. Each shift
is masked at the boundary between adjacent lanes. Thus no bit from one
lane can affect what happens in another.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {m n i j k z : Nat}

def bars (m n k : Nat) := tiles m n ((2^(m-k)-1) <<< k)
def move (m n k z : Nat) := (z <<< k) &&& bars m n k

theorem moved (hi : i<n) (hj : j<m) (hk : k≤m) (z : Nat) :
    (move m n k z).testBit (m*i+j) =
    (decide (j≥k) && z.testBit (m*i+(j-k))) := by
  have h : (2^(m-k)-1) <<< k < 2^m := by
    rw [Nat.shiftLeft_eq]
    have p := Nat.mul_lt_mul_of_pos_right
      (Nat.sub_lt (Nat.pow_pos (by decide) : 0<2^(m-k)) (by decide : 0<1))
      (Nat.pow_pos (by decide) : 0<2^k)
    rwa [←Nat.pow_add,Nat.sub_add_cancel hk] at p
  rw [move,bars,Nat.testBit_and,tiled h hi hj,Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases l : j≥k
  · simp [l,show j-k<m-k by omega,show m*i+j≥k by omega,
      show m*i+j-k=m*i+(j-k) by omega]
  simp [l]

def stageBit (m n : Nat) (q : Carry) (z : Nat) :=
  z ^^^ (move m n 1 z ||| move m n 2 z ||| tiles m n (Repeat.border q))

def batch (m n : Nat) : Trace → Nat → Nat
  | [],z => z
  | q::t,z => stageBit m n q (batch m n t z)

def take (m i z : Nat) : Tape := fun j => z.testBit (m*i+j)

theorem stageBit_ok (hm : 2≤m) (hi : i<n) (q : Carry) (z : Nat) :
    Same m (take m i (stageBit m n q z)) (fill q (take m i z)) := by
  have h : Repeat.border q<2^m :=
    Nat.lt_of_lt_of_le (by cases q <;> decide : Repeat.border q<2^2)
      (Nat.pow_le_pow_right (by decide) hm)
  have e : take m i z=(z >>> (m*i)).testBit := by
    funext j
    rw [take,Nat.testBit_shiftRight]
  intro j l
  rw [e,Repeat.next_ok,Repeat.nextBits,take,stageBit,Nat.testBit_xor,
    Nat.testBit_or,Nat.testBit_or,moved hi l (by omega : 1≤m),moved hi l hm,tiled h hi l]
  simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]

theorem batch_ok (hm : 2≤m) (hi : i<n) (t : Trace) (z : Nat) :
    Same m (take m i (batch m n t z)) (fillTrace t (take m i z)) := by
  induction t with
  | nil => exact fun _ _ => rfl
  | cons q t ih =>
    intro j l
    rw [batch,stageBit_ok hm hi q _ _ l,fillTrace]
    exact fillLocalMany ih [q] _ l

end Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
