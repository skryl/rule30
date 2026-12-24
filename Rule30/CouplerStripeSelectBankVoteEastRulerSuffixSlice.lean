import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixClock

/-! After fixing the first mismatch at k, all remaining
bits of any phase code still enumerate every word. This holds
simultaneously at every later fixed offset in blocks. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)
open Block (Base Setup Phase Operation period atBlock Tracks)

def tail (f : Nat → Nat → Bool) (k u t i : Nat) := f (turn k t+u) (lift k i)

variable {f : Nat → Nat → Bool}

theorem lower (c : Changes f) (k u t : Nat) :
    AtWord f (turn k t+u) (k+1) (f (turn k 0+u)) := by
  intro i l
  rw [turn,turn,Nat.mul_zero,Nat.add_zero,Nat.add_right_comm,c.many _ _ l,Nat.add_zero]

theorem tail_code (c : Changes f) (k u : Nat) : Counter (tail f k u) := by
  apply counter
  intro t i
  rw [tail,offset,Nat.add_right_comm,c,tail]

theorem through {g : Nat → Nat → Bool} (c : Changes f) (d : Counter g) (k u : Nat) :
    Tracks (tail f k u) g ∧ Tracks g (tail f k u) :=
  ⟨Block.tracks (tail_code c k u) d,Block.tracks d (tail_code c k u)⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
