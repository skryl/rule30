import Rule30.SuccinctWestPairAlarm

/-! The two more western rays are free inputs. Over the entire
8,576-tick return both pass through unchanged, for each of the
four possible settings of the eastern pair. -/
namespace Rule30.Succinct.West.Wave.Pair
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

def extend (a b : Nat) := join 1 2 b (pulse a)
def carry (a b t : Nat) := evolve (extend a b) t % 4
def route (u v : Bool) (b : Nat) : Nat → Nat
  | 0 => b
  | k+1 => carry (code u v k) (route u v b k) 536

def register (b z : Bool) := b.toNat+2*z.toNat

theorem identity : ∀u v b z,route u v (register b z) 16=register b z := by
  decide +kernel

theorem intake : ∀u v b z,∀i : Fin 2,
    (carry (seed u v) (register b z) 245).testBit i.val=
      if i.val=1 then z else b ^^ (if z then u else !v) := by
  decide +kernel

end Rule30.Succinct.West.Wave.Pair
