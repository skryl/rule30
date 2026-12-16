import Rule30.ForwardLoomBraidRelay

/-! Along the last Relay read the two cells immediately east of the
moving cut are independent of the stored bit and the free continuation.
The next pin is fixed by the previous reset. -/

namespace Rule30.CanalClimb.Relay
open ForwardLoom.Braid ForwardLoom.Braid.Relay
open Rule30.Plan.Packed (pack pack_lt pack_bit join)
open Packet (Has evolve)

def pairCell (m : Mode) (b d : Bool) (e t a : Nat) :=
  (evolve (join 1 23 (readGate m).bits (join 1 15 (stored d b) e)) t).testBit (8+a)

set_option maxHeartbeats 60000000
set_option maxRecDepth 20000

theorem guardTable (m : Mode) : ∀ b d : Bool, ∀ e : Fin 16, ∀ t : Fin 17, ∀ a : Fin 2,
    pairCell m b d e t a = pairCell m b false 0 t a := by
  cases m <;> decide +kernel

end Rule30.CanalClimb.Relay
