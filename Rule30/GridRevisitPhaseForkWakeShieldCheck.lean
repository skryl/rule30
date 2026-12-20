import Rule30.GridRevisitPhaseForkWakeShieldSlice

/-!
The alarm sits at a fixed site. On the 3,533-ray receiver it crosses
successively lower indices, starting 2,635 rays above the low edge
at the nominal date. Each possible extra delay subtracts 272 from
the index at the same point of the flight. Verify them together.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open LampStop.Borrow.Toggle (Probe.marker)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option exponentiation.threshold 4096

def cold (b : Nat) := 2^272*slab false (8+b)+Table.layer b
def inbound (d : Bool) := 2^272*seed d + Table.layer (10+lag d)
def outgoing (d : Bool) := 2^272*head d + Table.layer 0

set_option maxHeartbeats 160000000
set_option maxRecDepth 50000

theorem idleCheck : ∀b : Fin 68,free (cold b.val) 3506=true := by decide +kernel

theorem clockCheck (d : Bool) :
    Seven.check (272+room d) (outgoing d) (2438-lag d) (3533+(out d).width) (inbound d)
      0xffffffffffffffffffffffffffffffff (hide d)=true := by
  cases d <;> decide +kernel

theorem approachCheck (d : Bool) : scan 131 (2438-lag d) (2635-lag d)
    (3533+(out d).width) (inbound d) (hide d)=true := by
  cases d <;> decide +kernel

theorem exitCheck (d : Bool) :
    TagRelay.Sixteen.Ending.check (Table.size false d d) (Table.detail false d d) 229
      (272+room d) (outgoing d) 0xffffffffffffffff (Table.cert false d d)=true := by
  cases d <;> decide +kernel

theorem deliveryCheck (d : Bool) : scan 67 198 197 (272+room d)
    (outgoing d) (Table.cert false d d)=true := by
  cases d <;> decide +kernel

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
