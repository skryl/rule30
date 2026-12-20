import Rule30.BobbinRelayRailTwinStageRaceStrideRead

/-!
All fifteen phases of the 713-ray periodic word reset the inverse carry.
After any number of ordinary ticks, a homogeneous suffix fixes a common
periodic exterior in the initial row, even with unknown cells to its east.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Lock

def bits (i : Nat) := if i%15=0 then minusBits else Repeat.manyBits (pulse.drop (i%15)) minusBits
def key (i : Nat) := pulse[i%15]?.getD cold
def phase (i : Nat) := Stage.periodic 713 (bits i).testBit

theorem shift (i : Nat) : phase (i+15)=phase i := by simp [phase,bits]

theorem sync (i : Fin 15) (q : Carry) :
    carry q (bits i.val).testBit 713=key i.val := by
  cases q <;> decide +revert +kernel

theorem span (i : Fin 15) :
    bits i.val % 2^713=Repeat.nextBits (key i.val) (bits (i.val+1)) % 2^713 := by
  decide +revert +kernel

end Lock
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
