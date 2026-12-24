import Rule30.CouplerStripeSwitchPins

/-! Exactly 350 steps of the ordinary light cone, checked by
kernel reduction for all 64 choices. East of the selected gate
the initial row is arbitrary. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 5000000
open Carrier (ray)
variable {m : Input} {x : Row}

def sample (m : Input) :=
  (Carrier.evolve (packed m >>> (49-m.gate)) 350).testBit 0

theorem reached (h : m.Ready x) : sample m=ray x 350 m.gate := by
  apply Carrier.evolve_sound
  intro i l
  have b := m.bounds
  rw [Nat.testBit_shiftRight,packedAt _ _ (by omega),h _ (by omega)]
  congr 1
  omega

theorem result (m : Input) : sample m=m.stored := by
  cases m
  decide +revert +kernel

theorem loads (h : m.Ready x) : ray x 350 m.gate=m.stored :=
  (reached h).symm.trans (result m)

end Rule30.WriteChain.Switch
