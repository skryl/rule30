import Rule30.CompassQueueFlareForkScan

/-! Kernel checks for the two ordinary histories and all combinations
of the two switches, including the three forged negative histories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem row000 : Verified false false false := by unfold Verified;decide +kernel
private theorem row001 : Verified false false true := by unfold Verified;decide +kernel
private theorem row010 : Verified false true false := by unfold Verified;decide +kernel
private theorem row011 : Verified false true true := by unfold Verified;decide +kernel
private theorem row100 : Verified true false false := by unfold Verified;decide +kernel
private theorem row101 : Verified true false true := by unfold Verified;decide +kernel
private theorem row110 : Verified true true false := by unfold Verified;decide +kernel
private theorem row111 : Verified true true true := by unfold Verified;decide +kernel

theorem verified (b p q : Bool) : Verified b p q := by
  cases b <;> cases p <;> cases q
  exact row000
  exact row001
  exact row010
  exact row011
  exact row100
  exact row101
  exact row110
  exact row111

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
