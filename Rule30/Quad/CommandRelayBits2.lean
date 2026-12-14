import Rule30.Quad.CommandRelayBits1

/-!
Packed tests for transfer 3. Each raw or archive substitution starts
from the ordinary input whose answer at this stage is zero.
-/
namespace Rule30.Quad.Command.Relay

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000

private theorem z2_0 : l2.Check (w2 false false) true true true := by decide +kernel
private theorem z2_1 : l2.Check (w2 true false) true true true := by decide +kernel
private theorem z2_2 : l2.Check (w2 false true) true true false := by decide +kernel
private theorem z2_3 : l2.Check (w2 true true) false false false := by decide +kernel

theorem ordinary2 (p q : Bool) :
    l2.Check (a2 p q) (Pair.nand p q) (Pair.nand p q) (!q) := by
  rw [checkpoint2]
  cases p <;> cases q
  · exact z2_0
  · exact z2_2
  · exact z2_1
  · exact z2_3

private theorem d2_1 : l2.Check (w2 true true) true false false := by decide +kernel
private theorem d2_2 : l2.Check (w2 true true) false true false := by decide +kernel
private theorem d2_3 : l2.Check (w2 true true) true true false := by decide +kernel

theorem edited2 (b d : Bool) : l2.Check (a2 true true) b d false := by
  rw [checkpoint2]
  cases b <;> cases d
  · exact z2_3
  · exact d2_2
  · exact d2_1
  · exact d2_3

theorem shifted2 : l2.Check changed2 true true false := by
  rw [snapshot2]
  decide +kernel

end Rule30.Quad.Command.Relay
