import Rule30.Quad.CommandRelayBits0

/-!
Packed tests for transfer 2. Each raw or archive substitution starts
from the ordinary input whose answer at this stage is zero.
-/
namespace Rule30.Quad.Command.Relay

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000

private theorem z1_0 : l1.Check (w1 false false) true true true := by decide +kernel
private theorem z1_1 : l1.Check (w1 true false) false false false := by decide +kernel
private theorem z1_2 : l1.Check (w1 false true) true true true := by decide +kernel
private theorem z1_3 : l1.Check (w1 true true) true true false := by decide +kernel

theorem ordinary1 (p q : Bool) :
    l1.Check (a1 p q) (!p || q) (!p || q) (!p) := by
  rw [checkpoint1]
  cases p <;> cases q
  · exact z1_0
  · exact z1_2
  · exact z1_1
  · exact z1_3

private theorem d1_1 : l1.Check (w1 true false) true false false := by decide +kernel
private theorem d1_2 : l1.Check (w1 true false) false true false := by decide +kernel
private theorem d1_3 : l1.Check (w1 true false) true true false := by decide +kernel

theorem edited1 (b d : Bool) : l1.Check (a1 true false) b d false := by
  rw [checkpoint1]
  cases b <;> cases d
  · exact z1_1
  · exact d1_2
  · exact d1_1
  · exact d1_3

theorem shifted1 : l1.Check changed1 false false false := by
  rw [snapshot1]
  decide +kernel

end Rule30.Quad.Command.Relay
