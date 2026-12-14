import Rule30.Quad.CommandRelayCheckpoint
import Rule30.Quad.CommandReload

/-!
Packed tests for transfer 1. Each raw or archive substitution starts
from the ordinary input whose answer at this stage is zero.
-/
namespace Rule30.Quad.Command.Relay

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000

private theorem z0_0 : l0.Check (a0 false false) true true true := by decide +kernel
private theorem z0_1 : l0.Check (a0 true false) true true false := by decide +kernel
private theorem z0_2 : l0.Check (a0 false true) true true true := by decide +kernel
private theorem z0_3 : l0.Check (a0 true true) false false false := by decide +kernel

theorem ordinary0 (p q : Bool) :
    l0.Check (a0 p q) (Pair.nand p q) (Pair.nand p q) (!p) := by
  cases p <;> cases q
  · exact z0_0
  · exact z0_2
  · exact z0_1
  · exact z0_3

private theorem d0_1 : l0.Check (a0 true true) true false false := by decide +kernel
private theorem d0_2 : l0.Check (a0 true true) false true false := by decide +kernel
private theorem d0_3 : l0.Check (a0 true true) true true false := by decide +kernel

theorem edited0 (b d : Bool) : l0.Check (a0 true true) b d false := by
  cases b <;> cases d
  · exact z0_3
  · exact d0_2
  · exact d0_1
  · exact d0_3

end Rule30.Quad.Command.Relay
