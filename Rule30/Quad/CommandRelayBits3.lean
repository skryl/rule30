import Rule30.Quad.CommandRelayBits2

/-!
Packed tests for transfer 4. Each raw or archive substitution starts
from the ordinary input whose answer at this stage is zero.
-/
namespace Rule30.Quad.Command.Relay

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000

private theorem z3_0 : l3.Check (w3 false false) true true true := by decide +kernel
private theorem z3_1 : l3.Check (w3 true false) true true true := by decide +kernel
private theorem z3_2 : l3.Check (w3 false true) false false false := by decide +kernel
private theorem z3_3 : l3.Check (w3 true true) true true false := by decide +kernel

theorem ordinary3 (p q : Bool) :
    l3.Check (a3 p q) (!q || p) (!q || p) (!q) := by
  rw [checkpoint3]
  cases p <;> cases q
  · exact z3_0
  · exact z3_2
  · exact z3_1
  · exact z3_3

private theorem d3_1 : l3.Check (w3 false true) true false false := by decide +kernel
private theorem d3_2 : l3.Check (w3 false true) false true false := by decide +kernel
private theorem d3_3 : l3.Check (w3 false true) true true false := by decide +kernel

theorem edited3 (b d : Bool) : l3.Check (a3 false true) b d false := by
  rw [checkpoint3]
  cases b <;> cases d
  · exact z3_2
  · exact d3_2
  · exact d3_1
  · exact d3_3

theorem shifted3 : l3.Check changed3 false false false := by
  rw [snapshot3]
  decide +kernel

end Rule30.Quad.Command.Relay
