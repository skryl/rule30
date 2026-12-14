import Rule30.Quad.CommandRelayLiterals

/-!
Each proposed numeral is verified from the preceding verified one.
The proofs of the actual row properties use the original formulas.
-/
namespace Rule30.Quad.Command.Relay
open Stream

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000

theorem checkpoint1 (p q : Bool) : a1 p q=w1 p q := by
  cases p <;> cases q <;> decide +kernel

theorem checkpoint2 (p q : Bool) : a2 p q=w2 p q := by
  rw [a2,checkpoint1]
  cases p <;> cases q <;> decide +kernel

theorem checkpoint3 (p q : Bool) : a3 p q=w3 p q := by
  rw [a3,checkpoint2]
  cases p <;> cases q <;> decide +kernel

theorem snapshot1 : changed1=e1 := by decide +kernel

theorem snapshot2 : changed2=e2 := by
  rw [changed2,snapshot1]
  decide +kernel

theorem snapshot3 : changed3=e3 := by
  rw [changed3,snapshot2]
  decide +kernel

end Rule30.Quad.Command.Relay
