import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedCounter

/-!
One periodic western program and one observer for all two-counter
instances through the fixed 719-label source interpreter.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 2200
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Rule30.DoubleRelay.Bobbin

def rowAt (z : Nat) := inputRow Charged.interpreterRows Charged.budget (Charged.encoded z)
def reports (x : Row) := detects x Charged.budget Charged.radix

theorem dimensions : Charged.radix=4314 ∧ Charged.budget=55844732 ∧
    period Charged.budget Charged.radix=43633411510654368 := by
  refine ⟨Charged.dimensions.1,Charged.dimensions.2.1,?_⟩
  rw [Charged.dimensions.2.1,Charged.dimensions.1]
  decide

theorem loads (z : Nat) : Active (rowAt z) Charged.interpreterRows Charged.budget (Charged.encoded z) :=
  loadedRow Charged.interpreterRows Charged.budget (Charged.encoded z)

theorem stockFixed (z k : Nat) :
    rowAt z (407-↑k)=Flow.film (bank Charged.interpreterRows Charged.budget) 0 k :=
  west Charged.interpreterRows Charged.budget (Charged.encoded z) k

theorem common (z : Nat) :
    (∀k,rowAt z (407-↑(43633411510654368+k : Nat))=rowAt z (407-↑k)) ∧
    (∀a>↑(12186+2932*Flow.length (Charged.encoded z):Nat), rowAt z a=false) := by
  have h := exterior (spacious Universal.program) (Charged.encoded z)
  rw [←dimensions.2.2]
  exact h.2

theorem interpreter (z : Nat) :
    reports (rowAt z) ↔ Halts (Two.step Universal.program)
      (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  machine Universal.program _ (loads z)

theorem correct (p : Two.CM.Table) (s : Two.CM.State) :
    reports (rowAt (Charged.instanceCode p s)) ↔ Two.CM.Terminates p s := by
  rw [interpreter,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
