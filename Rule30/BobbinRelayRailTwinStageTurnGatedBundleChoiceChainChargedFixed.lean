import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedFilm
import Rule30.DoubleRelayBobbinUniversal
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSignal

/-!
A single physical periodic program for the original 719-label interpreter.
The table-blind observer and the outer backgrounds are identical for all
two-counter programs and inputs. Its moving probes are still external.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

open Rule30.DoubleRelay.Bobbin

def interpreterRows := Two.Residue.compile Universal.program
def radix := interpreterRows.d
def budget := scale radix

def encoded (z : Nat) :=
  Two.Residue.encode (m:=(Two.Quotient.layout Universal.alphabet Universal.interpreter).length)
    ⟨Universal.entry,z,0⟩

def rowAt (z : Nat) := loaded interpreterRows budget (encoded z)
def reports (x : Row) := detects x budget radix

theorem dimensions : radix=4314 ∧ budget=55844732 ∧
    Tag.Return.period budget (2*radix)=21816705755327184 := by
  have a : radix=4314 := by
    change Universal.size*6=4314
    rw [Universal.size_eq]
  rw [budget,a];decide

theorem loads (z : Nat) : Live (rowAt z) interpreterRows budget (encoded z) := seed ..

theorem stockFixed (z k : Nat) :
    rowAt z (407-↑k)=Flow.film (stock interpreterRows budget) 0 k := west ..

theorem common (z : Nat) :
    (∀k,rowAt z (407-↑(21816705755327184+k : Nat))=rowAt z (407-↑k)) ∧
    (∀a>↑(12186+2932*Flow.length (factor budget*encoded z):Nat), rowAt z a=false) := by
  have h := exterior (spacious Universal.program) (encoded z)
  rw [←dimensions.2.2]
  exact h.2

theorem interpreter (z : Nat) :
    reports (rowAt z) ↔ Halts (Two.step Universal.program)
      (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  machine Universal.program _ (loads z)

def instanceCode (p : Two.CM.Table) (s : Two.CM.State) :=
  Universal.number (Two.CM.program p) (Two.CM.start p s)

theorem correct (p : Two.CM.Table) (s : Two.CM.State) :
    reports (rowAt (instanceCode p s)) ↔ Two.CM.Terminates p s := by
  rw [interpreter,instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
