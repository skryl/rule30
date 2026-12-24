import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellInput

/-!
The same five outgoing directions read the fixed 719-label interpreter on every input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open Rule30.DoubleRelay.Bobbin

def installed (z : Nat) := source Spine.program (Spine.entry z)
def alarm (x : Row) := seen x 4314

theorem sizes : Spine.program.d=4314 ∧ charge Spine.program.d=18759480768000 ∧
    Balanced.period 3 (charge Spine.program.d)=10192926356331264000 := by
  rw [Spine.dimensions.1]
  decide +kernel

theorem fitsProgram : Supported Spine.program := supported Universal.program

theorem outside (z : Nat) :
    (∀k : Nat,installed z (407-↑k)=Flow.film (Trigger.bank 3 (tape Spine.program)) 0 k) ∧
    (∀k : Nat,installed z (407-↑(10192926356331264000+k : Nat))=installed z (407-↑k)) ∧
    (∀a>↑(12186+2932*Flow.length (18759480768000*Spine.entry z) : Nat),installed z a=false) := by
  rw [←sizes.2.1]
  refine ⟨west Spine.program (Spine.entry z),?_,east Spine.program (Spine.entry z)⟩
  intro k
  rw [installed,west,west,←sizes.2.2]
  exact periodic Spine.program k

theorem fixed (z : Nat) : alarm (installed z) ↔
    Halts (Two.step Universal.program) (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ := by
  rw [alarm,←sizes.1]
  exact (event fitsProgram (prepared Spine.program (Spine.entry z)) (Flash.positive _)).trans
    (Spine.faithful Universal.program _ (show Spine.clean 13 by unfold Spine.clean;decide))

theorem detector (p : Two.CM.Table) (s : Two.CM.State) :
    alarm (installed (Charged.instanceCode p s)) ↔ Two.CM.Terminates p s := by
  rw [fixed,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
