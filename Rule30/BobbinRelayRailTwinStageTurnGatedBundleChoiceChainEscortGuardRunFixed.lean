import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunInput

/-!
On the fixed interpreter the first physical pair different from 11 on each outgoing scan controls the halt decision. The fixed line is still required for each nonterminal return.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open Rule30.DoubleRelay.Bobbin

def front (z : Nat) := units Launch.program.d*Trigger.input z
def installed (z : Nat) := Trigger.home (row Launch.program (front z))

theorem sizes : Launch.program.d=4326 ∧ units Launch.program.d=37437206 ∧
    Balanced.period (Trigger.width Launch.program.d) (2*Launch.program.d)=7794424976375263140349344 := by
  rw [Launch.dimensions.1]
  decide +kernel

theorem supports : Trigger.Supports Launch.program ∧ Fast Launch.program :=
  ⟨Trigger.supports.1,fast Launch.code⟩

theorem live (z : Nat) : Live (installed z) Launch.program (Trigger.input z) :=
  initial (Launch.large _ _ z) (Launch.aligned _ _ z)

theorem active (z : Nat) : ¬Launch.program.done (Trigger.input z) := by
  rw [Launch.program,Trigger.input,Spine.test]
  simp [Launch.code,Launch.prep,Launch.boot,Two.stopped]

theorem outside (z : Nat) :
    (∀k : Nat,installed z (24021-↑k)=
      Flow.film (Trigger.bank (Trigger.width Launch.program.d) (cards Launch.program 0)) 0 k) ∧
    (∀k : Nat,installed z (24021-↑(7794424976375263140349344+k : Nat))=installed z (24021-↑k)) ∧
    (∀a>↑(35800+2932*Flow.length (front z) : Nat),installed z a=false) := by
  refine ⟨west Launch.program (front z),?_,east Launch.program (front z)⟩
  intro k
  rw [installed,west,west,←sizes.2.2]
  exact periodic supports.1 k

theorem fixed (z : Nat) : seen (installed z) Launch.program.d ↔
    Halts (Two.step Universal.program) (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  (event supports.1 supports.2 (live z) (active z)).trans
    ((Spine.faithful Launch.code _ (Launch.clean _)).trans (Launch.startup Universal.program Universal.entry z))

theorem detector (p : Two.CM.Table) (s : Two.CM.State) :
    seen (installed (Charged.instanceCode p s)) Launch.program.d ↔ Two.CM.Terminates p s := by
  rw [fixed,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
