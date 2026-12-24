import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateInput
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchFixed

/-!
A single fixed pair of causal readers for all compiled inputs. External local interaction remains essential to this proof.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

open Rule30.DoubleRelay.Bobbin

def install (z : Nat) := source Launch.program (Launch.input z)
def detect (x : Row) := event x Launch.program.d

theorem start (z : Nat) : Port (install z) Launch.program (Launch.input z) :=
  prepared (Launch.aligned Launch.width
    (Two.Quotient.layout Universal.alphabet Universal.interpreter).length z)

theorem supported : Supported Launch.program := Dwell.supported Launch.code

theorem numbers : Launch.program.d=4326 ∧
    load Launch.program.d=10885780530777600000 ∧
    Balanced.period 3 (period Launch.program.d)=5913400135746391142400000 ∧
    (out Launch.program.d true).1=4030127391233111616000000 := by
  rw [Launch.dimensions.1,out,Flash.wall,Spine.formula]
  decide +kernel

theorem outside (z : Nat) :
    (∀k : Nat,install z (407-↑k)=Flow.film (Trigger.bank 3 (tape Launch.program)) 0 k) ∧
    (∀k : Nat,install z (407-↑(5913400135746391142400000+k : Nat))=install z (407-↑k)) ∧
    (∀a>↑(12186+2932*Flow.length (load Launch.program.d*Launch.input z) : Nat),
      install z a=false) := by
  refine ⟨west _ _,?_,east _ _⟩
  intro k
  rw [install,west,west,←numbers.2.2.1]
  exact westPeriod ..

theorem fixed (z : Nat) : detect (install z) ↔
    Halts (Two.step Universal.program) (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  (exactEvent (start z) supported).trans
    ((Spine.faithful Launch.code _ (Launch.clean Launch.width)).trans
      (Launch.startup Universal.program Universal.entry z))

theorem detector (p : Two.CM.Table) (s : Two.CM.State) :
    detect (install (Charged.instanceCode p s)) ↔ Two.CM.Terminates p s := by
  rw [fixed,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
