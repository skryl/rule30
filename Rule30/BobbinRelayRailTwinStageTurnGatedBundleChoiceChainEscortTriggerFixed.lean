import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerInput

/-!
One unambiguous raw activation for every genuine meeting of the fixed interpreter. External co-location is part of the termination criterion.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open Rule30.DoubleRelay.Bobbin

def input (z : Nat) :=
  Spine.encode (Launch.factor (width Launch.program.d))
    (Launch.boot (Two.Quotient.layout Universal.alphabet Universal.interpreter).length z)

def installed (z : Nat) := home (row Launch.program (input z))

theorem sizes : Launch.program.d=4326 ∧ width Launch.program.d=4974056938045442 ∧
    Balanced.period (width Launch.program.d) Launch.program.d=3897212488187631570174672 := by
  rw [Launch.dimensions.1]
  decide +kernel

theorem supports : Supports Launch.program ∧ Growing Launch.program ∧ 2≤Launch.program.d ∧ Launch.Tall Launch.program :=
  ⟨supported Launch.code,Launch.supports.2.1,Launch.supports.2.2.2.1,Launch.supports.2.2.2.2⟩

theorem live (z : Nat) : Live (installed z) Launch.program (input z) :=
  initial (Launch.large _ _ z) (Launch.aligned _ _ z)

theorem outside (z : Nat) :
    (∀k : Nat,installed z (24021-↑k)=Flow.film (bank (width Launch.program.d) (page Launch.program 0)) 0 k) ∧
    (∀k : Nat,installed z (24021-↑(3897212488187631570174672+k : Nat))=installed z (24021-↑k)) ∧
    (∀a>↑(35800+2932*Flow.length (input z) : Nat),installed z a=false) := by
  refine ⟨west Launch.program (input z),?_,east Launch.program (input z)⟩
  intro k
  rw [installed,west,west,←sizes.2.2]
  exact periodic supports.1 k

theorem fixed (z : Nat) : seen (installed z) Launch.program.d ↔
    Halts (Two.step Universal.program) (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  (event supports.1 supports.2.1 supports.2.2.1 (live z)).trans
    ((Spine.faithful Launch.code _ (Launch.clean _)).trans (Launch.startup Universal.program Universal.entry z))

theorem detector (p : Two.CM.Table) (s : Two.CM.State) :
    seen (installed (Charged.instanceCode p s)) Launch.program.d ↔ Two.CM.Terminates p s := by
  rw [fixed,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

theorem sole (z k : Nat) (p : Point) (r : Meet (installed z) Launch.program.d k p) :
    ∃j,15*j+2≤width Launch.program.d ∧
      ∀t,15*t+2≤width Launch.program.d →
        (Rule30.run (installed z) (p.1+326940*t) (Launch.site p)=true ↔ t=j) :=
  uniqueBit supports.1 supports.2.1 supports.2.2.1 (live z) r

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
