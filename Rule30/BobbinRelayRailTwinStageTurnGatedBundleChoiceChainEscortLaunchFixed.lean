import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchEntry

/-!
A fixed 721-slot interpreter has one physical stationary command pin at every co-located launch. Its initial site and both exterior phases are independent of the encoded instance.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Launch

open Rule30.DoubleRelay.Bobbin

def code := prep Universal.program Universal.entry
def program := Spine.compile code
def width := Spine.budget program.d
def input (z : Nat) :=
  Spine.encode (factor width) (boot (Two.Quotient.layout Universal.alphabet Universal.interpreter).length z)
def installed (z : Nat) := home (Balanced.inputRow program width (input z))
def detects (x : Row) := Alarm width program.d x

theorem dimensions : program.d=4326 ∧ width=1197713666 ∧
    Balanced.period width program.d=938418018641013456 := by
  have a : program.d=4326 := by
    change (((Two.Quotient.layout Universal.alphabet Universal.interpreter).length+2)+1)*6=4326
    have e := Universal.size_eq
    unfold Universal.size at e
    omega
  rw [width,a]
  decide +kernel

theorem supports : Room program width ∧ Growing program ∧ 2≤width ∧ 2≤program.d ∧ Tall program :=
  ⟨Spine.room code,Spine.growing code,Nat.le_add_left _ _,by rw [dimensions.1];decide,
    supported code⟩

theorem live (z : Nat) : Live (installed z) program width (input z) :=
  initialState Universal.program Universal.entry z

theorem outside (z : Nat) :
    (∀k : Nat,installed z (9109-↑k)=Flow.film (bank program width) 0 k) ∧
    (∀k : Nat,installed z (9109-↑(938418018641013456+k : Nat))=installed z (9109-↑k)) ∧
    (∀a>↑(20888+2932*Flow.length (input z) : Nat),installed z a=false) := by
  have y : ∀k : Nat,installed z (9109-↑k)=Flow.film (bank program width) 0 k := by
    intro k
    rw [installed,home,Flow.Relay.move,Flow.view,Rule30.run,Int.natCast_zero,Int.add_zero,
      show (9109:Int)-↑k-↑(8702:Nat)=407-↑k by omega]
    exact Balanced.west ..
  refine ⟨y,?_,?_⟩
  · intro k
    rw [y,y,←dimensions.2.2]
    exact Balanced.periodic supports.1 _
  intro a l
  rw [installed,home,Flow.Relay.move,Flow.view,Rule30.run,Int.natCast_zero,Int.add_zero]
  exact Balanced.east program width (input z) _ (by omega)

theorem fixed (z : Nat) : detects (installed z) ↔
    Halts (Two.step Universal.program) (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  (equivalent supports.1 supports.2.1 supports.2.2.1 supports.2.2.2.1 (live z)).trans
    ((Spine.faithful code _ (clean width)).trans (startup Universal.program Universal.entry z))

theorem correct (p : Two.CM.Table) (s : Two.CM.State) :
    detects (installed (Charged.instanceCode p s)) ↔ Two.CM.Terminates p s := by
  rw [fixed,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
