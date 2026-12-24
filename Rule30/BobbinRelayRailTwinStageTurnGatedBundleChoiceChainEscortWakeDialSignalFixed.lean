import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalTag

/-!
The padded finite interpreter has 1438 slots and starts at an even argument on every input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Dial

namespace Signal
open Two.Ray (Table Label)

set_option maxHeartbeats 1200000
set_option maxRecDepth 1000

open Rule30.DoubleRelay.Bobbin

def program := machine Universal.program
def width := Spine.budget program.d
def input (z : Nat) := loaded Universal.program 13 ⟨Universal.entry,z,0⟩

theorem scaleAt : program.d=8628 ∧ width=4764312578 := by
  have a : program.d=8628 := by
    change (pad (Two.Quotient.layout Universal.alphabet Universal.interpreter).length+1)*6=8628
    have t := Universal.size_eq
    unfold Universal.size at t
    unfold pad
    omega
  rw [width,a]
  decide +kernel

theorem validProgram : Room program width ∧ Growing program ∧ 2≤width :=
  ⟨Spine.room (table Universal.program),Spine.growing (table Universal.program),
    Nat.le_add_left _ _⟩

theorem marked (z : Nat) : Tagged program (input z) :=
  tagged Universal.program (F:=13) (by unfold Spine.clean;decide) ⟨Universal.entry,z,0⟩

theorem even {m : Nat} (u : Table m) (c : Two.Ray.State m) (h : ¬Two.stopped u c) :
    loaded u 13 c%2=0 := by
  have e : loaded u 13 c%2≠1 := fun p => h ((encoded u 13 c).mp p)
  omega

theorem initial (z : Nat) : input z%2=0 :=
  even Universal.program ⟨Universal.entry,z,0⟩
    (Universal.active (m:=1) (fun _ => .halt) ⟨0,0,0⟩)

theorem interpreter (z : Nat) :
    Halts program.next program.done (input z) ↔
    Halts (Two.step Universal.program) (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  faithful Universal.program (F:=13) (by unfold Spine.clean;decide) ⟨Universal.entry,z,0⟩

end Signal

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
