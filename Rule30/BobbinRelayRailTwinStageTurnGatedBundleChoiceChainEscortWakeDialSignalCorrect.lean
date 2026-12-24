import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalLamp

/-!
Every encoded two-counter instance uses the same exterior, ray and phase. Genuine clock turns require a previous paired-probe visit to their origin.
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

open Rule30.DoubleRelay.Bobbin

def installed (z : Nat) := normalized program width (input z)
def lead (z : Nat) := distance width program.d (input z)
def doneAt (x : Row) (s : Nat) := Tells x width program.d s

theorem period : Balanced.period width program.d=7445042847775170144 := by
  rw [scaleAt.1,scaleAt.2]
  decide +kernel

theorem outsideFixed (z : Nat) :
    (∀k : Nat,installed z (407-↑(lead z+k : Nat))=Flow.film (bank program width) 0 (lead z+k)) ∧
    (∀k : Nat,Flow.film (bank program width) 0 (7445042847775170144+k)=
      Flow.film (bank program width) 0 k) ∧ (∀a>12186,installed z a=false) := by
  have y := outside validProgram.1 (input z)
  refine ⟨y.1,?_,y.2⟩
  intro k
  rw [←period]
  exact Balanced.periodic validProgram.1 _

theorem current {z k : Nat} {p b : Point}
    (r : Resets (installed z) width program.d (lead z) k p b) :
    signal (installed z) b.1=false ↔ program.done (iterateSource program.next (input z) k) :=
  pin validProgram.1 validProgram.2.1 validProgram.2.2 (sync z) (by rw [scaleAt.1]) r

theorem fixed (z : Nat) : doneAt (installed z) (lead z) ↔
    Halts (Two.step Universal.program) (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  (criterion validProgram.1 validProgram.2.1 validProgram.2.2 (sync z)
    (by rw [scaleAt.1])).trans (interpreter z)

theorem correct (p : Two.CM.Table) (s : Two.CM.State) :
    let z := Charged.instanceCode p s
    doneAt (installed z) (lead z) ↔ Two.CM.Terminates p s := by
  dsimp only
  rw [fixed,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

theorem periodicOnly (z t : Nat) : signal (installed z) t=fourth (7+t) :=
  independent validProgram.1 (sync z) (by rw [scaleAt.1]) t

theorem falsePositives (z n : Nat) : ∃t>n,signal (installed z) t=false :=
  stray validProgram.1 (sync z) (by rw [scaleAt.1]) n

end Signal

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
