import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconHalt

/-!
One interpreter and one coarse return gate, shared by all CM2 inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Beacon
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

open Rule30.DoubleRelay.Bobbin

def program := machine Universal.program
def input (z : Nat) := Spine.encode 13
  (state (m:=(Two.Quotient.layout Universal.alphabet Universal.interpreter).length)
    ⟨Universal.entry,z,0⟩)
def installed (z : Nat) := Dwell.source program (input z)
def alarm (x : Row) := seen x program.d (buckets 8561133000)

theorem sizes : program.d=634158 ∧ Dwell.charge program.d=405373619915712000 ∧
    Balanced.period 3 (Dwell.charge program.d)=220258945633962283776000 := by
  have a : program.d=634158 := by
    rw [program,size]
    change 882*Universal.size=634158
    rw [Universal.size_eq]
  rw [a]
  decide +kernel

theorem outside (z : Nat) :
    (∀k : Nat,installed z (407-↑k)=Flow.film (Trigger.bank 3 (Dwell.tape program)) 0 k) ∧
    (∀k : Nat,installed z (407-↑(220258945633962283776000+k : Nat))=installed z (407-↑k)) ∧
    (∀a>↑(12186+2932*Flow.length (405373619915712000*input z) : Nat),installed z a=false) := by
  rw [←sizes.2.1]
  refine ⟨Dwell.west program (input z),?_,Dwell.east program (input z)⟩
  intro k
  rw [installed,Dwell.west,Dwell.west,←sizes.2.2]
  exact Dwell.periodic program k

theorem fixed {E : Point → Bool} (a : Allows program.d E) (z : Nat) :
    seen (installed z) program.d E ↔
      Halts (Two.step Universal.program) (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  source (u:=Universal.program) a _

theorem anySchedule {E : Point → Bool} (a : Allows program.d E) (p : Two.CM.Table) (s : Two.CM.State) :
    seen (installed (Charged.instanceCode p s)) program.d E ↔ Two.CM.Terminates p s := by
  rw [fixed a,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

theorem detector (p : Two.CM.Table) (s : Two.CM.State) :
    alarm (installed (Charged.instanceCode p s)) ↔ Two.CM.Terminates p s :=
  anySchedule (coarse (by decide) (by rw [sizes.1];decide)) p s

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
