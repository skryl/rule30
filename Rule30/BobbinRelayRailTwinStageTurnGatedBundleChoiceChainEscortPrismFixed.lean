import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismPadding

/-!
One pair of finite-control sensors and fixed exteriors for the complete source interpreter.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

open Rule30.DoubleRelay.Bobbin

def width := (Two.Quotient.layout Universal.alphabet Universal.interpreter).length
theorem fits : width<12343 := by
  change Universal.size≤12343
  rw [Universal.size_eq]
  decide

def code := enlarged fits Universal.program
def program := Beacon.machine code
def input (z : Nat) := argument (lifted fits ⟨Universal.entry,z,0⟩)
def installed (z : Nat) := loaded program (input z)
def alarm (x : Row) := stops x 10886526 startState

theorem sizes : program.d=10886526 ∧ Dwell.charge program.d=119464579935465408000 ∧
    Balanced.period 3 (Dwell.charge program.d)=64910840578775258505984000 ∧
    1000000000*Dwell.base program.d=2844395021644848000000000000 := by
  rw [program,Beacon.size]
  decide +kernel

theorem outside (z : Nat) :
    (∀k : Nat,installed z (407-↑k)=Flow.film (Trigger.bank 3 (Dwell.tape program)) 0 k) ∧
    (∀k : Nat,installed z (407-↑(64910840578775258505984000+k : Nat))=installed z (407-↑k)) ∧
    (∀a>↑(12186+2932*Flow.length (119464579935465408000*input z) : Nat),installed z a=false) := by
  rw [←sizes.2.1]
  refine ⟨west program (input z),?_,east program (input z)⟩
  intro k
  rw [installed,west,west,←sizes.2.2.1]
  exact Dwell.periodic program k

theorem fixed (z : Nat) : alarm (installed z) ↔
    Halts (Two.step Universal.program) (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ := by
  have p : 12343 ∣ program.d := by rw [sizes.1];decide
  rw [alarm,←sizes.1]
  exact (source (u:=code) p (lifted fits ⟨Universal.entry,z,0⟩)).trans
    (enlargedCorrect fits Universal.program ⟨Universal.entry,z,0⟩)

theorem detector (p : Two.CM.Table) (s : Two.CM.State) :
    alarm (installed (Charged.instanceCode p s)) ↔ Two.CM.Terminates p s := by
  rw [fixed,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
