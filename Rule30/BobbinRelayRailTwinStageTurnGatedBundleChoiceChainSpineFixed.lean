import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineRoom

/-!
The fixed interpreter, the same exterior on every run, and an exact
alarm using a single moving reader and one fixed line as a reference.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Spine
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)

open Rule30.DoubleRelay.Bobbin
variable {m : Nat}

theorem machine (u : Two.Ray.Table m) (c : Two.Ray.State m) :
    let M := compile u
    let fixedWidth := budget M.d
    Ends (rowAt M fixedWidth (encode 13 c)) fixedWidth M.d (0,0) ↔ Halts (Two.step u) (Two.stopped u) c :=
  (execute (room u) (growing u) (by rw [budget];omega) _).trans
    (faithful u c (show clean 13 by unfold clean;decide))

def program := compile Universal.program
def fixedWidth := budget program.d
def entry (z : Nat) :=
  encode 13 (m:=(Two.Quotient.layout Universal.alphabet Universal.interpreter).length)
    ⟨Universal.entry,z,0⟩
def installed (z : Nat) := rowAt program fixedWidth (entry z)
def detects (x : Row) := Ends x fixedWidth program.d (0,0)

theorem dimensions : program.d=4314 ∧ fixedWidth=1191078146 ∧
    Balanced.period fixedWidth program.d=930630357143897904 := by
  have h : program.d=4314 := by
    change Universal.size*6=4314
    rw [Universal.size_eq]
  rw [fixedWidth,h];decide

theorem exterior (z : Nat) :
    (∀k : Nat,installed z (407-↑k)=Flow.film (bank program fixedWidth) 0 k) ∧
    (∀k : Nat,installed z (407-↑(930630357143897904+k : Nat))=installed z (407-↑k)) ∧
    (∀a>↑(12186+2932*Flow.length (program.d*entry z):Nat), installed z a=false) := by
  have h := Balanced.exterior (room Universal.program) (program.d*entry z)
  rw [←dimensions.2.2]
  exact ⟨fun _ => Balanced.west ..,h.2⟩

theorem interpreter (z : Nat) :
    detects (installed z) ↔ Halts (Two.step Universal.program)
      (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  machine Universal.program _

theorem correct (p : Two.CM.Table) (s : Two.CM.State) :
    detects (installed (Charged.instanceCode p s)) ↔ Two.CM.Terminates p s := by
  rw [interpreter,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
