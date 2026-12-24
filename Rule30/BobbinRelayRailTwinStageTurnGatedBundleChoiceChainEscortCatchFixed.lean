import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchLocal

/-!
One fixed two-counter interpreter. The only alarm test at the initial point and every co-located return is a high at that point itself.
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

namespace Catch
open Flow.Paths (join)

open Rule30.DoubleRelay.Bobbin

def program := Wake.Dial.Signal.program
def width := Wake.Dial.Signal.width
def input := Wake.Dial.Signal.input
def installed (z : Nat) := shore (Spine.rowAt program width (input z)) width
def detects (x : Row) := Alarm width program.d x

theorem admissible : Room program width ∧ Growing program ∧ Halves program ∧ 2≤width :=
  ⟨Wake.Dial.Signal.validProgram.1,Wake.Dial.Signal.validProgram.2.1,paired Universal.program,
    Wake.Dial.Signal.validProgram.2.2⟩

theorem initial (z : Nat) : Live (installed z) program width (input z) :=
  start admissible.1 admissible.2.1 (Balanced.loadedRow ..)
    (origin Universal.program ⟨Universal.entry,z,0⟩)
    (Wake.Dial.Signal.marked z) (Wake.Dial.Signal.initial z)

theorem outside (z : Nat) :
    let i := program.d*input z
    let s : Int := ↑(mark width)
    (∀k : Nat,installed z (407+s-↑k)=Flow.film (bank program width) 0 k) ∧
    (∀k : Nat,Flow.film (bank program width) 0 (7445042847775170144+k)=
      Flow.film (bank program width) 0 k) ∧
    (∀a>↑(12186+2932*Flow.length i : Nat)+s,installed z a=false) := by
  dsimp only
  constructor
  · intro k
    rw [installed,shore,Flow.Relay.move,Flow.view,Rule30.run,Int.natCast_zero,Int.add_zero,
      show (407:Int)+↑(mark width)-↑k-↑(mark width)=407-↑k by omega]
    exact Balanced.west ..
  constructor
  · intro k
    rw [←Wake.Dial.Signal.period]
    exact Balanced.periodic admissible.1 _
  intro a t
  rw [installed,shore,Flow.Relay.move,Flow.view,Rule30.run,Int.natCast_zero,Int.add_zero]
  exact Balanced.east program width (program.d*input z) _ (by omega)

theorem fixed (z : Nat) : detects (installed z) ↔
    Halts (Two.step Universal.program) (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  (equivalent admissible.1 admissible.2.1 admissible.2.2.1 admissible.2.2.2 (initial z)).trans
    (Wake.Dial.Signal.interpreter z)

theorem correct (p : Two.CM.Table) (s : Two.CM.State) :
    detects (installed (Charged.instanceCode p s)) ↔ Two.CM.Terminates p s := by
  rw [fixed,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
