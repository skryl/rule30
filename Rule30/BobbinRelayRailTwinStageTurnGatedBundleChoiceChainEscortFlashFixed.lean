import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashInput

/-!
The single fixed bit reader over the unpadded 719-label interpreter recognizes CM2 termination.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Flash
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open Rule30.DoubleRelay.Bobbin

def installed (z : Nat) := source Spine.program (Spine.entry z)
def alarm (x : Row) := seen x 4314

theorem sizes : Spine.program.d=4314 ∧ charge Spine.program.d=232956 ∧
    Balanced.period 3 (charge Spine.program.d)=126576176688 := by
  rw [Spine.dimensions.1]
  decide +kernel

theorem fitsProgram : Small Spine.program ∧ Fast Spine.program := by
  refine ⟨⟨Trigger.supported Universal.program,?_⟩,scaled Universal.program⟩
  rw [sizes.1]
  decide +kernel

theorem positive {m : Nat} (c : Two.Ray.State m) : 0<Spine.encode 13 c := by
  have t : 0<Two.Prime.pack c.x c.y :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have e : 0<(m+1)*(13*Two.Prime.pack c.x c.y-12) :=
    Nat.mul_pos (by omega) (by omega)
  rw [Spine.encode,Two.Residue.write,Spine.value]
  omega

theorem outside (z : Nat) :
    (∀k : Nat,installed z (407-↑k)=Flow.film (Trigger.bank 3 (tape Spine.program)) 0 k) ∧
    (∀k : Nat,installed z (407-↑(126576176688+k : Nat))=installed z (407-↑k)) ∧
    (∀a>↑(12186+2932*Flow.length (232956*Spine.entry z) : Nat),installed z a=false) := by
  rw [←sizes.2.1]
  refine ⟨west Spine.program (Spine.entry z),?_,east Spine.program (Spine.entry z)⟩
  intro k
  rw [installed,west,west,←sizes.2.2]
  exact periodic Spine.program k

theorem fixed (z : Nat) : alarm (installed z) ↔
    Halts (Two.step Universal.program) (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ := by
  rw [alarm,←sizes.1]
  exact (event fitsProgram.1 fitsProgram.2 (prepared Spine.program (Spine.entry z)) (positive _)).trans
    (Spine.faithful Universal.program _ (show Spine.clean 13 by unfold Spine.clean;decide))

theorem detector (p : Two.CM.Table) (s : Two.CM.State) :
    alarm (installed (Charged.instanceCode p s)) ↔ Two.CM.Terminates p s := by
  rw [fixed,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
