import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortHistory

/-!
One pair of independent probes on the fixed universal interpreter background.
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

open Rule30.DoubleRelay.Bobbin

theorem machine {m : Nat} (u : Two.Ray.Table m) (s : Two.Ray.State m) :
    let M := Spine.compile u
    let G := Spine.budget M.d
    let x := Spine.rowAt M G (Spine.encode 13 s)
    Emits G M.d x ↔ Halts (Two.step u) (Two.stopped u) s :=
  follows.trans ((execute (Spine.room u) (Spine.growing u) (by rw [Spine.budget];omega) _).trans
    (Spine.faithful u s (show Spine.clean 13 by unfold Spine.clean;decide)))

def detects (x : Row) := Emits Spine.fixedWidth Spine.program.d x

theorem interpreter (z : Nat) :
    detects (Spine.installed z) ↔ Halts (Two.step Universal.program)
      (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ :=
  machine Universal.program _

theorem correct (p : Two.CM.Table) (s : Two.CM.State) :
    detects (Spine.installed (Charged.instanceCode p s)) ↔ Two.CM.Terminates p s := by
  rw [interpreter,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
