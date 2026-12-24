import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismOutcome
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialScan

/-!
All inputs share periodic stock and a blank eastern background.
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

variable {m : Nat}

def loaded (M : Machine) (i : Nat) :=
  turn (Dwell.source M i) (bias M.d i)

theorem west (M : Machine) (i k : Nat) :
    loaded M i (407-↑k)=Flow.film (Trigger.bank 3 (Dwell.tape M)) 0 k :=
  Trigger.literal (current (Dwell.prepared ..)) _

theorem east (M : Machine) (i : Nat) :
    ∀z>↑(12186+2932*Flow.length (Dwell.charge M.d*i) : Nat),loaded M i z=false := by
  simpa only [loaded,turn,Flow.Relay.move,Flow.view,pivot,Int.ofNat_zero,Int.sub_zero,Wake.Dial.ray] using
    Wake.Dial.blank (Dwell.east M i) (15*bias M.d i)

def argument (v : Two.Ray.State m) := Spine.encode 13 (Beacon.state v)/21

theorem value (v : Two.Ray.State m) :
    0<argument v ∧ 21*argument v=Spine.encode 13 (Beacon.state v) := by
  obtain ⟨k,h⟩ := Beacon.format (Beacon.valid v)
  unfold argument
  omega

theorem source {u : Table m} (p : 12343 ∣ (Beacon.machine u).d) (v : Two.Ray.State m) :
    stops (loaded (Beacon.machine u) (argument v)) (Beacon.machine u).d startState ↔
      Halts (Two.step u) (Two.stopped u) v := by
  obtain ⟨g,b⟩ := value v
  have y := Beacon.valid v
  rw [←b] at y
  rw [loaded,event p g (Dwell.prepared ..) y,b]
  exact (Spine.faithful (Beacon.table u) _ (show Spine.clean 13 by unfold Spine.clean;decide)).trans
    (Beacon.simulates u v)

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
