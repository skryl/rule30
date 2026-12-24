import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconSweep
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconDepart

/-!
Every candidate pin on the common path stays in the local light cone.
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

variable {d k : Nat}

theorem cadence (p : Point) (k : Nat) :
    target p (k+1)=Flow.Paths.join (target p k) Dwell.retreat := by
  rw [target,target,Dwell.retreat,Balanced.associating,Balanced.sum,Nat.mul_succ]

theorem rising (z : 0<k) : localStep (Flow.Paths.join (beat 3 k (12*k)) Dwell.pin) := by
  rw [stamp];dsimp only [Flow.Paths.join,Dwell.pin,localStep];omega

theorem onward (g : 0<d) (a : k≤18) :
    Junction.link (Flow.Paths.join (beat 3 k (12*k)) Dwell.pin) (Dwell.pace d) := by
  have := (Dwell.measures g).2.1
  rw [stamp,Dwell.pace,stamp]
  apply Dwell.between <;> dsimp only [Flow.Paths.join,Dwell.pin,Dwell.stride,Dwell.budget] <;> omega

theorem linked (k : Nat) :
    Flow.Paths.join (beat 3 (k+1) (12*(k+1))) Dwell.pin=
      Flow.Paths.join (Flow.Paths.join (beat 3 k (12*k)) Dwell.pin) Dwell.retreat := by
  rw [stamp,stamp,Dwell.retreat,stamp]
  apply Prod.ext <;> dsimp only [Flow.Paths.join,Dwell.pin] <;> omega

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
