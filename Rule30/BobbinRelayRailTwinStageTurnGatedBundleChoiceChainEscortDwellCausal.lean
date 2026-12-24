import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFixed

/-!
Every sample can be read in order by a single causal probe, including the staggered lane pins.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {d h k : Nat}

/-- Link expresses a forward hop whose physical speed has magnitude at most one. -/
theorem between (p q : Point) (r : p.2≤q.2) (t : 2*p.1+q.2≤2*q.1+p.2) :
    Junction.link p q := by
  unfold Junction.link Junction.hop localStep
  have : p.1≤q.1 := by omega
  exact ⟨by omega,by apply Prod.ext <;> dsimp only [Flow.Paths.join] <;> omega⟩

theorem early : localStep GuardRun.gate ∧ localStep (stepIn d) ∧ localStep (hop d) ∧
    localStep retreat := by
  refine ⟨by unfold localStep GuardRun.gate;decide,Balanced.localBeat ..,?_,Balanced.localBeat ..⟩
  rw [hop,pace,Spine.formula]
  dsimp only [localStep,stride]
  omega

theorem fromSpot (u : lane h) : localStep (spot h) ∧ Junction.link (spot h) leave := by
  have y := bounds u
  rw [spot,Flash.wall,Spine.formula,leave,Spine.formula]
  refine ⟨?_,between _ _ ?_ ?_⟩ <;> dsimp only [Flow.Paths.join,localStep,pin] <;> omega

theorem ordered (e : h<k) :
    Junction.link (spot h) (spot k) := by
  rw [spot,spot,Flash.wall,Flash.wall,Spine.formula,Spine.formula]
  apply between <;> dsimp only [Flow.Paths.join,pin] <;> omega

theorem onwards (p : 0<d) (u : lane h) : Junction.link (spot h) (pace d) := by
  have y := bounds u
  have b := (measures p).2.1
  rw [spot,Flash.wall,Spine.formula,pace,Spine.formula]
  apply between <;> dsimp only [Flow.Paths.join,pin,stride] <;> omega

theorem directions (h : Nat) : localStep (course h) := Balanced.localBeat ..

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
