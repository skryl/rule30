import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceEscape

/-! A quantitative lower bound. Even a view extending forty million times the radix times the argument to the east needs more states than the argument itself. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace Chain.Escort.Dwell.Fence
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point)

open Spine.Atlas (Sensor)
variable {M : Machine} {x : Row} {d i j w k r n : Nat}

theorem wide (p : 0<j) (u : r≤40000000*j) : cutoff r≤1008000*j := by
  unfold cutoff layers
  omega

theorem expensive (f : ready x M i) (l : i≤j) (p : 0<j) (u : r≤40000000*(M.d*j))
    (a : Sensor n Packet) (v : accurate x M.d i j w r a) : j<n := by
  have e := limit f l a v
  obtain ⟨b,_,_,_,z⟩ := measures M.pos
  have y : span M.d*j=1008000*(M.d*j) := by
    rw [span,cell,←Nat.mul_assoc 42 24000,Nat.mul_assoc (42*24000)]
  have h := wide (Nat.mul_pos M.pos p) u
  apply Nat.lt_of_not_ge
  intro q
  have m := Nat.mul_le_mul_right (charge M.d) q
  rw [Nat.mul_comm j] at m
  rw [distance,z,Nat.add_mul,horizon] at e
  omega

end Chain.Escort.Dwell.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
