import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceBudget
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagGrowth

/-! The argument more than doubles on every live visit. Even a sensor with a separately chosen startup state for every visit needs more than one state per possible count up to that argument. -/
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
variable {M : Machine} {x : Row} {i j w k r n : Nat} {p : Point}

theorem exponential (s : Supported M) (f : ready x M i) (h : 0<i)
    (e : Visit x M.d k p) :
    2^k*i≤iterateSource M.next i k := by
  induction e with
  | first => simp [iterateSource]
  | @more k p q a b ih =>
    have l := ((signal s f h a).2 q).mp b
    have z := Wake.Lag.doubles s.1 l.1
    have g := Nat.mul_le_mul_left 2 ih
    rw [Spine.extend,Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc 2]
    omega

theorem demand (s : Supported M) (f : ready x M i) (h : 0<i)
    (e : Visit x M.d k p) (l : j=iterateSource M.next i k)
    (u : r≤40000000*(M.d*j)) (a : Sensor n Packet) (z : accurate x M.d i j w r a) :
    2^k*i<n ∧ j<n := by
  have b := (history s f h e).1
  have t := exponential s f h e
  rw [←l] at b t
  have y := expensive f b (by omega) u a z
  exact ⟨Nat.lt_of_le_of_lt t y,y⟩

end Chain.Escort.Dwell.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
