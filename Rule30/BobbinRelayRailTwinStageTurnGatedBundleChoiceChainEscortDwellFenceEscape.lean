import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceFirst

/-! There are arbitrarily late genuine departures on a single nonterminating run. All sufficiently late ones exceed the test horizon, irrespective of the initial state at each departure. -/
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
open Flow.Paths (tap)
variable {M : Machine} {x : Row} {i j w k r n : Nat}

theorem continues (s : Supported M) (f : ready x M i) (h : 0<i)
    (l : ¬seen x M.d) (k : Nat) :
    let j := iterateSource M.next i k
    i+k≤j ∧ Visit x M.d k (strike M.d i j) ∧
    ¬M.done j ∧ next x M.d (strike M.d i j) (strike M.d i (M.next j)) := by
  have live (m : Nat) : ¬M.done (iterateSource M.next i m) :=
    fun t => l ((event s f h).mpr ⟨m,t⟩)
  induction k with
  | zero =>
    exact ⟨Nat.le_refl i,.first ((first f).mpr rfl),live 0,
      (turns s f h (Nat.le_refl i)).mpr ⟨live 0,rfl⟩⟩
  | succ k ih =>
    obtain ⟨b,v,y,z⟩ := ih
    have p := Flash.grows s.1 y
    have a : i+(k+1)≤iterateSource M.next i (k+1) := by rw [Spine.extend];omega
    refine ⟨a,?_,live _,(turns s f h (by omega : i≤iterateSource M.next i (k+1))).mpr
      ⟨live _,rfl⟩⟩
    rw [Spine.extend]
    exact .more v z

theorem missed (s : Supported M) (f : ready x M i) (h : 0<i)
    (l : ¬seen x M.d) (u : horizon M.d r n≤k) :
    let j := iterateSource M.next i k
    Visit x M.d k (strike M.d i j) ∧
    next x M.d (strike M.d i j) (strike M.d i (M.next j)) ∧
    ∀a : Sensor n Packet, ¬accurate x M.d i j (delay M j) r a := by
  obtain ⟨b,v,y,z⟩ := continues s f h l k
  exact ⟨v,z,fun a => excludes f (by omega) (by omega) a _⟩

end Chain.Escort.Dwell.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
