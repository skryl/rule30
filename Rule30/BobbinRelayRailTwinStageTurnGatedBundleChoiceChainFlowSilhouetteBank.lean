import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteShift
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualLoop
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallVerdict

/-! Install the rigid comparison field for an arbitrary charged table. Its motion is periodic and its shift to the next instruction is automatic. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
open Two.Residue Flow.Silhouette
open Flow.Paths (Point tap)
open Tag.Return.Needle (stamp entry)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G r i : Nat} {x : Row}
def records (M : Machine) (G : Nat) := Tag.Return.start G (2*M.d)
def model (M : Machine) (G i : Nat) :=
  Flow.Silhouette.bit (stock M G) 0 (records M G) (factor G*i)

theorem whole (h : Fits M G) (v : 0<r) (d : (2*M.d)∣r) :
    Lap (stock M G) 0 (Tag.Return.start G r) := by
  have g := Charged.positive h
  refine ⟨Nat.mul_pos (by omega) v,?_,(Tag.Return.every (room h) (width M) r).1⟩
  obtain ⟨a,rfl⟩ := d
  exact Tag.Return.again g _ _ a

theorem one (h : Fits M G) : Lap (stock M G) 0 (records M G) :=
  whole h (width M) (Nat.dvd_refl _)

theorem same (h : Fits M G) (g : Live x M G i) :
    Same (stock M G) (factor G*i) 0 (model M G i) (tap x) := by
  obtain ⟨_,_,_,v,rfl⟩ := g
  exact agrees (one h) v

theorem reload (h : Fits M G) (i a : Nat) :
    Frontier.away (model M G i) (endpoint G M.d i a)=model M G a := by
  have t : 0<Charged.travel M.d i a := by
    rw [aligned M.pos]
    have := Nat.zero_le (i/M.d)
    exact Nat.mul_pos (width M) (by omega)
  have g := whole h t ⟨_,aligned M.pos i a⟩
  have v := solvent (Charged.positive h) M.pos i a
  have e := (Tag.Return.every (room h) (width M) (Charged.travel M.d i a)).2.1
  rw [←e] at v
  obtain ⟨u,w⟩ := Tag.Return.boundary (room h) (width M) (Charged.travel M.d i a)
  funext p
  have l := Flow.Silhouette.restored (one h) g v p
  unfold stock at l
  rw [u,w] at l
  exact l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
