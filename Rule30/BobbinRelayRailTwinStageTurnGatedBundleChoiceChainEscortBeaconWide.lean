import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconReturn

/-!
A wide external window opens early. The literal pulse supplies the exact turn.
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

open Two.Ray (Table)
variable {M : Machine} {m i j d k : Nat} {u : Table m} {x : Row}

def wide (d : Nat) (p : Point) :=
  decide (p.1≤370275*(p.2/543348)+13500*d)

theorem wideAt (d r z : Nat) :
    wide d (beat 3 r z)=true ↔ z≤13*r+900*d := by
  rw [wide,stamp,decide_eq_true_eq]
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by decide)]
  omega

theorem width (d : Nat) : Allows d (wide d) := by
  constructor
  · intro r;rw [wideAt];omega
  intro r z b
  rw [←Bool.not_eq_true,wideAt];omega

def gap (M : Machine) (j : Nat) := Dwell.distance M.d j (Dwell.delay M j)

theorem enough (p : 0<j) : 21+900*M.d≤gap M j := by
  have a := Nat.le_mul_of_pos_right (Dwell.beta M.d) p
  have b := Nat.le_mul_of_pos_right (Dwell.cell M.d) (show 0<M.d+1 by omega)
  have := M.pos
  unfold gap Dwell.distance
  unfold Dwell.beta Dwell.base Dwell.cell at *
  omega

theorem openAt (g : i≤j) :
    wide M.d (stage M i j k)=true ↔ gap M j≤k+900*M.d := by
  rw [stage,Dwell.place,wideAt]
  have := Dwell.relative M.pos g (Dwell.delay M j) k
  unfold gap
  omega

theorem leads (f : Dwell.ready x (machine u) i) (v : Valid m j) (l : i≤j)
    (b : ¬(machine u).done j) (t : k<gap (machine u) j) (y : gap (machine u) j≤k+900*(machine u).d) :
    wide (machine u).d (stage (machine u) i j k)=true ∧
    high x (stage (machine u) i j k)=false ∧ high x (stage (machine u) i j (gap (machine u) j))=true := by
  obtain ⟨q,w,_⟩ := position v l b
  have z := earlier (supports u) (width _) f l w t
  have e := arrived (width _) f v l b
  have a := (openAt l).mpr y
  rw [fire,a,Bool.true_and] at z
  exact ⟨a,z,(Bool.and_eq_true _ _|>.mp e).2⟩

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
