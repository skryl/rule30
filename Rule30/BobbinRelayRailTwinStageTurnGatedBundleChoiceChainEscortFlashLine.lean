import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashReturn

/-!
One external reference line determines the unique launch on the return path.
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

variable {d i j m : Nat} {q : Point}

def startFrame (d i j : Nat) := frame d i j+charge d*j
def launch (d i j : Nat) := Spine.beam 3 (startFrame d i j)

theorem total (l : i≤j) : startFrame d i j+charge d*i=units d*j := by
  have := account (d:=d) l
  rw [startFrame,units,Nat.add_mul];omega

theorem cost (p : 0<d) (m : Nat) : spare d*m+units d*m=14*(charge d*m) := by
  rw [←Nat.add_mul,spare,Nat.sub_add_cancel (drift p).2.2.2,Nat.mul_assoc]

theorem line (p : 0<d) (l : i≤j) :
    Spine.On 3 (place d i j m) ↔ m=j := by
  rw [place,Spine.onLine (by decide),show scale 3-1=13 by decide]
  have t := account (d:=d) l
  have b := cost p m
  rw [units,Nat.add_mul] at b
  constructor
  · intro e
    exact Nat.eq_of_mul_eq_mul_left (drift p).2.1 (by omega)
  rintro rfl;omega

theorem arrival (p : 0<d) (l : i≤j) : place d i j j=launch d i j := by
  have e := (line p l (m:=j)).mpr rfl
  rw [place,Spine.onLine (by decide)] at e
  rw [place,e]
  rfl

theorem returns (p : 0<d) (l : i≤j) (y : 0<j) :
    back d (strike d i j) q ↔ q=launch d i j := by
  rw [back,options p]
  constructor
  · rintro ⟨⟨m,rfl⟩,e⟩
    rw [(line p l).mp e,arrival p l]
  rintro rfl
  refine ⟨⟨j-1,?_⟩,Spine.stationary (by decide) _⟩
  rw [Nat.sub_add_cancel y,arrival p l]

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
