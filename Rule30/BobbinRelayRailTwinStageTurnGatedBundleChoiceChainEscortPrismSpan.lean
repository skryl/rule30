import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismFixed

/-!
The second sensor is beyond the growing eastern margin excluded by the stock argument.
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

variable {d i j w : Nat} {s : State}

/-- In ray coordinates left minus right is the eastward displacement
of the second sensor relative to the first at their common tick. -/
def gap (s : State) := s.atPoint.left-s.atPoint.right

theorem separation (g : 0<d) (e : 12343 ∣ d) (b : i≤j)
    (h : Here (bias d i) .back (Dwell.origin d i j w) s) :
    24686*gap s=543348*(2*Dwell.base d*(42*j+w))+24686*45410 := by
  obtain ⟨r,t,f,_,rfl⟩ := h
  have y := divides g e b w
  have v := Dwell.free g b w
  rw [←doubled] at v
  obtain ⟨k,z⟩ := y
  rw [Dwell.origin,Spine.beam,Beacon.stamp,show scale 3-1=13 by decide] at f
  have a := congrArg Prod.fst f
  have c := congrArg Prod.snd f
  dsimp only [Flow.Paths.join,Tandem.point,pivot] at a c
  dsimp only [gap,picture,Mode.offset,Dwell.pin,image]
  omega

theorem outsideFence (g : 0<d) (e : 12343 ∣ d) (b : i≤j)
    (h : Here (bias d i) .back (Dwell.origin d i j w) s) :
    40000000*d*j<gap s := by
  have z := separation g e b h
  have t := Nat.mul_le_mul_right j (Nat.le_mul_of_pos_right d (show 0<d+1 by omega))
  rw [Dwell.base,Dwell.cell,Nat.mul_assoc 24000,←Nat.mul_assoc 2,Nat.mul_assoc (2*24000),
    Nat.mul_add (d*(d+1)) (42*j),Nat.mul_left_comm (d*(d+1)) 42] at z
  rw [Nat.mul_assoc]
  omega

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
