import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellExtra

/-!
Skipping the line by hB steps gives a fully consistent first split at an alternative argument.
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

variable {M : Machine} {x : Row} {i j : Nat} {q : Point}

def late (M : Machine) (i j : Nat) :=
  place M.d i j (delay M j) (distance M.d j (delay M j)+key M j*beta M.d)
def other (M : Machine) (j : Nat) := M.next j+(42-key M j)

theorem beyond (s : Supported M) (g : 0<j) (l : i≤j) (u : ¬M.done j) :
    Ray (Flow.Paths.join (atSlot M.d i j (delay M j)) leave) retreat (late M i j) ∧
    ¬Spine.On 3 (late M i j) := by
  have y := (bounds (s.2.2 j u).1).1
  have v := (measures M.pos).2.1
  have b := Nat.mul_pos (by omega : 0<key M j) (show 0<beta M.d by unfold beta;omega)
  rw [options,late,line M.pos l]
  refine ⟨?_,by omega⟩
  let k := distance M.d j (delay M j)+key M j*beta M.d
  have a : 21≤k := Nat.le_trans (long M.pos g _).1 (Nat.le_add_right _ _)
  exact ⟨k-21,by rw [Nat.add_sub_of_le a]⟩

theorem target (s : Supported M) (f : ready x M i) (l : i≤j) (u : ¬M.done j) :
    scan x (late M i j) (key M j) q ↔ q=strike M.d i (other M j) := by
  obtain ⟨v,y⟩ := bounds (s.2.2 j u).1
  rw [late,extend,arrival M.pos l,origin,Spine.beam,Balanced.sum,show scale 3-1=13 by decide]
  apply closing (m:=length M.d (M.next j)+2*beta M.d) f (by omega)
  · have e := quantity s l u
    rw [Nat.mul_add (key M j),Nat.mul_left_comm (key M j) 2];omega
  have a := atFrame s l u
  have b := Nat.le_trans l (Nat.le_of_lt (Flash.grows s.1 u))
  have c := account M.pos b
  have e := account M.pos (Nat.le_trans b (Nat.le_add_right (M.next j) (42-key M j)))
  rw [Nat.mul_add (beta M.d),Nat.mul_sub,Nat.mul_comm (beta M.d) (key M j)] at e
  rw [Nat.mul_add (21-key M j),Nat.mul_left_comm (21-key M j),Nat.sub_mul 21 (key M j) (beta M.d),other]
  have t := Nat.mul_le_mul_right (beta M.d) (by omega : key M j≤21)
  rw [Nat.mul_comm (beta M.d) 42] at e
  omega

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
