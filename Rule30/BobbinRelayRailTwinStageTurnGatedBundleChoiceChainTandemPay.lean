import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemEffect

/-!
The two remaining front credits follow from the same elapsed physical
time and two distinct frame coordinates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tandem
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {G d p z y i a c n : Nat}

theorem finalTick (g : 2≤G) (d a c i : Nat) :
    finish G d a c i i+d*residue G d a c i =
      cycle G*(endFrame G d a c i i+d*coarse G i)+d*i := by
  have y := (delay g d (residue G d a c i)).2
  rw [finish,common,endFrame]
  simp only [Nat.mul_add]
  omega

theorem sidePay (g : 2≤G) (d a c i : Nat) (b : Bool) :
    finish G d a c i i+d*residue G d a c i =
      cycle G*(endFrame G d a c i i+drift G d b i)+left G d b i :=
  Eq.trans (finalTick g d a c i) (ledger G d i _ b)

theorem mainPay (g : 2≤G) (p : 0<d) (e : a*i+c=d*n) :
    finish G d a c i i+d*n =
      cycle G*(endFrame G d a c i i+d*wheel G d a c i)+d*i := by
  have t := finalTick g d a c i
  have w := identity G d n
  have r := charge p e G
  rw [r.2] at t
  rw [r.1,Nat.mul_add d,Nat.mul_add (cycle G),Nat.mul_add (cycle G)]
  rw [Nat.mul_add (cycle G)] at t
  omega

theorem ample {r : Nat} (e : p+z=cycle G*r+y) (l : z≤scale G*r) :
    cost G*r≤p := by rw [cycle,Nat.add_mul] at e;omega

theorem sideCost (g : 2≤G) (d a c i : Nat) (b : Bool) :
    cost G*(endFrame G d a c i i+drift G d b i)≤finish G d a c i i := by
  apply ample (sidePay g d a c i b)
  exact Nat.le_trans (cover g d _).2 (Nat.mul_le_mul_left _ (by unfold endFrame;omega))

theorem capital (h : Room M G) (g : 2≤G) (i : Nat) :
    M.d*M.next i≤scale G*(i+1) := by
  have q := Junction.cost M i
  have s := Nat.mul_le_mul_right i (Balanced.stride h i)
  have b := h.1
  have r := (h.2 i).2.2
  have t := Nat.mul_le_mul_right i (show G≤scale G by rw [scale];omega)
  rw [scale] at t ⊢
  rw [Nat.mul_succ]
  rw [invoice] at q
  split at q <;> omega

theorem mainCost (h : Room M G) (g : 2≤G) (e : a*i+c=M.d*M.next i) :
    cost G*(endFrame G M.d a c i i+M.d*wheel G M.d a c i)≤finish G M.d a c i i := by
  apply ample (mainPay g M.pos e)
  have r := M.pos
  have k := (cover g M.d (phase G i)).1
  exact Nat.le_trans (capital h g i) (Nat.mul_le_mul_left _ (by
    unfold endFrame reach outward;omega))

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
