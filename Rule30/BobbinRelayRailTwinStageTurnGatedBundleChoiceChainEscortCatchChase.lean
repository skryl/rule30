import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchHalve

/-!
Both returning trajectories use a front debit of two per frame. The outgoing first lows and all command fields are unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Catch
open Flow.Paths (join)

variable {G d a c i n m t : Nat}

def beam (G m : Nat) := beat G m ((scale G-2)*m)
def rateOf (G d a : Nat) := scale G*Escort.span d a-2*a
def pointOf (G d a t : Nat) := beat G (Escort.span d a*t) (rateOf G d a*t)
def chase (G d a c i t : Nat) :=
  Flow.Paths.join (Flow.Paths.join (Junction.mark G (Junction.pace G d) i) (beam G c))
    (pointOf G d a t)
def guide (G d i m : Nat) := Flow.Paths.join (check G d i) (beam G m)

def spend (G d i m : Nat) := rate G d*i+(scale G-2)*m
def fee (G d a c i t : Nat) :=
  Junction.pace G d*i+(scale G-2)*c+rateOf G d a*t

theorem strides (G d a c i t m : Nat) :
    chase G d a c i (t+1)=Flow.Paths.join (chase G d a c i t) (pointOf G d a 1) ∧
    guide G d i (m+1)=Flow.Paths.join (guide G d i m) (beam G 1) := by
  constructor
  · rw [chase,chase,pointOf,pointOf,pointOf,Nat.mul_one,Nat.mul_one]
    exact Balanced.stepsFrom ..
  rw [guide,guide,beam,beam,beam,check,Balanced.sum,Balanced.sum,Balanced.sum,
    Nat.mul_one,Nat.mul_succ,Nat.add_assoc,Nat.add_assoc]

theorem forms (G d a c i t m : Nat) :
    chase G d a c i t=beat G (frames d a c i t) (fee G d a c i t) ∧
    guide G d i m=beat G (2*d*i+m) (spend G d i m) := by
  rw [chase,pointOf,Junction.mark,guide,check,beam,beam,Balanced.sum,Balanced.sum,Balanced.sum]
  exact ⟨rfl,rfl⟩

theorem twice (v : 2≤G) (m : Nat) : (scale G-2)*m+2*m=scale G*m := by
  rw [←Nat.add_mul,Nat.sub_add_cancel (show 2≤scale G by unfold scale;omega)]

theorem credit (v : 2≤G) (d a t : Nat) :
    rateOf G d a*t+2*(a*t)=scale G*(Escort.span d a*t) := by
  have p := Nat.mul_le_mul_right (Escort.span d a) (show 2≤scale G by unfold scale;omega)
  have h : 2*a≤scale G*Escort.span d a := by unfold Escort.span at *;omega
  rw [←Nat.mul_assoc 2,←Nat.add_mul,rateOf,Nat.sub_add_cancel h,Nat.mul_assoc]

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
