import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscort

/-!
The data probe reads the three serial fields and follows one selected stride.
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

variable {G d a i t c m : Nat}

def span (d a : Nat) := (2*d-1)+a
def speed (G d a : Nat) := scale G*span d a-a
def chase (G d a c i t : Nat) :=
  Flow.Paths.join (Flow.Paths.join (Junction.mark G (Junction.pace G d) i) (Spine.beam G c))
    (beat G (span d a*t) (speed G d a*t))

theorem cadence (G d a c i t : Nat) :
    chase G d a c i 0=Flow.Paths.join (Junction.mark G (Junction.pace G d) i) (Spine.beam G c) ∧
    chase G d a c i (t+1)=Flow.Paths.join (chase G d a c i t) (beat G (span d a) (speed G d a)) ∧
    localStep (beat G (span d a) (speed G d a)) :=
  ⟨Balanced.vanish ..,Balanced.stepsFrom ..,Balanced.localBeat ..⟩

def frames (d a c i t : Nat) := i+c+span d a*t
def pulses (G d a c i t : Nat) :=
  Junction.pace G d*i+(scale G-1)*c+speed G d a*t
def running (G d i m : Nat) := rate G d*i+(scale G-1)*m

theorem forms (G d a c i t m : Nat) :
    chase G d a c i t=beat G (frames d a c i t) (pulses G d a c i t) ∧
    guide G d i m=beat G (2*d*i+m) (running G d i m) := by
  rw [chase,Junction.mark,guide,check,Spine.beam,Spine.beam,Balanced.sum,Balanced.sum,Balanced.sum]
  exact ⟨rfl,rfl⟩

theorem constant (g : 2≤G) (m : Nat) : (scale G-1)*m+m=scale G*m := by
  have e : 0<scale G := by unfold scale;omega
  rw [←Nat.succ_mul,show (scale G-1).succ=scale G by omega]

theorem pace (g : 2≤G) (d a t : Nat) :
    speed G d a*t+a*t=scale G*(span d a*t) := by
  have v := Nat.le_mul_of_pos_left (span d a) (show 0<scale G by unfold scale;omega)
  have h : a≤scale G*span d a := by unfold span at *;omega
  rw [←Nat.add_mul,speed,Nat.sub_add_cancel h,Nat.mul_assoc]

theorem dataBalance (g : 2≤G) (d a c i t : Nat) :
    pulses G d a c i t+(c+a*t)=scale G*frames d a c i t+d*i := by
  have u := constant g c
  have v := pace g d a t
  rw [pulses,Junction.pace,Nat.add_mul,frames,Nat.mul_add,Nat.mul_add]
  omega

theorem clockBalance (g : 2≤G) (d i m : Nat) :
    running G d i m+m=scale G*(2*d*i+m)+d*i := by
  have u := constant g m
  rw [running,rate,Nat.add_mul,Nat.mul_assoc,Nat.mul_add]
  omega

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
