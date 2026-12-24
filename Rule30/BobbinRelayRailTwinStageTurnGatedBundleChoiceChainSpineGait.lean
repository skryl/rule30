import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpine

/-!
The probe's displacement from the line decreases by the same amount
on each return stride, independently of the selected instruction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Spine
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)

variable {G d a i t c : Nat} {p : Point}

def span (d a : Nat) := a-d-1
def speed (G d a : Nat) := scale G*span d a-a
def chase (G d a c i t : Nat) :=
  Flow.Paths.join (Flow.Paths.join (Junction.mark G (Junction.pace G d) i) (beam G c))
    (beat G (span d a*t) (speed G d a*t))

theorem cadence (G d a c i t : Nat) :
    chase G d a c i 0=Flow.Paths.join (Junction.mark G (Junction.pace G d) i) (beam G c) ∧
    chase G d a c i (t+1)=Flow.Paths.join (chase G d a c i t)
      (beat G (span d a) (speed G d a)) :=
  ⟨Balanced.vanish ..,Balanced.stepsFrom ..⟩

theorem formulaAt (G d a c i t : Nat) :
    chase G d a c i t = beat G (i+c+span d a*t)
      (Junction.pace G d*i+(scale G-1)*c+speed G d a*t) := by
  rw [chase,Junction.mark,beam,Balanced.sum,Balanced.sum]

theorem slopes (g : 2≤G) (l : d+2≤a) (v : a≤G) :
    Junction.pace G d=scale G-1+(d+1) ∧
    speed G d a+(d+1)=(scale G-1)*span d a := by
  have b : 0<span d a := by unfold span;omega
  have f := Nat.le_mul_of_pos_right (scale G) b
  have r : scale G≥a := by unfold scale;omega
  rw [Junction.pace,speed,Nat.sub_mul,Nat.one_mul]
  have w : span d a+d+1=a := by unfold span;omega
  omega

theorem crossing (g : 2≤G) (l : d+2≤a) (v : a≤G) (e : On G p) :
    On G (Flow.Paths.join p (chase G d a c i t)) ↔ t=i := by
  obtain ⟨u,w⟩ := slopes g l v
  rw [shift e,formulaAt,onLine (by omega),u,Nat.add_mul,Nat.mul_add (scale G-1),
    Nat.mul_add (scale G-1),←Nat.mul_assoc (scale G-1) (span d a),←w,Nat.add_mul (speed G d a)]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left (show 0<d+1 by omega) (by omega)
  intro h
  subst t
  omega

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
