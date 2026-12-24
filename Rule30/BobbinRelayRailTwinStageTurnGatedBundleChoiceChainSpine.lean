import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionFixed

/-!
A single fixed straight line in absolute spacetime. Every future
return will use this same external reference through the origin.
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

variable {G r z : Nat} {p : Point}

/-- The reference line is fixed in absolute spacetime from the start. -/
def beam (G r : Nat) := beat G r ((scale G-1)*r)
def On (G : Nat) (p : Point) := p.1*(beam G 1).2=p.2*(beam G 1).1

theorem zero (G : Nat) : On G (0,0) := by simp [On]

theorem shift (v : On G p) (q : Point) : On G (Flow.Paths.join p q) ↔ On G q := by
  dsimp only [On,Flow.Paths.join] at v ⊢
  rw [Nat.add_mul,Nat.add_mul,v,Nat.add_left_cancel_iff]

theorem formula (G r z : Nat) :
    beat G r z=(123360*G*r+15*z,181116*G*r) := by
  dsimp only [beat,Tag.Return.Needle.stamp]
  rw [Nat.mul_left_comm G 4 r,Nat.mul_assoc _ G r,Nat.mul_assoc 181116]
  apply Prod.ext <;> dsimp <;> omega

theorem onLine (g : 0<G) : On G (beat G r z) ↔ z=(scale G-1)*r := by
  rw [On,beam,formula,formula]
  dsimp only
  simp only [Nat.mul_one]
  rw [Nat.mul_comm (181116*G*r),Nat.mul_comm (181116*G) r,
    ←Nat.mul_assoc (123360*G+15*(scale G-1)) r (181116*G)]
  have f : 0<181116*G := Nat.mul_pos (by decide) g
  constructor
  · intro h
    have e := Nat.eq_of_mul_eq_mul_right f h
    rw [Nat.add_mul, Nat.mul_assoc 15] at e
    omega
  intro h
  rw [Nat.add_mul (123360*G) (15*(scale G-1)) r,Nat.mul_assoc 15,h]

theorem stationary (g : 0<G) (r : Nat) : On G (beam G r) := (onLine g).mpr rfl

theorem forward (g : 0<G) (h : 0<r) : 0<(beam G r).1 := by
  have t := Nat.mul_pos g (Nat.mul_pos (show 0<4 by decide) h)
  dsimp only [beam,beat,Tag.Return.Needle.stamp]
  omega

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
