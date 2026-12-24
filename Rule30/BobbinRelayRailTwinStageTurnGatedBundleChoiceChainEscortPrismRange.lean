import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismWalk

/-!
Uniform bounds on every entry of the controller table.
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

variable {d : Nat}

def Safe (d : Nat) (u : Mode) (m : Move) : Prop :=
  24684*m.r≤m.t ∧ m.t≤24696*m.r ∧ m.r≤882*Dwell.base d ∧
  ((m.r=1 ∧ m.t=24684) ∨ (m.r=3 ∧ m.out=u) ∨ 4≤m.r)

theorem levels (b : 882≤d) : 24000≤Dwell.cell d ∧
    883*Dwell.cell d≤Dwell.base d ∧ 24000≤Dwell.base d := by
  have a := Nat.mul_le_mul_left (Dwell.cell d) (show 883≤d+1 by omega)
  rw [Nat.mul_comm _ 883] at a
  unfold Dwell.base Dwell.cell at *
  omega

theorem burst (b : 882≤d) (v : Mode) :
    Safe d v (boot d) ∧ Safe d v (first d) ∧ Safe d v (roll d) := by
  have e := levels b
  have x := (Dwell.measures (show 0<d by omega)).2.2.2.2
  have y := tilt d
  unfold Dwell.beta Dwell.span at x
  dsimp only [Safe,boot,first,roll,start,Dwell.stride,Dwell.beta]
  omega

theorem direct (b : 882≤d) (v : Mode) (h : Fin 19) (k : Fin 6) (u : Mode) :
    Safe d (.gate h) (proceed h) ∧ Safe d v (strideTo u) ∧ Safe d v (receive d k) := by
  have := levels b
  have y := h.isLt
  dsimp only [Safe,proceed,strideTo,receive,Dwell.span]
  constructor
  · refine ⟨by omega,by omega,by omega,?_⟩
    by_cases a : h.val=18
    · exact .inr (.inl ⟨by omega,rfl⟩)
    exact .inr (.inr (by omega))
  omega

theorem factors (b : 882≤d) (k : Fin 6) (h : Fin 19) :
    let f := Dwell.span d*(6*k.val)
    let s := Beacon.skip d
    4+f≤(21-h.val)*s ∧
      (21-h.val)*s≤42*Dwell.base d ∧ h.val*s≤10*((21-h.val)*s-f) := by
  have := levels b
  have y := k.isLt
  have z := h.isLt
  have a := Nat.mul_le_mul_left (Dwell.cell d) (show 6*k.val≤30 by omega)
  have u := Nat.mul_le_mul_right (Beacon.skip d) (show 3≤21-h.val by omega)
  have v := Nat.mul_le_mul_right (Beacon.skip d) (show 21-h.val≤21 by omega)
  have w := Nat.mul_le_mul_right (Beacon.skip d) (show h.val≤18 by omega)
  rw [Nat.mul_comm _ 30] at a
  dsimp only
  rw [Dwell.span,Nat.mul_assoc]
  unfold Beacon.skip at *
  omega

theorem jumps (b : 882≤d) (v : Mode) (k : Fin 6) :
    Safe d v (relaunch d k) := by
  have y := factors b k (direction k)
  dsimp only [Safe,relaunch] at *
  omega

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
