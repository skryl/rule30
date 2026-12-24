import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconCode

/-!
The next scan can start after all five pin tests and still include every possible first split.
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

variable {M : Machine} {x : Row} {p q : Point} {d i j h k : Nat}

def skip (d : Nat) := 2*Dwell.base d

def depart (x : Row) (d : Nat) (p : Point) (h : Nat) (q : Point) :=
  GuardRun.First x (Dwell.course h) (Dwell.point p h (skip d)) q

theorem correct (s : Supported M) (f : Dwell.ready x M i) (v : i≤j) (l : ¬M.done j) :
    depart x M.d (Dwell.origin M.d i j (Dwell.delay M j)) (Dwell.key M j) q ↔
      q=Dwell.strike M.d i (M.next j) := by
  have t := Flash.grows s.1 l
  have b : skip M.d≤Dwell.length M.d (M.next j) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨r,y⟩ := Nat.exists_eq_add_of_le b
  let a := Dwell.origin M.d i j (Dwell.delay M j)
  let path := fun k => Dwell.point a (Dwell.key M j) (skip M.d+k)
  have z : path r=Dwell.strike M.d i (M.next j) := by
    dsimp only [path,a]
    rw [←y,Dwell.land s v l]
  have u := GuardRun.walk (x:=x) (p:=q) path (Dwell.course (Dwell.key M j)) r
    (fun k => Dwell.series ..)
    (fun k p => Dwell.silence f s v l (k:=skip M.d+k) (by omega))
    (by rw [z];exact (Dwell.reports f _).1)
  rw [z] at u
  exact u

theorem causalRead (d : Nat) :
    localStep (receiver d 1) ∧
    (∀k,receiver d (k+1)=Flow.Paths.join (receiver d k) (receiver d 1)) := by
  refine ⟨Balanced.localBeat ..,?_⟩
  intro k
  rw [receiver,receiver,receiver,Flash.add,Nat.mul_add,Nat.mul_add]

theorem causalDepart (p : 882≤d) (a : Dwell.lane h) (b : k≤5) :
    Junction.link (Flow.Paths.join (receiver d k) Dwell.pin) (Flash.atGate ((21-h)*skip d) (h*skip d)) := by
  have y := (Dwell.bounds a).2
  have w : Dwell.span d*(6*k)≤1260*Dwell.cell d := by
    have v := Nat.mul_le_mul_left (Dwell.cell d) (by omega : 6*k≤30)
    rw [Dwell.span,Nat.mul_assoc];omega
  have v : 2*(Dwell.cell d*(d+1))≥1766*Dwell.cell d := by
    have c := Nat.mul_le_mul_left (Dwell.cell d) (show 883≤d+1 by omega)
    rw [Nat.mul_comm _ 883] at c;omega
  have r := Nat.mul_le_mul_right (skip d) (by omega : 3≤21-h)
  have t : Dwell.span d*(6*k)<(21-h)*skip d := by unfold skip Dwell.base at *;unfold Dwell.cell at *;omega
  rw [receiver,Flash.atGate,Flash.wall,Flash.wall,Spine.formula,Spine.formula]
  apply Dwell.between <;> dsimp only [Flow.Paths.join,Dwell.pin,GuardRun.gate] <;> omega

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
