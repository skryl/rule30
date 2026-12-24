import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeStation

/-!
After the clock low, each candidate's own clock low falls exactly three times its data many epochs later. These are ordinary Rule 30 samples on the same front.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {x : Row} {G d i n : Nat} {p : Point}

def bell (p : Point) (G d i : Nat) := Flow.Paths.join p (check G d i)

theorem checkPoint (G d i : Nat) : check G d i=axis G d (d*i) (2*i) := by
  rw [axis,Tandem.cycle,Nat.add_mul,Nat.add_assoc,Tandem.shape,
    Nat.mul_left_comm d 2,←Nat.mul_assoc 2,check,rate,Nat.add_mul,Nat.mul_assoc (scale G)]

theorem tripled (v : 2≤G) (d n : Nat) :
    Flow.Paths.join (Spine.beam G (d*n)) (check G d n)=axis G d 0 (3*n) := by
  have e := constant v (d*n)
  have u : d*(3*n)=d*n+2*d*n := by rw [Nat.mul_left_comm d 3,Nat.mul_assoc 2];omega
  rw [Spine.beam,check,rate,Nat.add_mul,Nat.mul_assoc (scale G),Balanced.sum,
    axis,Nat.add_zero,Tandem.cycle,Nat.add_mul,Tandem.shape,u,Nat.mul_add (scale G)]
  exact congrArg (beat G _) (by omega)

theorem rings (v : 2≤G) (d n i : Nat) (p : Point) :
    bell (Flow.Paths.join p (guide G d i (d*n))) G d n=
      Flow.Paths.join (bell p G d i) (axis G d 0 (3*n)) := by
  rw [bell,bell,guide,←Balanced.associating p, Balanced.associating _ _ (check G d n),tripled v]

theorem drift (h : Room M G) : 0<speed G M.d ∧ 15*M.d≤speed G M.d := by
  have a : 15+15*Tandem.cycle G≤181116*G := by
    have := Balanced.positive h
    unfold Tandem.cycle Tandem.cost scale
    omega
  have b := Nat.mul_le_mul_right M.d a
  rw [Nat.add_mul,Nat.mul_assoc 15] at b
  have := M.pos
  unfold speed length duration
  omega

def reachable (p : Point) := p.1≤p.2 ∧ localStep p

theorem range (h : Room M G) (z : 15*i≤speed G M.d*n) :
    reachable (axis G M.d i n) := by
  have u := Nat.mul_le_mul_right n (stride h).2.1
  have b := congrArg (·*n) (stride h).2.2
  dsimp only at b
  rw [Nat.add_mul] at b
  rw [reachable,localStep,(frame ..).1,(frame ..).2]
  constructor <;> omega

theorem firstBell (h : Room M G) (i : Nat) : reachable (bell (0,0) G M.d i) := by
  have t := Nat.mul_le_mul_right (2*i) (drift h).2
  have u := Nat.mul_le_mul_left M.d (show i≤2*i by omega)
  rw [Nat.mul_assoc] at t
  rw [bell,checkPoint,show Flow.Paths.join (0,0) (axis G M.d (M.d*i) (2*i))=
    axis G M.d (M.d*i) (2*i) by simp [Flow.Paths.join]]
  exact range h (by omega)

theorem more (h : Room M G) (l : reachable p) (n : Nat) :
    reachable (Flow.Paths.join p (axis G M.d 0 n)) := by
  have v := range (n:=n) (i:=0) h (by omega)
  dsimp only [reachable,Flow.Paths.join,localStep] at *
  constructor <;> omega

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
