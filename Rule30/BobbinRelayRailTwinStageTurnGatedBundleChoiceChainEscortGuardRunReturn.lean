import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunProbe

/-!
A single fixed return stride suffices after every nonterminal turn. No current or next instruction is needed in return mode.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {d G i n m : Nat}

def lead (G d : Nat) := beat G (2*d-1) (scale G*(2*d-1)-units d)
def hop (G d : Nat) : Point := ((lead G d).1-31665,(lead G d).2-22799)
def retreat (G d : Nat) := beat G (2*d) (scale G*(2*d)-units d)

def frames (d i n m : Nat) := reach d i n+2*d*m
def budget (G d i n m : Nat) :=
  scale G*reach d i n+units d*i+(scale G*(2*d)-units d)*m
def place (G d i n m : Nat) := beat G (frames d i n m) (budget G d i n m)

theorem slack (p : 0<d) (u : units d≤G) : units d≤scale G*(2*d-1) ∧ units d≤scale G*(2*d) := by
  have t := Nat.le_mul_of_pos_right (scale G) (show 0<2*d-1 by omega)
  have y := Nat.le_mul_of_pos_right (scale G) (show 0<2*d by omega)
  have q : G≤scale G := by unfold scale;omega
  omega

theorem safe (p : 0<d) (v : 2≤G) :
    localStep (hop G d) ∧ localStep (retreat G d) ∧
    Flow.Paths.join localGate (hop G d)=lead G d := by
  have c := Nat.le_mul_of_pos_right G (show 0<2*d-1 by omega)
  refine ⟨?_,Balanced.localBeat ..,?_⟩
  · rw [hop,lead,Spine.formula]
    dsimp only [localStep]
    rw [Nat.mul_assoc 123360,Nat.mul_assoc 181116]
    omega
  rw [hop,lead,Spine.formula]
  dsimp only [localGate,Flow.Paths.join]
  rw [Nat.mul_assoc 123360,Nat.mul_assoc 181116]
  apply Prod.ext <;> dsimp only <;> omega

theorem first (p : 0<d) (u : units d≤G) (v : 2≤G) (i n : Nat) :
    Flow.Paths.join (testAt G d i n) (hop G d)=place G d i n 1 := by
  have l := slack p u
  have e : scale G*(2*d-1)+scale G=scale G*(2*d) := by
    rw [←Nat.mul_succ,show (2*d-1).succ=2*d by omega]
  rw [testAt,Balanced.associating,(safe p v).2.2,wall,lead,place,Balanced.sum,
    frames,budget,Nat.mul_one,Nat.mul_one,Nat.mul_succ]
  congr 1 <;> omega

theorem further (G d i n m : Nat) :
    place G d i n (m+1)=Flow.Paths.join (place G d i n m) (retreat G d) := by
  rw [place,place,retreat,Balanced.sum,frames,frames,budget,budget,
    Nat.mul_succ (2*d),Nat.mul_succ (scale G*(2*d)-units d)]
  congr 1 <;> omega

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
