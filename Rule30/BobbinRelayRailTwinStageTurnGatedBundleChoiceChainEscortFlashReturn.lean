import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashFast

/-!
The return begins after the last bit. The hop and all strides lie inside the light cone.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Flash
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {d i j m : Nat} {p q : Point}

def spare (d : Nat) := 14*charge d-units d
def retreat (d : Nat) := beat 3 (charge d) (spare d)
def hop (d : Nat) : Point :=
  ((retreat d).1-(probe GuardRun.gate 53).1,(retreat d).2-(probe GuardRun.gate 53).2)
def leave (d : Nat) (p : Point) := Flow.Paths.join (probe p 53) (hop d)
def back (d : Nat) (p q : Point) := Ray (leave d p) (retreat d) q ∧ Spine.On 3 q

theorem safe (h : 0<d) :
    localStep GuardRun.gate ∧ localStep (stepIn d) ∧ localStep (wall 1 0) ∧
    localStep (hop d) ∧ localStep (retreat d) ∧
    Flow.Paths.join (probe GuardRun.gate 53) (hop d)=retreat d := by
  refine ⟨by unfold localStep GuardRun.gate;decide, Balanced.localBeat ..,Balanced.localBeat ..,?_,Balanced.localBeat ..,?_⟩
  · rw [hop,retreat,probe,wall,Spine.formula,Spine.formula]
    dsimp only [localStep,Flow.Paths.join,GuardRun.gate,charge]
    omega
  rw [hop,retreat,probe,wall,Spine.formula,Spine.formula]
  apply Prod.ext <;> dsimp only [Flow.Paths.join,GuardRun.gate,charge] <;> omega

theorem nextProbe (p : Point) (k : Nat) : probe p (k+1)=Flow.Paths.join (probe p k) (wall 1 0) := by
  rw [probe,probe,Balanced.associating,add]

def place (d i j m : Nat) := beat 3 (frame d i j+charge d*m)
  (14*frame d i j+charge d*i+spare d*m)

theorem one (h : 0<d) (i j : Nat) : leave d (strike d i j)=place d i j 1 := by
  rw [leave,probe,strike,atGate,Balanced.associating,Balanced.associating,
    ←Balanced.associating GuardRun.gate,
    show Flow.Paths.join GuardRun.gate (wall 53 0)=probe GuardRun.gate 53 from rfl,
    (safe h).2.2.2.2.2,retreat,wall,Balanced.sum,place,Nat.mul_one,Nat.mul_one]

theorem more (d i j m : Nat) : place d i j (m+1)=Flow.Paths.join (place d i j m) (retreat d) := by
  rw [place,place,retreat,Balanced.sum,Nat.mul_succ,Nat.mul_succ]
  congr 1 <;> omega

theorem options (h : 0<d) (i j : Nat) :
    Ray (leave d (strike d i j)) (retreat d) q ↔ ∃m,place d i j (m+1)=q := by
  rw [one h]
  exact along (fun k => place d i j (k+1)) rfl (fun k => more ..)

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
