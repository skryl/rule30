import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashWord

/-!
Startup also uses the guard. The first split delivers an instruction for any input phase.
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

open GuardRun (guard First)
variable {x : Row} {M : Machine} {i : Nat} {p : Point}

def head (d k : Nat) := atGate (54*k) (charge d*k)
def stepIn (d : Nat) := wall 54 (charge d)
def initial (x : Row) (d : Nat) (p : Point) := First x (stepIn d) GuardRun.gate p

theorem linear (r t v u : Nat) :
    Flow.Paths.join (atGate r t) (wall v u)=atGate (r+v) (t+u) := by
  rw [atGate,atGate,←add]
  apply Prod.ext <;> dsimp only [Flow.Paths.join] <;> omega

theorem firstStep (d : Nat) : head d 0=GuardRun.gate := by
  rw [head,Nat.mul_zero,Nat.mul_zero]
  rfl

theorem upwards (d k : Nat) : head d (k+1)=Flow.Paths.join (head d k) (stepIn d) := by
  rw [head,head,stepIn,linear,Nat.mul_succ,Nat.mul_succ]

theorem earlier (f : ready x M i) {k : Nat} (l : k<i) : guard x (head M.d k)=(true,true) := by
  have a := Nat.mul_lt_mul_of_pos_left l (drift M.pos).1
  rw [head,pair f (Nat.le_of_lt a),if_neg (Nat.ne_of_lt a)]

theorem first (f : ready x M i) : initial x M.d p ↔ p=strike M.d i i := by
  have e : head M.d i=strike M.d i i := by rw [head,strike,start]
  have t := GuardRun.walk (x:=x) (p:=p) (head M.d) (stepIn M.d) i (upwards _)
    (fun _ => earlier f) (by rw [e];exact (reports f (Nat.le_refl _)).1)
  rw [firstStep,e] at t
  exact t

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
