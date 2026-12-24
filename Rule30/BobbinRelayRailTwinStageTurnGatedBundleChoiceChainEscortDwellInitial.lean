import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellImpact

/-!
Startup finds the first impact with one straight scan and no command.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open GuardRun (guard First)
variable {x : Row} {M : Machine} {i : Nat} {p : Point}

def head (d k : Nat) := Flash.atGate (span d*k) (charge d*k)
def stepIn (d : Nat) := Flash.wall (span d) (charge d)
def initial (x : Row) (d : Nat) (p : Point) := First x (stepIn d) GuardRun.gate p

theorem firstStep (d : Nat) : head d 0=GuardRun.gate := by
  rw [head,Nat.mul_zero,Nat.mul_zero]
  rfl

theorem upwards (d k : Nat) : head d (k+1)=Flow.Paths.join (head d k) (stepIn d) := by
  rw [head,head,stepIn,Flash.linear,Nat.mul_succ,Nat.mul_succ]

theorem earlier (f : ready x M i) {k : Nat} (l : k<i) : guard x (head M.d k)=(true,true) := by
  have a := Nat.mul_lt_mul_of_pos_left l (measures M.pos).2.2.2.1
  rw [head,Flash.atGate,Flash.wall,pair f _ (by omega),if_neg (by omega)]

theorem first (f : ready x M i) : initial x M.d p ↔ p=strike M.d i i := by
  have e : head M.d i=strike M.d i i := by simp [head,strike,hit,frame,Flash.atGate]
  have t := GuardRun.walk (x:=x) (p:=p) (head M.d) (stepIn M.d) i (upwards _)
    (fun _ => earlier f) (by rw [e];exact (reports f i).1)
  rw [firstStep,e] at t
  exact t

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
