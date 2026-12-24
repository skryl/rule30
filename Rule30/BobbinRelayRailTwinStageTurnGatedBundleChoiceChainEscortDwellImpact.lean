import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellRaw

/-!
Impact at any argument. The status pair alone decides whether to start the delay scan.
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

open GuardRun (guard)
variable {d i j m h : Nat} {M : Machine} {x : Row}

def frame (d i j : Nat) := span d*(j+d*(j-i))
def hit (d i j : Nat) := Flash.wall (frame d i j) (charge d*i)
def strike (d i j : Nat) := Flow.Paths.join (hit d i j) GuardRun.gate

theorem account (p : 0<d) (l : i≤j) :
    frame d i j+charge d*i=beta d*j := by
  rw [(measures p).2.2.2.2,frame,Nat.mul_add,charge,←Nat.mul_assoc,
    Nat.mul_sub,Nat.add_mul]
  have := Nat.mul_le_mul_left (span d*d) l
  omega

theorem slot (i j : Nat) (v : m<1152*M.d) (u : h<20) :
    tape M (frame M.d i j+offset M.d m h)=(flag M j m h).toNat := by
  rw [frame,read v u,same (M:=M) (Nat.add_mul_mod_self_left ..)]

theorem status (f : ready x M i) (j : Nat) :
    let b := Trigger.card M j==0
    guard x (strike M.d i j)=(!b,b) := by
  have a := M.pos
  have t := slot (M:=M) i j (m:=0) (h:=0) (by omega) (by decide)
  simp only [offset,Nat.mul_zero,Nat.add_zero,flag,if_pos rfl] at t
  rw [strike,hit,Flash.wall,pair f _ (Nat.le_refl _),if_pos rfl,t]
  cases Trigger.card M j==0 <;> rfl

theorem reports (f : ready x M i) (j : Nat) :
    guard x (strike M.d i j)≠(true,true) ∧ (tap x (strike M.d i j)=false ↔ M.done j) := by
  have t (p : Point) : tap x p=(guard x p).1 := rfl
  rw [t,status f,←Trigger.zero]
  by_cases e : Trigger.card M j=0 <;> simp [e]

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
