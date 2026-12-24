import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunTable

/-!
Two rates keep departures causal, put the guard in the next status frame, and give one fixed stride on the way back.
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

variable {d t z v n : Nat}

/-- Relative growth of the hit frame and of the reference line. -/
def beta (d : Nat) := 2*d*d+2
def units (d : Nat) := beta d+2*d
def reach (d t z : Nat) := beta d*z-units d*t

def Clear (d t z : Nat) := units d*t+2≤beta d*z

theorem amount (d : Nat) : 0<units d ∧ 0<beta d := by unfold units beta;omega

theorem limit (p : 0<d) : units d≤Trigger.width d := by
  have b := Nat.le_mul_of_pos_right (Trigger.radix d)
    (show 0<Trigger.radix d by unfold Trigger.radix;omega)
  have e := Nat.mul_le_mul_left d b
  have q : d≤d*d := Nat.le_mul_of_pos_left d p
  rw [show d*Trigger.radix d=64*(d*d) by unfold Trigger.radix;rw [Nat.mul_left_comm]] at e
  unfold Trigger.width units beta
  rw [Nat.mul_assoc 2]
  omega

theorem clear (l : t≤d) (b : d+2≤z) : Clear d t z := by
  have u := Nat.mul_le_mul_left (beta d) b
  have h := Nat.mul_le_mul_left (units d) l
  rw [Nat.mul_add] at u
  have e : units d*d=beta d*d+2*d*d := by rw [units,Nat.add_mul]
  have g : beta d=2*d*d+2 := rfl
  unfold Clear
  omega

theorem together (a : Clear d t z) (b : Clear d v n) :
    Clear d (t+v) (z+n) ∧ reach d (t+v) (z+n)=reach d t z+reach d v n := by
  unfold Clear at *
  unfold reach
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem multiple (a : Clear d t z) (b : Clear d v n) (k : Nat) :
    Clear d (t+v*k) (z+n*k) := by
  induction k with
  | zero => simpa using a
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact (together ih b).1

theorem positive (a : Clear d t z) : 2≤reach d t z := by unfold reach;unfold Clear at a;omega

theorem account (a : Clear d t z) : reach d t z+units d*t=beta d*z := by
  unfold reach;unfold Clear at a;omega

theorem parity (a : Clear d t z) : (reach d t z+1)%2=1 := by
  have t₁ := account a
  unfold units beta at t₁
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 d t,Nat.mul_assoc 2 d d,
    Nat.mul_assoc 2 (d*d) t,Nat.mul_assoc 2 (d*d) z] at t₁
  omega

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
