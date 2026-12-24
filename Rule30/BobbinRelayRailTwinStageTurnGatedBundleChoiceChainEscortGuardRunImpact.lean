import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunScan

/-!
The data path reaches the actual moving disturbance. Until the scan reaches the input argument, every adjacent candidate is high on both sides.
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

variable {M : Machine} {x : Row} {i t z : Nat}

theorem placed (x : Row) (p : Point) :
    guard (Trigger.home x) (Flow.Paths.join p localGate)=guard (Flow.Relay.move x p) gate := by
  rw [guard,guard,Trigger.home,Balanced.absolute,Balanced.absolute,Balanced.absolute,Balanced.absolute]
  apply Prod.ext <;> dsimp only <;> apply congrArg (tap x) <;> apply Prod.ext <;>
    dsimp only [Flow.Paths.join,localGate,gate] <;> omega

theorem wallState (h : Trigger.Supports M)
    (f : Trigger.Active x (Trigger.width M.d) (cards M i) (units M.d*i)) (l : t≤i) (z : Nat) :
    Trigger.Active (Flow.Relay.move x (wall (Trigger.width M.d) M.d t z))
      (Trigger.width M.d) (Flow.after (cards M i) (reach M.d t z+1))
      (units M.d*(i-t)) := by
  rw [wall,←Tandem.shape]
  apply Trigger.fresh (capacity h i) f (Nat.le_add_right _ _)
  have e := Nat.mul_le_mul_left (units M.d) l
  rw [Tandem.cycle,Nat.add_mul (Tandem.cost _),Nat.mul_sub]
  omega

theorem reports (h : Trigger.Supports M) (f : Live x M i)
    (c : Clear M.d t z) (l : t≤i) :
    let w := Flow.after (cards M i) (reach M.d t z+1) 0
    guard x (testAt (Trigger.width M.d) M.d t z)=
      if t=i then ((w==0),(w==1)) else (true,true) := by
  obtain ⟨_,y,p,rfl⟩ := f
  have v : Flow.after (cards M i) (reach M.d t z+1) 0≤1 := by
    rw [Flow.after,Nat.zero_add,cards,parity c,if_neg (by decide),status]
    exact (show ∀b : Bool,b.toNat≤1 by decide) _
  have e : Trigger.Fits (Trigger.width M.d) (Flow.after (cards M i) (reach M.d t z+1)) :=
    fun k => capacity h i _
  have b : units M.d*(i-t)=0 ↔ t=i := by
    rw [Nat.mul_eq_zero]
    have u := (amount M.d).1
    omega
  dsimp only
  rw [testAt,placed,contact e (wallState h p l z) v]
  by_cases s : t=i
  · rw [if_pos (b.mpr s),if_pos s]
  rw [if_neg (mt b.mp s),if_neg s]

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
