import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashRoute

/-!
The reference contact restores the full physical front. Earlier samples remain 11 up to the next impact.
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

open GuardRun (guard)
variable {M : Machine} {d i j t z : Nat} {x : Row}

theorem restored (f : ready x M i) (l : i≤j) :
    Trigger.Active (Flow.Relay.move x (launch M.d i j)) 3 (Flow.after (tape M) (startFrame M.d i j))
      (units M.d*j) := by
  rw [launch,Spine.beam,←Tandem.shape]
  apply Trigger.fresh (fits M) f (Nat.le_add_right _ _)
  rw [Tandem.cycle,Nat.add_mul,show scale 3=14 by decide]
  have := total (d:=M.d) l
  omega

theorem before (f : ready x M i) (l : i≤j) (a : t<j) (z : Nat) :
    guard x (Flow.Paths.join (launch M.d i j) (test M.d t z))=(true,true) := by
  let v := Flow.after (tape M) (startFrame M.d i j)
  have u : Trigger.Fits 3 v := fun k => fits M _
  have e := restored f l
  have b := Nat.mul_lt_mul_of_pos_left a (drift M.pos).2.2.1
  let R := reach M.d t z
  let n := units M.d*j-units M.d*t
  have w : Trigger.Active
      (Flow.Relay.move (Flow.Relay.move x (launch M.d i j)) (wall R (units M.d*t)))
      3 (Flow.after v R) n := by
    rw [wall,←Tandem.shape]
    apply Trigger.fresh u e (Nat.le_add_right _ _)
    rw [Tandem.cycle,Nat.add_mul,show scale 3=14 by decide]
    unfold n
    omega
  have y : Trigger.Fits 3 (Flow.after v R) := fun k => u _
  have h : Flow.after v R 0≤1 := by have := y 0;omega
  rw [test,atGate,←GuardRun.raw,←GuardRun.raw,GuardRun.contact y w h,if_neg (by unfold n;omega)]

theorem impact (l : i≤j) (a : clear d j z) :
    Flow.Paths.join (launch d i j) (test d j z)=strike d i z := by
  have e := total (d:=d) l
  unfold clear at a
  rw [launch,Spine.beam,test,atGate,←Balanced.associating,wall,Balanced.sum,
    strike,atGate,wall,show scale 3=14 by decide]
  unfold frame reach at *
  congr 2 <;> omega

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
