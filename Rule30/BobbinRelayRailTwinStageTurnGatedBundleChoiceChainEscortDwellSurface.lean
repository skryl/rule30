import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellCausal

/-!
Every attempted return restores an active front. Only the line selects the right amount.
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

variable {d i j m h : Nat} {M : Machine} {x : Row}

theorem speed : Spine.beam 3 1=(370275,543348) ∧ retreat=(370260,543348) := by
  rw [Spine.beam,retreat,Spine.formula,Spine.formula];decide +kernel

theorem required (d i j w r t : Nat)
    (e : (origin d i j w).1*r=(origin d i j w).2*t) (g : 0<d) (z : 0<j) :
    370275*r=543348*t := by
  have a : 0<initialFrame d i j w := by
    have := (long g z w).1
    unfold initialFrame frames
    omega
  let f := initialFrame d i j w
  rw [origin,Spine.beam,Spine.formula,show scale 3-1=13 by decide] at e
  dsimp only at e
  have b : 123360*3*f+15*(13*f)=370275*f := by omega
  change (123360*3*f+15*(13*f))*r=181116*3*f*t at e
  rw [b,Nat.mul_comm 370275,Nat.mul_comm (181116*3),Nat.mul_assoc,Nat.mul_assoc] at e
  exact Nat.eq_of_mul_eq_mul_left a e

theorem balance (d i j w m : Nat) :
    cost d i j w m+(40*w+2*m)=14*frames d i j w m+charge d*i := by
  have t := expense d w
  unfold cost frames
  omega

theorem allReady (f : ready x M i) (j w m : Nat) :
    Trigger.Active (Flow.Relay.move x (place M.d i j w m)) 3
      (Flow.after (tape M) (frames M.d i j w m)) (40*w+2*m) := by
  have e := balance M.d i j w m
  have u := active f (frames M.d i j w m) (b:=cost M.d i j w m) (by omega)
  rw [show 14*frames M.d i j w m+charge M.d*i-cost M.d i j w m=40*w+2*m by omega] at u
  exact u

theorem correctLoad (s : Supported M) (f : ready x M i) (v : i≤j) (l : ¬M.done j) :
    Trigger.Active (Flow.Relay.move x (origin M.d i j (delay M j))) 3
      (Flow.after (tape M) (initialFrame M.d i j (delay M j))) (key M j*length M.d (M.next j)) := by
  rw [origin,Spine.beam,←quantity s v l]
  have a := active f (initialFrame M.d i j (delay M j))
    (b:=(scale 3-1)*initialFrame M.d i j (delay M j)) (by rw [show scale 3-1=13 by decide];omega)
  rw [show scale 3-1=13 by decide] at a ⊢
  rw [show 14*initialFrame M.d i j (delay M j)+charge M.d*i-13*initialFrame M.d i j (delay M j)=
    initialFrame M.d i j (delay M j)+charge M.d*i by omega] at a
  exact a

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
