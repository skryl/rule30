import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRun

/-!
Alternate the full instruction addresses with a one-bit stopping flag. Every pair of frames has identical width, gain and timing.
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

variable {M : Machine} {i j r : Nat}

def status (M : Machine) (i : Nat) := (Trigger.card M i==0).toNat

def cards (M : Machine) (i : Nat) : Flow.Program := fun r =>
  if r%2=0 then Trigger.card M (r/2+i) else status M (r/2+i)

theorem capacity (h : Trigger.Supports M) (i : Nat) :
    Trigger.Fits (Trigger.width M.d) (cards M i) := by
  intro r
  rw [cards]
  split
  · exact Trigger.capacity h i (r/2)
  have z := Nat.mul_pos M.pos (Nat.mul_pos
    (show 0<Trigger.radix M.d by have := M.pos;unfold Trigger.radix;omega)
    (show 0<Trigger.radix M.d by have := M.pos;unfold Trigger.radix;omega))
  unfold status Trigger.width
  cases Trigger.card M (r/2+i)==0 <;> simp <;> omega

theorem cycle (e : i%M.d=j%M.d) : cards M i=cards M j := by
  funext k
  have u := congrFun (Trigger.samePage e) (k/2)
  rw [Trigger.page,Trigger.page] at u
  rw [cards,cards,status,status,u]

theorem after (M : Machine) (i j : Nat) :
    Flow.after (cards M i) (2*j)=cards M (j+i) := by
  funext k
  rw [Flow.after,cards,cards,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),
    Nat.add_assoc]

theorem odd {m : Nat} (e : r+2*i=2*j+1+2*M.d*m) :
    Flow.after (cards M i) r 0=status M j := by
  rw [Nat.mul_assoc] at e
  have y : (r/2+i)%M.d=j%M.d := by
    rw [show r/2+i=j+M.d*m by omega,Nat.add_mul_mod_self_left]
  rw [Flow.after,Nat.zero_add,cards,if_neg (by omega),status,status,Trigger.sameCard y]

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
