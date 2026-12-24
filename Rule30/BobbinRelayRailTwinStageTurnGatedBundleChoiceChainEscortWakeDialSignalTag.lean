import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignal

/-!
The stop predicate is the low residue bit on every state reached from a valid initial code, including later frozen states.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Dial

namespace Signal
open Two.Ray (Table Label)

variable {m F : Nat}

def machine (u : Table m) := Spine.compile (table u)
def loaded (u : Table m) (F : Nat) (c : Two.Ray.State m) := Spine.encode F (pairedState u c)

def Tagged (M : Machine) (i : Nat) :=
  ∀k,M.done (iterateSource M.next i k) ↔ iterateSource M.next i k%2=1

theorem live (u : Table m) (F : Nat) (c : Two.Ray.State m) :
    (machine u).done (loaded u F c) ↔ Two.stopped u c :=
  (Spine.test (table u) F (pairedState u c)).trans (same u c)

theorem encoded (u : Table m) (F : Nat) (c : Two.Ray.State m) :
    loaded u F c%2=1 ↔ Two.stopped u c := by
  rw [loaded,Spine.encode,Two.Residue.write,Nat.add_mod,Nat.mul_mod,
    show (pad m+1)%2=0 by unfold pad;omega,Nat.zero_mul,Nat.add_zero,Nat.mod_mod]
  dsimp only [pairedState,lift,Two.stopped]
  rw [Nat.add_comm (2*c.pc.val),Nat.add_mul_mod_self_left]
  by_cases h : u c.pc=.halt <;> simp [h]

theorem tagged (u : Table m) (h : Spine.clean F) (c : Two.Ray.State m) :
    Tagged (machine u) (loaded u F c) := by
  intro k
  induction k generalizing c F with
  | zero => exact (live u F c).trans (encoded u F c).symm
  | succ k ih =>
    rw [iterateSource]
    by_cases l : Two.stopped u c
    · have t : (machine u).lookup (loaded u F c)=none := (live ..).mpr l
      rw [show (machine u).next (loaded u F c)=loaded u F c by rw [Machine.next,t]]
      exact ih h c
    have a : (machine u).next (loaded u F c)=loaded u (7*F) (Two.step u c) := by
      rw [machine,loaded,Spine.action _ h _ (fun e => l ((same ..).mp e)),commutes]
      rfl
    rw [a]
    exact ih (Spine.multiply h) _

theorem faithful (u : Table m) (h : Spine.clean F) (c : Two.Ray.State m) :
    Halts (machine u).next (machine u).done (loaded u F c) ↔
      Halts (Two.step u) (Two.stopped u) c :=
  (Spine.faithful (table u) (pairedState u c) h).trans (simulates u c)

end Signal

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
