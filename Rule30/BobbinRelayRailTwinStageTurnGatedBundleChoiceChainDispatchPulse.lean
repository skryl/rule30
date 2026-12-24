import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDispatchStage

/-!
Read physical collision outputs on straight lattices, with no prior trigger.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Dispatch
open Two.Residue (Machine)
open Balanced (Room bank scale beat sampleStage linePort bounded wire channels)

open Flow.Paths (tap)
open Charged.Dual.Collision (near far pairAt)

variable {M : Machine} {G i k a : Nat}

theorem idle (h : Room M G) (g : 2≤G) (l : a<G) (v : k≠i) :
    tap (start M G i) (near (guardAt G k a))=true ∧
    tap (start M G i) (far (guardAt G k a))=true := by
  have e := misses h g l v
  have t := (pairAt (Joint.load (charge G*i) (Balanced.base G i)) (script M G i)
    (sampleStage G k a) (Nat.le_of_lt e)).2
  rw [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt e),Bool.and_false,Bool.and_false] at t
  rw [position h g i k l]
  exact t

theorem fires (h : Room M G) (g : 2≤G) (i : Nat) (l : a<G) :
    tap (start M G i) (near (guardAt G i a))=(Charged.opcode M i != a+1) ∧
    tap (start M G i) (far (guardAt G i a))=decide (a<Charged.opcode M i) := by
  have w := center h g i l
  have d := Balanced.discriminator 0 (charge G*i) (Charged.opcode M i) a
  simp only [Balanced.sampleDate,Balanced.pace,show scale 0=0 from rfl,
    Nat.zero_add,Nat.one_mul,Nat.zero_mul] at d
  have t := (pairAt (k:=date G i a) (Joint.load (charge G*i) (Balanced.base G i))
    (script M G i) (sampleStage G i a) (by rw [w.1,w.2];exact d.1)).2
  rw [date,w.1,w.2,d.2.1,d.2.2] at t
  rw [position h g i i l]
  exact t

end Dispatch

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
