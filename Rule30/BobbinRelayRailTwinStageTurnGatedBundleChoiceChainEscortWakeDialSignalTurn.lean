import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalFixed

/-!
Clock turns land in one of two phases separated by four ticks. A raw moving cell carries the corresponding Boolean at the instant of the turn.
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

variable {M : Machine} {x : Row} {G i k : Nat} {p b : Point} {u : Nat} {e : Int}

def Aligned (M : Machine) (G i : Nat) :=
  Tagged M i ∧ i%2=0 ∧ (check G M.d i).1%8=0 ∧ spacing G M.d%8=4

theorem sync (z : Nat) : Aligned program width (input z) := by
  refine ⟨marked z,initial z,?_,?_⟩
  · rw [checkPoint,(frame ..).1,scaleAt.1,scaleAt.2]
    have := initial z
    have w : duration 4764312578 8628%8=4 := by decide +kernel
    rw [Nat.add_mod,Nat.mul_mod (duration ..),w]
    omega
  rw [scaleAt.1,scaleAt.2]
  decide +kernel

theorem phaseAt (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (z : Aligned M G i) (r : Visit x G M.d k p) :
    (start M G i k p).1%8=4*(iterateSource M.next i k%2) := by
  induction r with
  | first =>
    simpa only [start,bell,Flow.Paths.join,Nat.zero_add,iterateSource,z.2.1,Nat.mul_zero]
      using z.2.2.1
  | @next k p w r a b ih =>
    have y := ((position h g v (history h g v f r).1).mp ⟨a,b⟩).1
    have t : iterateSource M.next i k%2≠1 := fun l => y ((z.1 k).mpr l)
    rw [consecutive h g v f r (Visit.next r a b),Flow.Paths.join,step,
      Nat.add_mod,ih,Nat.mul_mod (spacing ..),z.2.2.2]
    omega

theorem observes (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (z : Aligned M G i) (a : Header x e u) (l : u%8=7)
    (r : Visit x G M.d k p) (y : knocks x G M.d p b) :
    ray x (e-4) b.1=false ↔ M.done (iterateSource M.next i k) := by
  have t := phaseAt h g v f z r
  rw [(only h g v f r).mp y] at t
  rw [(clock a _).2,fourth,z.1 k]
  simp only [decide_eq_false_iff_not]
  omega

end Signal

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
