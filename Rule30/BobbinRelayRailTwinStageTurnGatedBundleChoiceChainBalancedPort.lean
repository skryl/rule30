import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedRoute

/-!
A whole-row invariant across one return. Positive elapsed time and
the ability to test the updated register are part of the theorem.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point)

variable {M : Machine} {G i : Nat} {x : Row} {p : Point}

/-- The arrival supports a complete next invocation with unscaled
front, rear zero and the same western program, on the unmodified orbit. -/
theorem returned (h : Room M G) (f : Active x M G i) (s : route x G M.d p) :
    0<p.1 ∧ Active (Flow.Relay.move x p) M G (M.next i) := by
  obtain rfl := (landing h f).mp s
  have g := positive h
  refine ⟨advancing g M.pos _ _,?_⟩
  obtain ⟨y,l,B,w,rfl⟩ := f
  let u := bank M G
  let n := M.next i
  let k := travel M.d i n
  let r := base G k
  obtain ⟨b,C,z,m⟩ := Flow.walk w u r
  have zero : Flow.state u 0 r=0 := (complete h k).1
  have earn : Flow.earned u 0 r=scale G*k := (complete h k).2.1
  have sameStock : Flow.after u r=u := by
    dsimp only [r,k,u]
    rw [aligned M.pos]
    exact repeats h _
  have A : Flow.elapsed u r=30840*(G*(4*k)) := (span h k).1
  have L : Flow.distance u r=45279*(G*(4*k)) := (span h k).2
  rw [zero,earn] at z
  rw [zero,sameStock] at m
  have q := solvent g M.pos i n
  refine ⟨_,_,_,Flow.spending z q,?_⟩
  rw [arrival]
  change Flow.view (Double.config (Flow.ready y l B 0 u) l)
    (30840*(G*(4*k))+15*spent G M.d i n)
    (45279*(G*(4*k)))=Double.config (Flow.ready b (l+Flow.distance u r)
      (C+spent G M.d i n) 0 u) (l+Flow.distance u r)
  rw [Flow.later,←A,←L,steps_add,m,Flow.delay z q]

theorem nextGate (h : Room M G) (f : Active x M G i) (s : route x G M.d p)
    {k : Nat} (l : k≤M.next i) :
    Flow.Paths.tap (Flow.Relay.move x p) (gate G k)=(k != M.next i) :=
  index h (returned h f s).2 l

theorem nextAlarm (h : Room M G) (f : Active x M G i) (s : route x G M.d p) :
    alarm (Flow.Relay.move x p) G ↔ M.done (M.next i) :=
  stops h (returned h f s).2

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
