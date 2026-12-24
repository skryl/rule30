import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedRoute
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowRoute

/-!
The return is a translated later whole row of the original execution.
No data are inserted, no command is supplied and no row is rewritten.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

open Flow.Paths (Point)

variable {M : Machine} {G i : Nat} {x : Row} {p : Point}

/-- The whole later row admits the scaled result with clean rear and the
same periodic stock. This holds at the marker event regardless of whether
the source line adds, deletes, multiplies, divides, or stutters. -/
theorem returned (h : Fits M G) (f : Live x M G i) (s : route x G M.d p) :
    0<p.1 ∧ Live (Flow.Relay.move x p) M G (M.next i) := by
  obtain rfl := (landing h f).mp s
  have g := positive h
  have t := width M
  have a := room h
  refine ⟨advancing g M.pos _ _,?_⟩
  obtain ⟨y,l,B,w,rfl⟩ := f
  let u := stock M G
  let n := M.next i
  let r := Tag.Return.start G (travel M.d i n)
  obtain ⟨b,C,z,m⟩ := Flow.walk w u r
  have zero : Flow.state u 0 r=0 := (Tag.Return.every a t _).1
  have earn : Flow.earned u 0 r=G*travel M.d i n := (Tag.Return.every a t _).2.1
  have sameStock : Flow.after u r=u := by
    dsimp only [r,u,stock]
    rw [aligned M.pos]
    exact Tag.Return.again g _ _ _
  have A : Flow.elapsed u r=30840*(G*travel M.d i n) := (Tag.Return.boundary a t _).1
  have L : Flow.distance u r=45279*(G*travel M.d i n) := (Tag.Return.boundary a t _).2
  rw [zero,earn] at z
  rw [zero,sameStock] at m
  have q := solvent g M.pos i n
  refine ⟨_,_,_,Flow.spending z q,?_⟩
  change Flow.view (Double.config (Flow.ready y l B 0 u) l)
    (30840*(G*travel M.d i n)+15*spent G M.d i n)
    (45279*(G*travel M.d i n))=Double.config (Flow.ready b (l+Flow.distance u r)
      (C+spent G M.d i n) 0 u) (l+Flow.distance u r)
  rw [Flow.later,←A,←L,steps_add,m,Flow.delay z q]

theorem nextGate (h : Fits M G) (f : Live x M G i) (s : route x G M.d p)
    {k : Nat} (l : k≤M.next i) :
    Flow.Paths.tap (Flow.Relay.move x p) (test G k)=(k != M.next i) :=
  index h (returned h f s).2 l

theorem nextAlarm (h : Fits M G) (f : Live x M G i) (s : route x G M.d p) :
    alarm (Flow.Relay.move x p) G ↔ M.done (M.next i) :=
  stops h (returned h f s).2

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
