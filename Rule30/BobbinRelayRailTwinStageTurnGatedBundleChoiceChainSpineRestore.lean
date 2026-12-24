import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineGrow

/-!
The whole later row at the line again holds the argument at scale d
and exposes a new copy of exactly the same periodic table.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Spine
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)

variable {M : Machine} {x : Row} {G i : Nat} {p : Point}

theorem restored (h : Room M G) (g : Growing M) (l : ¬M.done i) (v : 2≤G)
    (t : repeatable x M G i) :
    repeatable (Flow.Relay.move x (beam G (travel M i))) M G (M.next i) := by
  obtain ⟨f,n,B,w,rfl⟩ := t
  let k := travel M i
  let r := Balanced.base G k
  let u := bank M G
  obtain ⟨a,C,q,b⟩ := Flow.walk w u r
  have z : Flow.state u 0 r=0 := (Balanced.complete h k).1
  have e : Flow.earned u 0 r=scale G*k := (Balanced.complete h k).2.1
  have next : Flow.after u r=u := Balanced.repeats h (M.next i-i)
  have x₁ : Flow.elapsed u r=30840*(G*(4*k)) := (Balanced.span h k).1
  have x₂ : Flow.distance u r=45279*(G*(4*k)) := (Balanced.span h k).2
  rw [z,e] at q
  rw [z,next] at b
  have paid := release g l v
  refine ⟨_,_,_,Flow.spending q paid,?_⟩
  change Flow.view (Double.config (Flow.ready f n B 0 u) n)
    (30840*(G*(4*k))+15*((scale G-1)*k)) (45279*(G*(4*k)))=
    Double.config (Flow.ready a (n+Flow.distance u r) (C+(scale G-1)*k) 0 u)
      (n+Flow.distance u r)
  rw [Flow.later,←x₁,←x₂,steps_add,b,Flow.delay q paid]

def Live (x : Row) (M : Machine) (G i : Nat) (p : Point) :=
  On G p ∧ repeatable (Flow.Relay.move x p) M G i

theorem advance (h : Room M G) (g : Growing M) (l : ¬M.done i) (v : 2≤G) (f : Live x M G i p) :
    Live x M G (M.next i) (Flow.Paths.join p (beam G (travel M i))) := by
  rw [Live,shift f.1,←Flow.Relay.joined]
  exact ⟨stationary (Balanced.positive h) _,restored h g l v f.2⟩

theorem initial (M : Machine) (G i : Nat) :
    Live (Balanced.inputRow M G (M.d*i)) M G i (0,0) := by
  refine ⟨zero G,?_⟩
  rw [Flow.Relay.move,Flow.startView]
  exact Balanced.loadedRow ..

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
