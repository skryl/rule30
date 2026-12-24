import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineScan

/-!
The only unbounded tests are the first low on the forward scan and
the first contact with a single, fixed line on the way back.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 1200
set_option maxHeartbeats 1500000

namespace Chain

namespace Spine
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)

variable {M : Machine} {x : Row} {G i : Nat} {p q : Point}

/-- A scan relative to p followed by the first crossing of the line
through the absolute origin. G and d are the only parameters. -/
def route (x : Row) (G d : Nat) (p q : Point) :=
  ∃ k a z w t,
    let c := offset d z w
    let pos := fun r => Flow.Paths.join p (chase G d a c k r)
    scans (Flow.Relay.move x p) G d k a z w ∧ d+2≤a ∧ 0<c ∧
    (∀r<t,¬ On G (pos r)) ∧ On G (pos t) ∧ q=pos t

def stop (x : Row) (G d : Nat) (p : Point) :=
  Junction.alarm (Flow.Relay.move x p) G d false

theorem stopped (h : Room M G) (v : 2≤G) (f : Live x M G i p) :
    stop x G M.d p ↔ M.done i :=
  Junction.stops h v (show Junction.Live (Flow.Relay.move x p) M G i false from f.2)

theorem result (h : Room M G) (g : Growing M) (v : 2≤G) (f : Live x M G i p) :
    route x G M.d p q ↔
      ¬M.done i ∧ q=Flow.Paths.join p (beam G (travel M i)) := by
  constructor
  · rintro ⟨k,a,z,w,t,s,l,_,_,e,rfl⟩
    obtain ⟨j,rfl,rfl,rfl,rfl⟩ := (sampled h g v f.2).mp s
    obtain rfl := (crossing v l (Balanced.stride h _) f.1).mp e
    exact ⟨j,congrArg (Flow.Paths.join p) (arrives h g j v)⟩
  rintro ⟨j,rfl⟩
  obtain ⟨l,y⟩ := g i j
  refine ⟨i,(Charged.line M i).a,Balanced.weight M i,payment M i,i,
    (sampled h g v f.2).mpr ⟨j,rfl,rfl,rfl,rfl⟩,l,y,?_,?_,?_⟩
  · intro r a
    rw [crossing v l (Balanced.stride h _) f.1]
    exact Nat.ne_of_lt a
  · exact (crossing v l (Balanced.stride h _) f.1).mpr rfl
  exact congrArg (Flow.Paths.join p) (arrives h g j v).symm

theorem returned (h : Room M G) (g : Growing M) (v : 2≤G) (f : Live x M G i p)
    (r : route x G M.d p q) :
    p.1<q.1 ∧ Live x M G (M.next i) q := by
  obtain ⟨l,rfl⟩ := (result h g v f).mp r
  refine ⟨?_,advance h g l v f⟩
  exact Nat.lt_add_of_pos_right (forward (Balanced.positive h) (journey g l).1)

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
