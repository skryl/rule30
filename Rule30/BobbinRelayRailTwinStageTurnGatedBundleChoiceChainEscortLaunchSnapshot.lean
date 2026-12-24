import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchEvent

/-!
At each valid launch, every stationary command sample already occurs in its own raw row at a fixed offset from the meeting. The halt bit is the single origin cell itself.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Launch

variable {M : Machine} {G i k D : Nat} {x : Row} {p : Point}

theorem instant (h : Room M G) (f : Live x M G i) (l : wait D≤horizon G) :
    headBit x D=x (408-↑(wait D)) := by
  obtain ⟨y,r,e,g,rfl⟩ := present h f.2
  have w := (lookup D).1
  rw [actual h f l,unchanged h i,←e,←unchanged h r,home,Flow.Relay.move,Flow.view,Rule30.run,
    Int.natCast_zero,Int.add_zero,
    show (408:Int)-↑(wait D)-↑(8702:Nat)=407-↑(8698+D+tag D : Nat)
      by unfold wait;omega,literal g]

def site (p : Point) : Int := ↑p.1+408-↑p.2

theorem vertical (x : Row) (p : Point) (D : Nat) :
    headBit (Flow.Relay.move x p) D=
      Rule30.run x (p.1+wait D) (site p) := by
  rw [headBit,Flow.Relay.move,Flow.resumed,site,Int.add_comm 408]

theorem horizontal (x : Row) (p : Point) (D : Nat) :
    Flow.Relay.move x p (408-↑(wait D))=
      Rule30.run x p.1 (site p-↑(wait D)) := by
  rw [Flow.Relay.move,Flow.view,site]
  congr 1
  omega

theorem packet (h : Room M G) (g : Growing M) (v : 2≤G) (s : 2≤M.d)
    (f : Live x M G i) (r : Meet x G M.d k p) (l : wait D≤horizon G) :
    Rule30.run x (p.1+wait D) (site p)=Rule30.run x p.1 (site p-↑(wait D)) := by
  rw [←vertical,←horizontal]
  exact instant h (history h g v s f r).1 l

theorem available (z : Nat) (r : Meet (installed z) width program.d k p) :
    (Rule30.run (installed z) p.1 (site p)=true ↔
      program.done (iterateSource program.next (input z) k)) ∧
    ∀D,wait D≤horizon width →
      Rule30.run (installed z) (p.1+wait D) (site p)=
        Rule30.run (installed z) p.1 (site p-↑(wait D)) :=
  ⟨atStop supports.1 supports.2.1 supports.2.2.1 supports.2.2.2.1 (live z) r,
    fun _ => packet supports.1 supports.2.1 supports.2.2.1 supports.2.2.2.1 (live z) r⟩

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
