import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchFrame

/-!
Ordinary Rule 30 at the shifted start cell directly reports the phase. Phase zero also restores the complete active program and remaining argument.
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

namespace Catch
open Flow.Paths (join)

open Tandem (point)

variable {M : Machine} {x : Row} {G i r t n : Nat}

def shore (x : Row) (G : Nat) := Flow.Relay.move x (0,mark G)

theorem atCell (x : Row) (G : Nat) : shore x G 408=x (408-↑(mark G)) := by
  simp [shore,Flow.Relay.move,Flow.view,Rule30.run]

theorem moves (x : Row) (G : Nat) (p : Point) :
    Flow.Relay.move (shore x G) p=shore (Flow.Relay.move x p) G := by
  rw [shore,shore,Flow.Relay.joined,Flow.Relay.joined]
  rw [show Flow.Paths.join (0,mark G) p=Flow.Paths.join p (0,mark G) by simp [Flow.Paths.join,Nat.add_comm]]

theorem fresh (h : Room M G) (f : Active x M G i) (l : Tandem.cost G*r≤t)
    (m : t+n=Tandem.cycle G*r+i) :
    Tag.Return.Fresh (Flow.Relay.move x (point G r t)) (shifted M G r) n := by
  obtain ⟨b,L,B,z,rfl⟩ := f
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Tandem.cycle,Nat.add_mul] at m
  have pay : a+n=i+scale G*r := by omega
  let k := Balanced.base G r
  let u := bank M G
  obtain ⟨e,C,w,y⟩ := Flow.walk z u k
  have b₁ : Flow.state u 0 k=0 := (Balanced.complete h r).1
  have b₂ : Flow.earned u 0 k=scale G*r := (Balanced.complete h r).2.1
  have x₁ : Flow.elapsed u k=30840*(G*(4*r)) := (Balanced.span h r).1
  have x₂ : Flow.distance u k=45279*(G*(4*r)) := (Balanced.span h r).2
  rw [b₁,b₂] at w
  rw [b₁] at y
  rw [Tandem.shape]
  refine ⟨_,_,_,Flow.spending w pay,?_⟩
  change Flow.view (Double.config (Flow.ready b L B 0 u) L)
    (30840*(G*(4*r))+15*a) (45279*(G*(4*r)))=
    Double.config (Flow.ready e (L+Flow.distance u k) (C+a) 0 (Flow.after u k)) (L+Flow.distance u k)
  rw [Flow.later,←x₁,←x₂,steps_add,y,Flow.delay w pay]

theorem atFrame (h : Room M G) (g : Growing M) (f : Active x M G i)
    (l : Tandem.cost G*r≤t) (m : t+n=Tandem.cycle G*r+i) :
    let y := Flow.Relay.move x (point G r t)
    Flow.Relay.move (shore x G) (point G r t) 408=(r%M.d != 0) ∧
    (r%M.d=0 → Active y M G n) := by
  have a := fresh h f l m
  dsimp only
  rw [moves,atCell]
  refine ⟨lamp h g a,?_⟩
  intro e
  exact Tandem.restore h f l m (Nat.dvd_of_mod_eq_zero e)

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
