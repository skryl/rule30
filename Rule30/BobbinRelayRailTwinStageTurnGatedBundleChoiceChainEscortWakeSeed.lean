import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeSource

/-!
The very first stationary pair window already determines the initial register. All later ones can be decoded in consecutive pairs.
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

variable {M : Machine} {x : Row} {G i k n N : Nat} {p b : Point}

def gain (G d : Nat) := 2*speed G d-15*d
def initial (G d N : Nat) (a : Tape) := estimate a (length G d) N/gain G d

theorem magnitude (h : Room M G) (i : Nat) :
    let b := bell (0,0) G M.d i
    b.2-b.1=gain G M.d*i := by
  have e := congrArg (·*(2*i)) (stride h).2.2
  dsimp only at e
  rw [Nat.add_mul,Nat.mul_left_comm (speed G M.d) 2] at e
  dsimp only [bell,Flow.Paths.join]
  rw [checkPoint,(frame ..).1,(frame ..).2,gain,Nat.sub_mul,
    Nat.mul_assoc 2,Nat.mul_assoc 15 M.d]
  omega

theorem capture (h : Room M G) (f : repeatable x M G i)
    (u : knocks x G M.d (0,0) b) (l : b.1≤N) :
    initial G M.d N (station x b.1)=i := by
  obtain ⟨t,s,v⟩ := u
  obtain ⟨j,y,rfl⟩ := clockTurn.mp s
  dsimp only [Flow.Relay.move] at y
  rw [Flow.startView] at y
  rw [(ready h f).mp y] at v
  change bell (0,0) G M.d i=b at v
  subst b
  have a : Active (Flow.Relay.move x (bell (0,0) G M.d i)) M G 0 := by
    rw [bell,checkPoint,←Flow.Relay.joined]
    have e : Flow.Relay.move x (0,0)=x := Flow.startView _
    rw [e]
    exact present h f _
  have p := drift h
  rw [initial,exactRange h a (firstBell h i) l,magnitude h,
    Nat.mul_div_cancel_left _ (show 0<gain G M.d by unfold gain;omega)]

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
