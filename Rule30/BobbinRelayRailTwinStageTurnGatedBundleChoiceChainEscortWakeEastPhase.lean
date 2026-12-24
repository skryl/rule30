import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastPulse

/-!
Keep the synchronizing word available at every tick, allowing the marker to drift west indefinitely.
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

namespace East
open Rule30.TrackFront.Wake (Tile Key mass trim margin)

variable {M : Machine} {x : Row} {G i j k : Nat}

theorem position (h : Room M G) (x : Row) (j t : Nat) (a : Int) :
    Rule30.run (row x G M.d 0 j) t a=
      Rule30.run x (duration G M.d*j+t) (a-↑(speed G M.d*j:Nat)) := by
  have e := congrArg (·*j) (stride h).2.2
  dsimp only at e
  rw [Nat.add_mul] at e
  rw [row,Flow.Relay.move,Flow.resumed,(frame ..).1,(frame ..).2,
    Nat.mul_zero,Nat.zero_add,show a+↑(duration G M.d*j)-↑(length G M.d*j)=
      a-↑(speed G M.d*j:Nat) by omega]

theorem witnessAt (h : Room M G) (f : Active x M G 0)
    (t : Nat) (l : t≤duration G M.d*k) :
    ∃a : Int,408-↑(2*length G M.d:Nat)-53-↑(speed G M.d*k:Nat)≤a ∧
      a≤405 ∧ Key (Rule30.run x t) a := by
  let j := t/duration G M.d
  let u := t%duration G M.d
  have e : duration G M.d*j+u=t := Nat.div_add_mod ..
  have c := (stride h).1
  have d : j≤k := Nat.le_of_mul_le_mul_left (show duration G M.d*j≤duration G M.d*k by omega) c
  have b := Nat.mul_le_mul_left (speed G M.d) d
  obtain ⟨a,r,v,y⟩ := anchor h (present h f j) u (Nat.le_of_lt (Nat.mod_lt _ c))
  refine ⟨a-↑(speed G M.d*j:Nat),by omega,by omega,?_⟩
  rw [Key,position h,position h,position h,e] at y
  rwa [Key,show a-↑(speed G M.d*j)+1=a+1-↑(speed G M.d*j) by omega,
    show a-↑(speed G M.d*j)+2=a+2-↑(speed G M.d*j) by omega]

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
