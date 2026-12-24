import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalCorrect

/-!
The first record of the adjustment slot has a raw bit distinguishing weight one from every higher weight.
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

variable {M : Machine} {G i k w : Nat}

def mark (G : Nat) := 10389+45279*G

theorem block (b : Bool) (h : 0<w) :
    Flow.block w b 10388=(w != 1) := by
  rcases w with _|_|w
  · omega
  · change bridge 3=false
    decide +kernel
  rw [Flow.block,Choice.copies,show 3+(w+2+1)=w+6 by omega]
  change Twin.selector 3=true
  decide +kernel

theorem arm (h : Room M G) (i : Nat) :
    let q := Balanced.arm G i 1
    Flow.distance (bank M G) q=Flow.distance (bank M G) (Balanced.base G i)+45279*G ∧
    Flow.state (bank M G) 0 q=0 ∧ bank M G q=Balanced.weight M i := by
  have a := Balanced.cleanDirect (h.2 i).1 (Balanced.complete h i) (Balanced.opSlot h i)
  have y := Balanced.one h i (j:=1) (by decide) 0
    (by have := Balanced.positive h;omega)
  rw [Nat.add_zero] at y
  refine ⟨?_,by simpa [Balanced.arm] using a.1,y⟩
  rw [(Tag.Return.motion ..).2,(Tag.Return.motion ..).2,Balanced.arm,Nat.mul_one,
    a.2.2,(Balanced.complete h i).2.2]
  omega

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
