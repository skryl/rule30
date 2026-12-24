import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalLoad

/-!
The extended patch has the same five-bit clock at its end. Its phase can be fixed independently of the program and input.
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

variable {k i : Nat}

theorem literal (M : Machine) (G : Nat) (v : i≤k) :
    Header (patch M G k i) (place k) (epoch k i) := by
  refine ⟨east M G k i,?_⟩
  intro j t
  have a : j<extent k := by unfold extent Reread.depthAt;omega
  let r := 22*k+10+90
  have h : ∀s<extent k+130,raw k (Chain.seed (bank M G 0+1)) s=
      RingScan.passes (Reread.source false false k 0) (15*r+28) s := fun _ v => if_pos v
  have y : 28+15*offsetAt k i=(15*r+28)+15*(132*k+534-i) := by
    unfold r offsetAt
    omega
  rw [patch,Flow.row,Double.config,RingScan.row,
    show place k=↑(extent k+407 : Nat) by unfold place extent Reread.depthAt last Stage.ray;omega,
    if_neg (by omega),
    show (-(↑(extent k+407 : Nat)-↑j-↑(extent k+407 : Nat)) : Int).toNat=j by omega,
    Flow.ready,Flow.page,Rec.concat,if_pos a,Flow.head,through h _ _ (by omega),y,steps_add,
    RingScan.cancel,epoch,Reread.source,←RingScan.steps_add]
  exact through (n:=5) (fun l e => if_pos (by omega)) _ j t

theorem initialPhase (v : i≤k) (w : i%8=0) (t : k%2=0) : epoch k i%8=7 := by
  unfold epoch
  omega

end Signal

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
