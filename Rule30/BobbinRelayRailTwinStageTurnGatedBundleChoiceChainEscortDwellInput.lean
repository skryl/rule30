import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellHalt

/-!
All programs use the same format. Only the initial front size varies with the input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {i : Nat}

def row (M : Machine) (n : Nat) :=
  Flow.row (Flow.input n) (Flow.extent n) (Flow.bias n) 0 (Trigger.bank 3 (tape M))

def source (M : Machine) (i : Nat) := row M (charge M.d*i)

theorem prepared (M : Machine) (i : Nat) : ready (source M i) M i :=
  ⟨_,_,_,Flow.load _,rfl⟩

theorem west (M : Machine) (i k : Nat) :
    source M i (407-↑k)=Flow.film (Trigger.bank 3 (tape M)) 0 k :=
  Trigger.literal (prepared M i) _

theorem periodic (M : Machine) (z : Nat) :
    let u := Trigger.bank 3 (tape M)
    Flow.film u 0 (Balanced.period 3 (charge M.d)+z)=Flow.film u 0 z := by
  have a := fits M
  have t := Flow.tailAt (Trigger.bank 3 (tape M)) 0 (Balanced.base 3 (charge M.d))
  have m := Trigger.complete a (charge M.d)
  rw [(Trigger.span a (charge M.d)).2,m.1,Trigger.offset a,repeated] at t
  exact congrFun t z

theorem east (M : Machine) (i : Nat) (z : Int)
    (g : ↑(12186+2932*Flow.length (charge M.d*i) : Nat)<z) :
    source M i z=false := by
  rw [source,row,Flow.row,Double.config,RingScan.blank _ _ (by
    unfold Flow.extent Reread.depthAt last Stage.ray;omega)]

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
