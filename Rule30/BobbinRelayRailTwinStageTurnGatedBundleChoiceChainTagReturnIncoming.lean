import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnChain
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnClock
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnFixed

/-!
Begin the readmission with the original fixed eight-rule program.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

open Rule30.DoubleRelay.Bobbin

variable {p : CTS.Program}

theorem incoming (r : Fin p.size) (b : Bool) (w : List Bool) :
    Live (delayed (initial (p:=p) r b w) (base p w.length)) p w.length r b w :=
  ⟨_,_,_,load (p:=p) r b w,resumed (load (p:=p) r b w) _⟩

theorem fixedReturn (r : Fin Track.Fixed.source.size) (b : Bool) (w : List Bool) :
    let p := Track.Fixed.source
    let x := delayed (initial (p:=p) r b w) (base p w.length)
    let s := CTS.next (p:=p) ⟨r,b::w⟩
    let G := range p w.length
    ∀c v,s.tape=c::v →
      (∃k a,Marks x p G k a) ∧ ∀k a,Marks x p G k a →
        Live (next x p G k a) p w.length s.phase c v ∧
        trigger (next x p G k a) 0 G 16 (address (p:=p) s.phase c v) := by
  have h := incoming (p:=Track.Fixed.source) r b w
  intro p x s G c v e
  refine ⟨⟨_,_,emits h e⟩,?_⟩
  intro k a m
  exact ⟨carry h e m,nextTrigger h e m⟩

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
