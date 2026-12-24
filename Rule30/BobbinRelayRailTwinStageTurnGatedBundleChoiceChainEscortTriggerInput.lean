import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerEvent

/-!
Installation needs only a finite input between fixed periodic stock and the eastern zero tail. The launch is at physical site 408 on every input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {i : Nat}

def row (M : Machine) (i : Nat) :=
  Flow.row (Flow.input i) (Flow.extent i) (Flow.bias i) 0
    (bank (width M.d) (page M 0))

theorem enter (M : Machine) (i : Nat) :
    Active (row M i) (width M.d) (page M 0) i :=
  ⟨_,_,_,Flow.load _,rfl⟩

theorem initial (b : Launch.horizon (width M.d)≤i) (e : i%M.d=0) :
    Live (home (row M i)) M i := by
  refine ⟨b,_,?_,rfl⟩
  rw [samePage (M:=M) (j:=0) (by simp [e])]
  exact enter M i

theorem west (M : Machine) (i k : Nat) :
    home (row M i) (24021-↑k)=Flow.film (bank (width M.d) (page M 0)) 0 k := by
  rw [home,Flow.Relay.move,Flow.view,Rule30.run,Int.natCast_zero,Int.add_zero,
    show (24021:Int)-↑k-↑(23614:Nat)=407-↑k by omega]
  exact literal (enter M i) _

theorem periodic (h : Supports M) (z : Nat) :
    let w := width M.d
    let u := bank w (page M 0)
    Flow.film u 0 (Balanced.period w M.d+z)=Flow.film u 0 z := by
  let w := width M.d
  let v := page M 0
  have a := capacity h 0
  have t := Flow.tailAt (bank w v) 0 (Balanced.base w M.d)
  have m := complete a M.d
  have e : Flow.after v M.d=v := by
    rw [show v=page M 0 from rfl,shifted]
    apply samePage
    simp
  rw [(span a M.d).2,m.1,offset a,e] at t
  exact congrFun t z

theorem east (M : Machine) (i : Nat) (z : Int) (g : ↑(35800+2932*Flow.length i : Nat)<z) :
    home (row M i) z=false := by
  rw [home,Flow.Relay.move,Flow.view,Rule30.run,Int.natCast_zero,Int.add_zero,row,
    Flow.row,Double.config,RingScan.blank _ _ (by unfold Flow.extent Reread.depthAt last Stage.ray;omega)]

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
