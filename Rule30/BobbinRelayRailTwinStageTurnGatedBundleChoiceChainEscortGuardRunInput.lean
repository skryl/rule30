import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunStop

/-!
The initial front is a fixed multiple of the input argument. Interleaving the status and command frames doubles the western period and keeps its phase fixed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {i : Nat}

def row (M : Machine) (i : Nat) :=
  Flow.row (Flow.input i) (Flow.extent i) (Flow.bias i) 0
    (Trigger.bank (Trigger.width M.d) (cards M 0))

theorem enter (M : Machine) (i : Nat) :
    Trigger.Active (row M i) (Trigger.width M.d) (cards M 0) i :=
  ⟨_,_,_,Flow.load _,rfl⟩

theorem initial (b : Launch.horizon (Trigger.width M.d)≤i) (e : i%M.d=0) :
    Live (Trigger.home (row M (units M.d*i))) M i := by
  refine ⟨b,_,?_,rfl⟩
  rw [cycle (M:=M) (j:=0) (by simp [e])]
  exact enter M (units M.d*i)

theorem west (M : Machine) (i k : Nat) :
    Trigger.home (row M i) (24021-↑k)=Flow.film (Trigger.bank (Trigger.width M.d) (cards M 0)) 0 k := by
  rw [Trigger.home,Flow.Relay.move,Flow.view,Rule30.run,Int.natCast_zero,Int.add_zero,
    show (24021:Int)-↑k-↑(23614:Nat)=407-↑k by omega]
  exact Trigger.literal (enter M i) _

theorem periodic (h : Trigger.Supports M) (z : Nat) :
    let w := Trigger.width M.d
    let u := Trigger.bank w (cards M 0)
    Flow.film u 0 (Balanced.period w (2*M.d)+z)=Flow.film u 0 z := by
  let w := Trigger.width M.d
  let v := cards M 0
  have a := capacity h 0
  have t := Flow.tailAt (Trigger.bank w v) 0 (Balanced.base w (2*M.d))
  have m := Trigger.complete a (2*M.d)
  have e : Flow.after v (2*M.d)=v := by
    rw [show v=cards M 0 from rfl,after]
    apply cycle
    simp
  rw [(Trigger.span a (2*M.d)).2,m.1,Trigger.offset a,e] at t
  exact congrFun t z

theorem east (M : Machine) (i : Nat) (z : Int) (g : ↑(35800+2932*Flow.length i : Nat)<z) :
    Trigger.home (row M i) z=false := by
  rw [Trigger.home,Flow.Relay.move,Flow.view,Rule30.run,Int.natCast_zero,Int.add_zero,row,
    Flow.row,Double.config,RingScan.blank _ _ (by unfold Flow.extent Reread.depthAt last Stage.ray;omega)]

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
