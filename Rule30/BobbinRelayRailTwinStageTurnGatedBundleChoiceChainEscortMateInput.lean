import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateOrbit

/-!
Inputs are finite patches between fixed periodic backgrounds. The left period is independent of the aligned initial argument.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

variable {M : Machine} {i : Nat}

def row (M : Machine) (n : Nat) :=
  Flow.row (Flow.input n) (Flow.extent n) (Flow.bias n) 0 (Trigger.bank 3 (tape M))

def source (M : Machine) (i : Nat) := row M (load M.d*i)

theorem initial (M : Machine) (i : Nat) : Trigger.Active (source M i) 3 (tape M) (load M.d*i) :=
  ⟨_,_,_,Flow.load _,rfl⟩

theorem cycleTape (M : Machine) (k : Nat) :
    Flow.after (tape M) (period M.d*k)=tape M := by
  rw [←Nat.zero_add (period M.d*k),shiftTape]
  rfl

theorem prepared (e : i%M.d=0) : Port (source M i) M i := by
  have y := Nat.mod_add_div i M.d
  rw [e,Nat.zero_add] at y
  have z : pitch M.d*i=period M.d*(i/M.d) := by
    rw [period,Nat.mul_assoc,y]
  rw [Port,z,cycleTape]
  exact initial ..

theorem west (M : Machine) (i k : Nat) :
    source M i (407-↑k)=Flow.film (Trigger.bank 3 (tape M)) 0 k :=
  Trigger.literal (initial M i) _

theorem westPeriod (M : Machine) (z : Nat) :
    let u := Trigger.bank 3 (tape M)
    Flow.film u 0 (Balanced.period 3 (period M.d)+z)=Flow.film u 0 z := by
  have a := fits M
  have t := Flow.tailAt (Trigger.bank 3 (tape M)) 0 (Balanced.base 3 (period M.d))
  have m := Trigger.complete a (period M.d)
  have y := cycleTape M 1
  rw [Nat.mul_one] at y
  rw [(Trigger.span a (period M.d)).2,m.1,Trigger.offset a,y] at t
  exact congrFun t z

theorem east (M : Machine) (i : Nat) (z : Int)
    (g : ↑(12186+2932*Flow.length (load M.d*i) : Nat)<z) :
    source M i z=false := by
  rw [source,row,Flow.row,Double.config,RingScan.blank _ _ (by
    unfold Flow.extent Reread.depthAt last Stage.ray;omega)]

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
