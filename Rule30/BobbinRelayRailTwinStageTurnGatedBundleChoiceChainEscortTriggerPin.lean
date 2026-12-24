import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerFrame

/-!
A single fixed physical cell identifies each possible instruction. Rays before the chosen address see an adapter zero. Later rays see the empty plate bit. Exactly the chosen ray sees the occupied plate bit.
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
open Launch (guide flight)
open Spine (Growing)

variable {u : Flow.Program} {G j : Nat}

def station (j : Nat) := 23613+21796*j

theorem early (d : Nat) : Flow.block d false 1817=false := by
  change Choice.bits.testBit 502=false
  decide +kernel

theorem mark (d : Nat) (b : Bool) : Flow.block d b 130=b := by
  change (Bundle.plate b).testBit 130=b
  cases b <;> decide +kernel

theorem probe (a : Flow.Program) (r k : Nat) (l : k<21796) :
    Flow.film a 0 (Flow.distance a r+k)=
      Flow.block (a r) (Flow.state a 0 r != 0) k := by
  have e := congrFun (Flow.tailAt a 0 r) k
  have b : Flow.after a r 0=a r := by rw [Flow.after,Nat.zero_add]
  rw [drop] at e
  rw [e,Flow.splitFilm,b,Flow.emit,Rec.concat,if_pos (by unfold Flow.size Chain.span;omega)]

theorem pin (h : Fits G u) (l : j+2≤G) :
    Flow.film (bank G u) 0 (station j)=(j==u 0) := by
  obtain ⟨a,_,b⟩ := atRank (complete h 0) (start h 0) (j+1) (by omega)
  simp only [Balanced.base,Nat.mul_zero,Nat.zero_add] at a b
  have e := (Tag.Return.motion (bank G u) (j+1)).2
  rw [b] at e
  by_cases t : j<u 0
  · rw [used,if_neg (by omega)] at e
    rw [show station j=Flow.distance (bank G u) (j+1)+1817 by unfold station;omega,
      probe _ _ _ (by decide),a,rear,if_neg (by omega),show ((0:Nat) != 0)=false from rfl,early,beq_eq_false_iff_ne.mpr (by omega)]
  rw [used,if_pos (by omega)] at e
  rw [show station j=Flow.distance (bank G u) (j+1)+130 by unfold station;omega,
    probe _ _ _ (by decide),mark,a,rear]
  by_cases s : j=u 0
  · rw [if_pos (by omega),beq_iff_eq.mpr s];rfl
  rw [if_neg (by omega),beq_eq_false_iff_ne.mpr s]
  rfl

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
