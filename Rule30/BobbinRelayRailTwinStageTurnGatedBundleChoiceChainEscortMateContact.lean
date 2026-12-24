import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMatePort

/-!
Two independent first splits each expose the same live key.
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

variable {M : Machine} {x : Row} {j k r b : Nat}

def out (d : Nat) (s : Bool) := Flash.wall (shift d s) (load d)
def hit (d : Nat) (s : Bool) (j : Nat) :=
  Flash.wall (shift d s*j) (load d*j)

theorem advance (d : Nat) (s : Bool) (k : Nat) :
    Flow.Paths.join (hit d s k) (out d s)=hit d s (k+1) := by
  rw [out,hit,hit,Flash.add,Nat.mul_succ,Nat.mul_succ]

theorem split (f : Port x M j) (s : Bool) (a : k≤j) :
    GuardRun.guard x (Flow.Paths.join (hit M.d s k) GuardRun.gate)=(true,true) ↔ k<j := by
  have v := Nat.mul_le_mul_left (load M.d) a
  have u : 0<load M.d := by have := size M.pos;omega
  rw [hit,Flash.wall,guard f _ (by omega),Nat.add_lt_add_iff_left,Nat.mul_lt_mul_left u]

theorem sameProgram (M : Machine) (j : Nat) (s : Bool) (r : Nat) :
    tape M (pitch M.d*j+(shift M.d s*j+r))=tape M (pitch M.d*j+r) := by
  cases s
  · simp [shift]
  have e := congrFun (shiftTape M (pitch M.d*j+r) j) 0
  rw [Flow.after,Flow.after,Nat.zero_add,Nat.zero_add] at e
  rw [shift,if_pos rfl,show pitch M.d*j+(period M.d*j+r)=pitch M.d*j+r+period M.d*j by omega]
  exact e

theorem hear (f : Port x M j) (s : Bool) (v : b≤14*r) :
    tap x (Flow.Paths.join (Flow.Paths.join (hit M.d s j) (beat 3 r b)) Dwell.pin)=
      (1==tape M (pitch M.d*j+r)) := by
  rw [hit,Flash.wall,Balanced.sum,lamp f _ (by omega),sameProgram]

theorem headerBit (f : Port x M j) (s : Bool) (l : ¬M.done j) {h : Nat} (e : Dwell.lane h) :
    tap x (Flow.Paths.join (Flow.Paths.join (hit M.d s j) (Flash.wall h 0)) Dwell.pin)=true ↔
    Dwell.key M j=h := by
  have z := Dwell.bounds e
  rw [Flash.wall,hear f s (by omega),firstRead (by omega),pattern,if_neg (by omega)]
  simp [mt (Trigger.zero M j).mp l]

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
