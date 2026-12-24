import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateGeometry

/-!
The actual first high selects the unique waiting endpoint and starts periodic return pulses.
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

variable {d h : Nat} {s : Bool}

theorem beginAt (e : Dwell.lane h) (d : Nat) (s : Bool) :
    Flow.Paths.join (Flash.wall h 0) (runIn d s h)=mark d s h 1 := by
  have a := spacing s e
  have b := rates s e d
  have v : Flash.wall h 0=part d h 0 := by simp [Flash.wall,part]
  rw [v,runIn,combine (by unfold covered;omega)
    (by unfold covered spread;rw [Nat.mul_one];omega),mark,offset,Nat.mul_one]
  rw [Nat.add_sub_of_le (by omega),Nat.zero_add]

theorem nextMark (e : Dwell.lane h) (d : Nat) (s : Bool) (m : Nat) :
    Flow.Paths.join (mark d s h m) (again d s h)=mark d s h (m+1) := by
  have b := rates s e d
  rw [mark,again,combine (markBudget e s ..) (by unfold covered spread;rw [Nat.mul_one];omega),
    mark,offset,offset,Nat.mul_succ]
  congr 1;omega

theorem endAt (e : Dwell.lane h) (d : Nat) (s : Bool) (m : Nat) :
    Flow.Paths.join (mark d s h m) (exitTo d s h)=pulse d s h m 1 := by
  have a := spacing s e
  have b := rates s e d
  rw [mark,exitTo,combine (markBudget e s ..)
    (by unfold covered;rw [Nat.mul_one];omega),pulse,indexAt,offset,spread,Nat.mul_succ,Nat.add_mul]
  congr 1;omega

theorem nextPulse (e : Dwell.lane h) (d : Nat) (s : Bool) (m k : Nat) :
    Flow.Paths.join (pulse d s h m k) (retreat d s h)=pulse d s h m (k+1) := by
  have b := rates s e d
  rw [pulse,retreat,combine (pulseBudget e s ..)
    (by unfold covered;rw [Nat.mul_one];omega),pulse,indexAt,indexAt,
    ←Nat.add_assoc m k 1,Nat.mul_succ,←Nat.add_assoc]

theorem delayBit {M : Machine} {x : Row} {j m : Nat} (f : Port x M j) (s : Bool)
    (l : ¬M.done j) (e : Dwell.lane h) (a : 0<m) (b : m<1152*M.d) :
    tap x (Flow.Paths.join (Flow.Paths.join (hit M.d s j) (mark M.d s h m)) Dwell.pin)=true ↔
    m=Dwell.delay M j ∧ h=Dwell.key M j := by
  rw [mark,part,hear f s (Nat.sub_le _ _),marker M e s a b,and_iff_right l]

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
