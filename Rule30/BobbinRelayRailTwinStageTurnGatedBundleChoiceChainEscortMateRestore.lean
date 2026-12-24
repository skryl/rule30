import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateMeeting

/-!
The translated row at the meeting carries the complete new port and a raw halt bit.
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

variable {x : Row} {M : Machine} {j h m k : Nat}

def meeting (M : Machine) (j : Nat) :=
  point M.d false j (Dwell.key M j) (Dwell.delay M j) (count M j)

theorem reserve (f : Port x M j) (e : Dwell.lane h) (s : Bool) (m k : Nat) :
    Trigger.Active (Flow.Relay.move x (point M.d s j h m k)) 3
      (Flow.after (tape M) (pitch M.d*j+atIndex M.d s j h m k)) (gear M.d*(m+k)) := by
  have z := pulseBudget e s M.d m k
  unfold covered at z
  rw [point,hit,Flash.wall,pulse,part,Balanced.sum,atIndex]
  have y := active (b:=14*(shift M.d s*j)+load M.d*j+
    (14*indexAt M.d s h m k-gear M.d*(m+k))) f (shift M.d s*j+indexAt M.d s h m k) (by omega)
  rw [show 14*(shift M.d s*j+indexAt M.d s h m k)+load M.d*j-
    (14*(shift M.d s*j)+load M.d*j+(14*indexAt M.d s h m k-gear M.d*(m+k)))=
    gear M.d*(m+k) by omega] at y
  exact y

theorem restored (f : Port x M j) (s : Supported M) (l : ¬M.done j) :
    Port (Flow.Relay.move x (meeting M j)) M (M.next j) := by
  have y := reserve f (s.2.2 j l).1 false (Dwell.delay M j) (count M j)
  rw [location s l,reset,(enough s l).2,←Nat.mul_assoc,←power] at y
  exact y

theorem result (f : Port x M j) (s : Supported M) (l : ¬M.done j) :
    tap x (Flow.Paths.join (meeting M j) Dwell.pin)=true ↔ M.done (M.next j) := by
  rw [←Balanced.absolute]
  exact status (restored f s l)

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
