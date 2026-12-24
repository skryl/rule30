import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismImage

/-!
Exact raw readings in each mode.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

variable {c : Nat} {k : Fin 19} {h : Fin 6} {x : Row} {s : State} {p : Point}

theorem guards (x : Row) (y : Here c (.gate k) p s) :
    sense (turn x c) s=GuardRun.guard x (Flow.Paths.join p GuardRun.gate) := by
  obtain ⟨r,t,rfl,_,rfl⟩ := y
  change GuardRun.guard (turn x c) (Flow.Paths.join (Tandem.point 3 r t) GuardRun.gate)=_
  rw [turn,GuardRun.guard,GuardRun.guard,Balanced.absolute,Balanced.absolute]
  simp only [Balanced.associating]

theorem pinWait (x : Row) (y : Here c (.wait k) p s) :
    sense (turn x c) s=(Beacon.high x p,false) := by
  obtain ⟨r,t,rfl,_,rfl⟩ := y
  change (tap (Flow.Relay.move x (pivot c)) (Flow.Paths.join (Tandem.point 3 r t) Dwell.pin),false)=_
  rw [Balanced.absolute,Beacon.high,Balanced.associating]

theorem pinHear (x : Row) (y : Here c (.hear h) p s) :
    sense (turn x c) s=(Beacon.high x p,false) := by
  obtain ⟨r,t,rfl,_,rfl⟩ := y
  change (tap (Flow.Relay.move x (pivot c)) (Flow.Paths.join (Tandem.point 3 r t) Dwell.pin),false)=_
  rw [Balanced.absolute,Beacon.high,Balanced.associating]

theorem other (x : Row) (y : Here c .back p s) :
    sense (turn x c) s=(tap (turn x c) (mirror (down c p)),false) := by
  obtain ⟨r,t,rfl,_,rfl⟩ := y
  have a : down c (Flow.Paths.join (pivot c) (Tandem.point 3 r t))=Tandem.point 3 r t := by
    simp [down,Flow.Paths.join,pivot,Nat.add_sub_cancel_left]
  rw [a,reflect]
  rfl

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
