import Rule30.LampStopCarrier29RimQuarterDuetBridgeWildcard
import Rule30.LampStopCarrier29RimQuarterDuetBridgeDecoder

/-! Read only the raw cell one site to the east of a 204-ray
adapter. Every other eastern cell may be arbitrary. The adapter yields
the canonical forty trits and the following 234-ray decoder turns them
into a physical command flag. The whole continuation is preserved. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 99000
set_option maxHeartbeats 550000000
set_option exponentiation.threshold 12000

namespace Adjust.Quarter.Duet.Bridge.Line
open Rearm (West)

def scrub := header.take 18 ++ header

theorem length : scrub.length=102 := rfl

theorem normalized (b : Bool) : ((root b).pass scrub).known.take 40=signal b := by
  revert b
  decide +kernel

variable {x : Row} {n : Nat} {s : RingScan.Tape}

theorem singleCell (e : West x n=line scrub s) :
    Active (frame x 102) (n+204) (x (1-↑n)) s := by
  have g := Guard.through (ps:=scrub) (opening x n 102)
    (by simp [takeFrom,root,length])
  obtain ⟨f,z⟩ := reaches (takeShows x n 102) e
  have y := Guard.fixed g f 40
  rw [normalized,length] at y
  rw [length] at z
  exact ⟨y,z⟩

theorem flag (e : West x n=line scrub (receiver s)) :
    Pair.Signal (frame x 279) (n+438) 0 0 (some (x (1-↑n))) ∧
    West (frame x 279) (n+438)=s := by
  have g := singleCell e
  have z := receive (by omega) g.token g.west
  rw [←Ruler.add] at z
  exact z

end Adjust.Quarter.Duet.Bridge.Line
end Rule30.LampStop.Carrier29.Rim
