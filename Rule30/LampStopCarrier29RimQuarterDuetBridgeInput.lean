import Rule30.LampStopCarrier29RimQuarterDuetBridgeBank
import Rule30.LampStopCarrier29RimQuarterDuetBridgeTap

/-! At a chosen lower bound on the initial count, expose the
residual on the working rays with a specified adjacent tape. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
open Rearm (Machine West)

def arrange (d : Bool) (j : Nat) (s : RingScan.Tape) :=
  mount d (Sensor.install false d j s)

structure Contact (x : Row) (n r : Nat) (b : Bool) (s : RingScan.Tape) : Prop where
  working : Tap.Working x n r b
  west : West (frame x 8) (n+11)=s

variable {x : Row} {n r j : Nat} {d : Bool} {s : RingScan.Tape}

theorem initialCue (h : Machine x n (code d r) (arrange d j s)) :
    Cue (frame x (base d)) (n+9717) r (!d) true (Sensor.seed false j) := by
  obtain ⟨_,u,w⟩ := attached (s:=Sensor.install false d j s) h
  obtain ⟨l,e,b,_⟩ := coding d r
  have g := cue u (Sensor.prepared u (by omega) w).1 l
  rwa [e,b] at g

theorem contact (h : Machine x n (code d r) (arrange d j s)) (l : j≤r) :
    Contact (frame x (date d j)) (n+9717) (r-j) (!d) s := by
  have v := Cue.wait (initialCue h) l
  rw [Sensor.returnSeed,←Ruler.add] at v
  obtain ⟨_,u,w⟩ := attached (s:=Sensor.install false d j s) h
  have z := (Sensor.relay u (by omega) w (by rw [(coding _ _).1];omega)
    (by intro h;contradiction)).1
  rw [Ruler.add] at z
  exact ⟨v,z⟩

end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
