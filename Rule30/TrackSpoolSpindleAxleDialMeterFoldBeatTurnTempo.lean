import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseClock
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseWrite

/-!
A different eastern clock alternates signed updates with holds. Each
hold conditionally reverses the direction of the next update according
to the parity of the retained two-bit value.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Packet (agree)
open Weighted (chunk)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

def op (s : Pulse.State) : Pulse.State := {s.write with en := !s.en}
def seed (s : Pulse.State) :=
  (if s.en then 0x4cfeb1c735d8 else 0x4cfeb1c737a8)+4*(!s.lo).toNat+
    2*(!(s.dir ^^ (s.lo && !s.en))).toNat+(!(s.hi ^^ (s.lo && s.en))).toNat
def gap (s : Pulse.State) (r v : Bool) := s.en && r && !v
def bits (s : Pulse.State) (r v : Bool) :=
  let g := gap s r v
  16*s.en.toNat+8*g.toNat+4*(s.lo ^^ g).toNat+2*(s.dir ^^ (g && s.lo)).toNat+s.hi.toNat

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
