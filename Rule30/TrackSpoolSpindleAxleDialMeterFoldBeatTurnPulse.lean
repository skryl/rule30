import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnLive

/-!
A five-site control two rays farther east. In physical west-to-east
order, high, direction, low, zero, enable. Each enable pulse writes
a signed binary counter. The incoming q2 affects the enable itself.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Packet (Has agree evolve)
open Weighted (chunk)
open Ruler (frame)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

structure State where
  en : Bool
  lo : Bool
  dir : Bool
  hi : Bool
deriving DecidableEq, Repr

def State.value (s : State) := s.lo.toNat + 2*s.hi.toNat
def State.bits (s : State) := 16*s.en.toNat+4*s.lo.toNat+2*s.dir.toNat+s.hi.toNat
def State.seed (s : State) :=
  0x4ce4a6baff00+
    (if s.en then 8 else 24)+4*(s.en == s.lo).toNat+2*(s.en ^^ s.dir).toNat+(!s.hi).toNat
def State.write (s : State) : State :=
  ⟨s.en,s.lo ^^ s.en,s.dir ^^ (!s.en && s.lo),s.hi ^^ (s.en && (s.lo == s.dir))⟩
def State.release (s : State) (r v : Bool) : State := {s with en := s.en ^^ (r && !v)}
def pack (s : State) (r v : Bool) := Plan.Packed.join 1 51 s.seed (Parity.phase r v)

theorem seen : ∀p b d a r v : Bool,let s : State := ⟨p,b,d,a⟩
    let u := chunk 67 (pack s r v) 14
    5≤u.1 ∧ agree 5 u.2 (s.release r v).bits=true := by decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
