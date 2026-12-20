import Rule30.TrackSpoolSpindleAxleDialMeterFoldPipeline

/-!
An explicit downstream command with a much shorter period than
the universal bound. This 24-ray physical inverter can wait for any
number of 64-epoch delays. Each return costs 6144 ticks.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Wheel
open Packet (Has trit agree evolve)
open Weighted (chunk)
open Ruler (frame)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8800

def keyWord := 0xbdf7dd
def roll (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => evolve (Plan.Packed.join 1 24 (roll v k) (clock (6+k))) 1 % (2^24)
def trace := 0xcb8c15930cc0f691caba2d43cf4538948315f17198bfbcf3c8a9f891877af5831eb836b5cc23b096cb6af27dc6bdfa9bcb814c930202f69b90ba25f5cf4f01948ecbf17fc3bfb412c8a284918859f58f30b83c2dcc2f4196c2b3f27112bdf7d9cb8c11930cc5f691cfba2d44cf453f948313f1719dbfbcf5c8a9ff91877df58318b836b3cc23b696cb6cf27dc2bdfa9fcb814a930204f69b97ba25f2cf4f07948eccf17fc4bfb416c8a28191885ef58f35b83c28cc2f4596c2b7f27115bdf7dd
def turn (k : Nat) := (trace >>> (24*(k%64))) % (2^24)
def join (v : Bool) := Plan.Packed.join 1 24 keyWord (word v)

theorem check : ∀k : Fin 64,roll (turn k.val) 96=turn (k.val+1) := by decide +kernel

theorem returns (k : Nat) : roll (turn k) 96=turn (k+1) := by
  have h := check ⟨k%64,by omega⟩
  simpa only [turn,Nat.mod_mod,show (k%64+1)%64=(k+1)%64 by omega] using h
theorem table : ∀v : Bool,let g := chunk 40 (join v) 5
    16≤g.1 ∧ agree 16 g.2 (trit.state (key v))=true := by decide +kernel
theorem invert : ∀v : Bool,let g := chunk 40 (join v ^^^ (2^32)) 5
    9≤g.1 ∧ g.2.testBit 8=(!v) := by decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Wheel
