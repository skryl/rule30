import Rule30.TrackSpoolSpindleAxleDialMeterFoldWheelPins

/-!
An autonomous parity receiver for the high timing digit. It reuses
the very same 31 rays through arbitrarily many full 64-epoch waits.
The two idle words have their high bit off. A genuine normalized q1
pulse sets that bit, completing the trit for the arithmetic parity.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity
open Packet (Has trit agree evolve)
open Weighted (chunk)
open Ruler (frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8900

def even := 0xc356ef
def odd := 0xc34816
def part (p : Bool) := if p then odd else even
def roll (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => evolve (Plan.Packed.join 1 31 (roll v k) (clock (6+k))) 1 % (2^31)
def trace := 0x54a157da53fa7815b89c22400f2899354f15c34531555d1b91f56900d0730d5486cbe453904dcdb80e39880ece15054cfdb845345d9c1b9fd91c00c3d03854a0df8e53f8b009b89bc7b00f27a1754f06f285317f6a9b91a79780d0d995548764b05393ada1b80aa9f80ec515854ce0eaa534649c9b9f9a5780c3675254a12b6453faaf75b89d0ac00f2b11754f13a6e5315d6adb91e1ee80d057f65486a1d85390c101b80f47180ecdb2254cfb57c534538e5b9fcbc200c3fe3554a0b19053f866f9b89ae9a80f2495f54f01116531778c5b91bbf880d0f61054873ee8539323bdb80b6f580ec6cea54ce62dc53469e21b9f81ab80c3481654a16fd053fa115db89ce7d00f2933454f161da53153285b91fd2a00d06b5c5486e6ec53901909b80e95280ecff9a54cfe28e5345b88db9fd0c880c3cc4254a0e28e53f8e785b89b13300f26b1b54f059c45317aff1b91ab0d80d0c5c0548749165393fda5b80a03880ec463854ce25c8534622a1b9f93e380c3719b54a1089a53fafb75b89d9e200f2a5ce54f114ba53159401b91ec9500d042dd54869c8a5390a889b80f9b800ecc98554cf9e3c534560c5b9fc78880c3ed8c54a09e0e53f80bfdb89a46f00f2576354f033d653170791b91b23380d0e794548709da539348f9b80b84a00ec72dc54ce56525346da65b9f8fcc00c356ef
def turn (k : Nat) := (trace >>> (31*(k%128))) % (2^31)
def parity (k : Nat) := decide (k%2=1)

theorem check : ∀k : Fin 128,roll (turn k.val) 96=turn (k.val+1) := by decide +kernel

theorem returns (k : Nat) : roll (turn k) 96=turn (k+1) := by
  have h := check ⟨k%128,by omega⟩
  simpa only [turn,Nat.mod_mod,show (k%128+1)%128=(k+1)%128 by omega] using h

theorem half (k : Nat) : turn (64*k)=part (parity k) := by
  unfold part parity turn
  simp only [decide_eq_true_eq]
  split
  next a =>
    rw [show 64*k%128=64 by omega];rfl
  next a =>
    rw [show 64*k%128=0 by omega];rfl

def phase (last v : Bool) := if last then word v else idle
def live (last v : Bool) := last && !v
def input (p last v : Bool) := Plan.Packed.join 1 31 (part p) (phase last v)
def marker (p a : Bool) := (trit.state (key p)) ^^^ (32768*(!a).toNat)
def raw (p last v e : Bool) := input p last v ^^^ (2^39*e.toNat)

theorem reveal : ∀p last v e : Bool,
    let z := chunk 47 (raw p last v e) 5
    18≤z.1 ∧ agree 16 (evolve z.2 1) (marker p ((live last v) ^^ e))=true := by
  decide +kernel
theorem active : ∀p : Bool,marker p true=trit.state (key p) := by decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity
