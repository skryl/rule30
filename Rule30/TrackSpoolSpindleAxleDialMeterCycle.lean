import Rule30.TrackSpoolSpindleAxleDialMeterZeroUnit

/-!
A recurrent endpoint for the same timing register. The 28-site
receiver returns after 192 ticks whenever the timing pulse is still
pending. The two adjacent data sites can toggle or increment on each return.
A valid controller in mode zero appears at tick 29 of every visit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
open Ruler (frame)
open Packet (Has trit agree evolve)
open Weighted (seam chunk)
open Zero (Pending)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

abbrev Pair := Fin 4
def neg (p : Pair) : Pair := ⟨3-p.val,by omega⟩
def mask := 0xf736b90
def preload : Pair → Nat
  | 0 => 3
  | 1 => 2
  | 2 => 0
  | 3 => 1
def carry : Pair → Pair
  | 0 => 2
  | 1 => 3
  | 2 => 1
  | 3 => 0
def transition (e : Bool) (p : Pair) := if e then carry p else neg p
def encoded (p : Pair) := 2*(p.val%2)+p.val/2
def high : Pair → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
def seed (e : Bool) (p : Pair) :=
  if e then Plan.Packed.join 1 2 (high p) 0xf736a4b
  else Plan.Packed.join 1 2 (preload p) mask
def pad (v : Nat) := Plan.Packed.join 1 30 v (seam 0)
def pass (v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => evolve (pad (pass v n)) 12 % (2^30)
def early (e : Bool) (p : Pair) (b : Bool) :=
  Plan.Packed.join 1 54 (pad (seed e p)) (trit.state (Ruler.pulse (!b)))
def gate (e : Bool) (p : Pair) (b : Bool) :=
  Plan.Packed.join 1 2 p.val (trit.state (key b) ^^^ (256*e.toNat))

theorem logic : ∀p : Pair,encoded (carry p)=(encoded p+1)%4 ∧
    (carry p).val.testBit 0=(p.val.testBit 0 ^^ p.val.testBit 1) ∧
    (carry p).val.testBit 1=(!p.val.testBit 1) ∧
    encoded (neg p)=3-encoded p := by decide +kernel
theorem returned : ∀e : Bool,∀p : Pair,
    pass (seed e p) 16=seed e (transition e p) := by decide +kernel
theorem idle : ∀e : Bool,∀p : Pair,
    agree 18 (evolve (pad (pass (seed e p) 2)) 5) (gate e p false)=true := by decide +kernel
theorem first : ∀e : Bool,∀p : Pair,∀b : Bool,
    let w := chunk 70 (early e p b) 9
    22≤w.1 ∧ agree 18 (evolve w.2 2) (gate e p b)=true := by decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
