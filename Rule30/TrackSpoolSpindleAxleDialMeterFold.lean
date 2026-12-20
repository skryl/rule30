import Rule30.TrackSpoolSpindleAxleDialMeterCycleScale

/-!
Normalize two neighboring delays. Given the same q2 pulse at either
96d or 96d+12, the 120-ray receiver emits q1 or q0, respectively,
at 96d+102. Both are distinct from the idle word, including at a
common bit. The next three rays form a reversible directed counter.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
open Packet (Has trit agree evolve)
open Weighted (seam chunk)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

abbrev Reg := Fin 8
def mask := 0x00fc43f1c43f10fc434f43263c41002
def mode (p : Reg) := p.val.testBit 2
def val (p : Reg) := 2*(p.val%2)+(p.val/2)%2
def advance : Reg → Reg
  | 0 => 3
  | 1 => 2
  | 2 => 0
  | 3 => 1
  | 4 => 6
  | 5 => 7
  | 6 => 5
  | 7 => 4
def seed (p : Reg) :=
  Plan.Packed.join 1 3 (p.val ^^^ (2*(mode p).toNat)) mask
def pad (v : Nat) := Plan.Packed.join 1 123 v (seam 0)
def pass (v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => evolve (pad (pass v n)) 12 % (2^123)
def enter (p : Reg) (b : Bool) :=
  Plan.Packed.join 1 147 (pad (pass (seed p) b.toNat)) (trit.state 2)
def stamp (p : Reg) (w : Nat) := Plan.Packed.join 1 3 p.val w
def idle := 0x5210
def word (b : Bool) := trit.state (key (!b))
def travel (b : Bool) := if b then 30 else 34

theorem logic : ∀p : Reg,mode (advance p)=mode p ∧
    val (advance p)=(val p+(if mode p then 1 else 3))%4 := by decide +kernel
theorem returned : ∀p : Reg,pass (seed p) 8=seed (advance p) := by decide +kernel
theorem waiting : ∀p : Reg,
    agree 19 (evolve (pad (seed (advance p))) 6) (stamp p idle)=true := by decide +kernel
theorem first : ∀p : Reg,∀b : Bool,
    let w := chunk 163 (enter p b) (travel b)
    19≤w.1 ∧ agree 19 w.2 (stamp p (word b))=true := by decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
