import Rule30.HiddenTileSpruceAlarm

/-! Joint certificate of a 13-site test, a single vertical
16-tick test at the live tap and a false match for 15 ticks. -/
namespace Rule30.HiddenTile.Spruce.Scope
open Plate (sample full)

def pushBit (p : Nat) (b : Bool) := (2*p+b.toNat)%65536

def scan (v : Bool) (d j : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => true
  | n+1,t,p,h =>
    let q := sample d j t p
    let z := pushBit h (q.testBit (10944-t))
    decide ((q>>>(10932-t))%8192=0x1af9 ↔ v=true ∧ t=6255) &&
      decide (z=0xea09 ↔ v=true ∧ t=6255) &&
      decide (z%32768=0x6a09 ↔ (v=true ∧ t=6255) ∨ (d=6255 ∧ t=6888)) &&
      scan v d j n (t+1) (tick q) z

set_option exponentiation.threshold 24000
set_option maxRecDepth 100000
set_option maxHeartbeats 90000000

theorem ordinary (b : Bool) : scan b 9800 0 9800 0 (full b) 0=true := by
  cases b <;> decide +kernel

theorem edit1 : scan false 6 12066 9800 0 (full true) 0=true := by decide +kernel
theorem edit2 : scan false 790 12059 9800 0 (full true) 0=true := by decide +kernel
theorem edit3 : scan false 6157 4694 9800 0 (full true) 0=true := by decide +kernel
theorem edit4 : scan false 6255 4689 9800 0 (full true) 0=true := by decide +kernel

end Rule30.HiddenTile.Spruce.Scope
