import Rule30.CouplerBeatResult
import Rule30.CenterMasks

namespace Rule30.Coupler.Beat.Reach
open Center.Reverse (word short)
open Center.Masks (repeatBlock repeat_bit full full_bit pre pre_step)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 262144
set_option Elab.async false

variable {z : Row} {a : Int} {j t k n : Nat}

/-! If nine consecutive 8-tick tests stay high, then at tick 15
a receiver ten cells to the east is aligned and its own pin is high.
A 16-cell calculation allows a fresh eastern neighbor every tick. -/

def bad (t : Nat) : Nat :=
  if t%8=0 then repeatBlock 4 11 14
  else if t=15 then repeatBlock 4096 (2^0xba2) 4
  else 0

def avoid (t : Nat) : Nat → Nat
  | 0 => bad t
  | k+1 => bad t ||| pre 16 (bit (1+10*↑t)) (avoid (t+1) k)

set_option maxHeartbeats 8000000 in
theorem blocked : avoid 0 64=full 16 := by decide +kernel

end Rule30.Coupler.Beat.Reach
