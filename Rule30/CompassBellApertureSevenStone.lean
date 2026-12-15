import Rule30.CompassBellApertureSevenEdge
import Rule30.WatchMotionCheck

/-!
A finite disturbance travels 15 cells to the left in 70 ticks.
A kernel-checked certificate leaves the upper suffix arbitrary.
-/
namespace Rule30.Watched.Control.Seven.Edge

def stone : Nat := 0x320436a0077c657c1
def brick : Nat := 0x35de
def extend (x : Nat) := Motion.prepend 15 brick x
def train : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => extend (train n x)

def tour : Nat → Motion.Program
  | 0 => []
  | n+1 => Motion.pulses 7 126 ++ tour n

def leg := Motion.Op.push 15 brick :: tour 10

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

theorem checked :
    Motion.check 15 67 (· == stone) leg ⟨67,[stone]⟩=true := by decide +kernel

end Rule30.Watched.Control.Seven.Edge
