import Rule30.LampStopCarrier29RimQuarterDuetBridgeLine
import Rule30.LampStopCarrier29RimQuarterDuetBridgeControl

/-! An 84-pair adapter reduces all eight histories to two canonical
40-trit signals. Each of the four unary Boolean maps acts on these
physical signals in the same 88 ticks. The equal-length programs are
independent of the incoming value. -/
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
set_option maxRecDepth 99000
set_option maxHeartbeats 550000000
set_option exponentiation.threshold 12000

namespace Adjust.Quarter.Duet.Bridge.Line
open Tap (Digit)

def digit (r : Nat) : Digit := (r.testBit 0,r.testBit 1)
def rest (m : Nat) := List.replicate m (digit 0)
def header : Program := [2,0,2,2,0,0,2].map digit ++ rest 77
def signal (b : Bool) :=
  if b then Pick.digits "2122202122121202020212221200121220121202"
  else Pick.digits "1220021220121222020202012201212121222021"
def fragment (b u v : Bool) := (Mediator.input b u v).take 40

/-- The output when presented a live bit, then the output on zero. -/
abbrev Command := Bool × Bool

def runCmd (c : Command) (b : Bool) := if b then c.1 else c.2
/-- Bit zero of the first pair selects one of two commands. The second
choice is made six ticks later. All other operands are common. -/
def firstPair (c : Command) : Digit := (c.1 == c.2,true)

def body (mode : Bool) : Program :=
  [0,0,0,2,0].map digit ++ [(false,mode)] ++ [2,0,0,2].map digit ++ rest 77

def block (c : Command) : Program := firstPair c::body (!c.1)

theorem loaded (b u v : Bool) :
    travel header (fragment b u v)=signal (b ^^ u ^^ v) := by
  revert b u v
  decide +kernel

theorem mapped (c : Command) (b : Bool) :
    travel (block c) (signal b)=signal (runCmd c b) := by
  rcases c with ⟨r,s⟩
  revert r s b
  decide +kernel

theorem clock (c : Command) : (block c).length=88 := by
  rcases c with ⟨r,s⟩
  cases r <;> cases s <;> rfl

theorem leading (b : Bool) :
    let q := if b then hot else warm
    (signal b).length=40 ∧ ∀h : 0<(signal b).length, (signal b)[0]'h=q := by
  cases b <;> decide

end Adjust.Quarter.Duet.Bridge.Line
end Rule30.LampStop.Carrier29.Rim
