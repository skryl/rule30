import Rule30.DoubleTapeTrigger

/-! A two-bit up/down counter with a raw one-cell direction selector.
Every operation returns the surrounding fixed word. Additional lower
cells can log a zero crossing or supply a third count bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

def stockWord : Nat :=
  3882036843128238737871773436128310838546831449568736714073003

def advance (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => advance (evolve (v ||| (stockWord <<< 15)) 101 &&& 32767) i

def body (p q r : Bool) := 592+256*p.toNat+2*q.toNat+r.toNat
def word (p q r t s : Bool) := 4*body p q r+2*t.toNat+s.toNat

def fire (p q r t : Bool) :=
  if p then q && (r == t) else if t then q && !r else !(q && r)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 32000000 in
theorem table (p q r t s : Bool) :
    advance (word p q r t s) 160=
      word p (!q) (r ^^ (p == q)) (t ^^ p) (s ^^ fire p q r t) := by
  cases p <;> cases q <;> cases r <;> cases t <;> cases s <;> decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem gate (p q r t s : Bool) :
    (advance (word p q r t s) 40).testBit 2=(r ^^ (p && q)) := by
  cases p <;> cases q <;> cases r <;> cases t <;> cases s <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
