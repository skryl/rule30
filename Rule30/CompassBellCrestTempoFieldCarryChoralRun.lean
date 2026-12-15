import Rule30.CompassBellCrestTempoFieldCarryChoralCheck

/-! A finite prefix is long enough to reach the other side of the
moving marker. The actual high guard and patch are included. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Rule30.HiddenTile.Pace (roll)
open Two.Feedback.Five

def block : Nat := 0x11d5cd4e3678b2e866f0a5eb4a
def stockLine : Nat → Nat
  | 0 => 0
  | n+1 => 2^101*stockLine n+block
def lower := 2^8888*Rearm.patch+stockLine 88

def line (a b : Bool) := 2^11*(raised a b).bits+mask 9 b
def fieldLine (a b : Bool) := Duo.series 71 (line a b)
def upper (a b : Bool) := 4*roll (2*fieldLine a b+1) 2+(if a=b then 2 else 3)
def prep (a b : Bool) : Line :=
  ⟨8970+((raised a b).size-487),2^8970*upper a b+lower,false⟩

def sweep (u : Line) : Nat → Line
  | 0 => u
  | n+1 => match sweep u n with
      | ⟨k,v,g⟩ => Line.next ⟨k,v,g⟩

def waves (u : Line) : Nat → Line
  | 0 => u
  | n+1 => match waves u n with
      | ⟨k,v,g⟩ => sweep ⟨k,v,g⟩ 20

set_option exponentiation.threshold 24000
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
theorem enough (a b : Bool) :
    5000≤(raised a b).size ∧ 940≤(waves (prep a b) 446).size := by
  cases a <;> cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
