import Rule30.CompassBellCrestTempoFieldCarryChoral

/-! A fixed 17-step pattern prepares a long guaranteed extension.
After 442 repeats the low bit is unchanged. This takes exactly
the same 7514 ticks formerly spent on the plain delay. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Rule30.HiddenTile.Pine (tone)

def startLine (a : Bool) : Line := ⟨1,a.toNat,false⟩
def pump (u : Line) (s : Nat → Bool) (t : Nat) : Nat → Line
  | 0 => u
  | n+1 => match pump u s t n with
    | ⟨k,v,g⟩ => rise ⟨k,v,g⟩ (s (t+n))

def stride (u : Line) (s : Nat → Bool) (d : Nat) : Nat → Line
  | 0 => u
  | n+1 => match stride u s d n with
    | ⟨k,v,g⟩ => pump ⟨k,v,g⟩ s (d*n) d

def slow (a : Bool) := stride (startLine a) tone 17 442
def raised (a b : Bool) := stride (slow a) (primer b).testBit 20 55

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
theorem checked (a : Bool) :
    4400≤(slow a).size ∧ (slow a).bits.testBit 0=a := by
  cases a <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
