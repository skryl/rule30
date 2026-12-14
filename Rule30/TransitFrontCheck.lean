import Rule30.CompassPlane
import Rule30.StripBits

/-!
The first fourteen sites at a left edge evolve independently of all
sites farther right. Simulate every possible initial prefix in parallel.
The three nonzero adjacent pairs occur at each of two crossing offsets.
-/
namespace Rule30.Transit.Front
open Plan.Packed (ones)
open Rotor.Front.Pair.Compass.Four (joinBit stripe)

def lanes := 8192

def strip (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => joinBit lanes (stripe i 13) (strip (i+1) n)

def start := joinBit lanes (ones lanes) (strip 0 13)

def advance (w : Nat) := (w <<< (2*lanes)) ^^^ ((w <<< lanes) ||| w)

def row : Nat → Nat
  | 0 => start
  | t+1 => advance (row t)

def select (t i : Nat) (b : Bool) :=
  (row t >>> (lanes*i)) ^^^ (if b then 0 else ones lanes)

def matchesAt (p : Nat) (b c : Bool) (s : Nat) :=
  let i := p+2*s
  if i+1<14 then select (8+s) i b &&& select (8+s) (i+1) c else 0

def seen (p : Nat) (b c : Bool) : Nat → Nat
  | 0 => 0
  | s+1 => seen p b c s ||| matchesAt p b c s

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2000 in
theorem checked : ∀ p : Fin 2, ∀ b c : Bool, (b || c)=true →
    (seen p.val b c 7 &&& ones lanes) = ones lanes := by decide +kernel

end Rule30.Transit.Front
