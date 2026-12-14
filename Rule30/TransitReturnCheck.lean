import Rule30.TransitReturnPlanes
import Rule30.CompassPlane

/-!
A single 64-tick physical return of all 4,096 contiguous four-site
zero-residue actions. The packed equality includes the full exterior.
The data order from right to left is d, b, a, c.
-/
namespace Rule30.Controlled.Exact.Lift.Library
open Rotor.Front.Pair.Compass.Four (joinBit stripe sweep)
open Plan.Packed (ones)

def lanes := 4096

def field (d b a c : Nat) :=
  joinBit lanes c (joinBit lanes a (joinBit lanes b (joinBit lanes d dictionary)))

def plane (v : Bool) := if v then ones lanes else 0

def first (d b a c : Bool) := field (plane d) (plane b) (plane a) (plane c)

def last (d b a c : Bool) :=
  field (plane d ^^^ stripe 0 12)
    (plane b ^^^ stripe (1+d.toNat) 12)
    (plane a ^^^ (stripe (3+d.toNat) 12 ^^^ (plane b &&& stripe 5 12)))
    (plane c ^^^ (stripe (6+(2*b.toNat+d.toNat)) 12 ^^^ (plane a &&& stripe (10+d.toNat) 12)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem checked : ∀ d b a c, sweep lanes (first d b a c) 64 = last d b a c := by
  decide +kernel

end Rule30.Controlled.Exact.Lift.Library
