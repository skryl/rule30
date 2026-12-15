import Rule30.CompassBellApertureSevenChallenge

/-!
A set of nineteen low prefixes that can transmit indefinitely in
front of an arbitrary continuation. One certificate checks closure
for all of them at once.
-/
namespace Rule30.Watched.Control.Seven.Edge

def fleet := [0x77c657c1, 0x277c657c1, 0x477c657c1, 0x877c657c1, 0xd77c657c1,
  0x1077c657c1, 0x1277c657c1, 0x1777c657c1, 0x1877c657c1, 0x1c77c657c1, 0x2077c657c1,
  0x2477c657c1, 0x2877c657c1, 0x2d77c657c1, 0x3277c657c1, 0x3477c657c1, 0x3777c657c1,
  0x3877c657c1, 0x3c77c657c1]

def Onward (x : Nat) := x%2^38 ∈ fleet

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

theorem fleetCheck :
    Motion.check 58 38 (fleet.contains ·) leg ⟨38,fleet⟩=true := by decide +kernel

end Rule30.Watched.Control.Seven.Edge
