import Rule30.CompassBellApertureSevenFleet

/-!
One changed cell at site 77 starts a stable 15-cell transfer. Check
only the 1,459-cell cone that controls the transfer's 38 output bits.
-/
namespace Rule30.Watched.Control.Seven.Edge

def dot (n : Nat) := flip (wall 0) (15*n+2)

def journey : Nat → Nat → Bool
  | 0,x => fleet.contains (x%2^38)
  | k+1,x => !x.testBit 0 && journey k (update x)

set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

theorem single : journey 203 (capture (dot 5) 1459)=true := by decide +kernel

end Rule30.Watched.Control.Seven.Edge
