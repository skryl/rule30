import Rule30.CompassBellApertureSevenSocket

/-!
Adjacent spatial periods can interact as well. Both changed sites
together generate a later disturbance. Use the intervening interval
to read a computed bit, with both original inputs long out of range.
-/
namespace Rule30.Watched.Control.Seven.Edge

def adjacent := flip (dot 22) 347

set_option maxHeartbeats 150000000
set_option maxRecDepth 50000

theorem adjCheck : journey 840 (capture adjacent 5918)=true := by decide +kernel

end Rule30.Watched.Control.Seven.Edge
