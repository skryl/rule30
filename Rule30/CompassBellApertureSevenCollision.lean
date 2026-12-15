import Rule30.CompassBellApertureSevenSwitch

/-!
Two pulses at separation 30 delay each other. The first report
occurs later than it would for either separate defect. The three
arrival times differ by constants independent of transmission
distance.
-/
namespace Rule30.Watched.Control.Seven.Edge
open FeedRail

def together := flip (dot 10) 182

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000

theorem collided : journey 507 (capture together 3587)=true := by decide +kernel

end Rule30.Watched.Control.Seven.Edge
