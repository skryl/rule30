import Rule30.CompassQueueFlareRunway

/-! Kernel-checked detector scans. Each row gives its identifier,
upper word, edit tick, edit site, detector tick, checkpoint length.
A zero edit tick specifies an ordinary scan. Tick 28644 records
absence throughout the finite prefix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000
set_option Elab.async false

runwayTrace cutParent 0x1f5e68ec78 818 878 28644 1024
runwayTrace cutChild 0x1f5e68ec78 7090 7140 28644 1024

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
