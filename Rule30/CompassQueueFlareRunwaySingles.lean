import Rule30.CompassQueueFlareRunway

/-! Kernel-checked detector scans. Each row gives its identifier,
upper word, edit tick, edit site, detector tick, checkpoint length.
A zero edit tick specifies an ordinary scan. Tick 28644 records
absence throughout the finite prefix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000
set_option Elab.async false

runwayTrace zero 0x1e5f68ee78 0 0 28644 1024
runwayTrace one 0x1f5f68ee78 0 0 3190 1024
runwayTrace cutOne 0x1f5f68ee78 98 164 28644 1024

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
