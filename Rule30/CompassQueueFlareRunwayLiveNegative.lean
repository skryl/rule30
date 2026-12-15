import Rule30.CompassQueueFlareRunway

/-! The same runway scan with a second program word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
set_option maxHeartbeats 40000000
set_option maxRecDepth 9000
set_option Elab.async false

runwayTrace emptyTape 0x1e5f68e249 0 0 28644 1024
runwayTrace zero 0x1e5f68e649 0 0 28644 1024
runwayTrace zeroZero 0x1e5f48e449 0 0 28644 1024
runwayTrace ten 0x1f5e68e449 0 0 28644 1024

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
