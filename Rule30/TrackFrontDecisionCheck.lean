import Rule30.TrackFrontDecision

namespace Rule30.TrackFront.Decision
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseTrack.Splice (pack cover drive)
open Center.Reverse (word short)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 480000

set_option maxHeartbeats 67000000 in
theorem checked : ∀ p : Fin 143,∀ s : Fin 8, verify p.val s.val := by
  decide +kernel

end Rule30.TrackFront.Decision
