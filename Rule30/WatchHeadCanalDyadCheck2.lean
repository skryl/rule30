import Rule30.WatchHeadCanalDyadCheck1

/-! All fixed detector samples up to passage of the steering front. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad

set_option maxRecDepth 48000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem checked0011 : Verified false false true true := by
  unfold Verified
  decide +kernel

theorem checked0100 : Verified false true false false := by
  unfold Verified
  decide +kernel

theorem checked0110 : Verified false true true false := by
  unfold Verified
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
