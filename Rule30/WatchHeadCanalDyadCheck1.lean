import Rule30.WatchHeadCanalDyadScan

/-! All fixed detector samples up to passage of the steering front. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad

set_option maxRecDepth 48000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem checked0000 : Verified false false false false := by
  unfold Verified
  decide +kernel

theorem checked0001 : Verified false false false true := by
  unfold Verified
  decide +kernel

theorem checked0010 : Verified false false true false := by
  unfold Verified
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
