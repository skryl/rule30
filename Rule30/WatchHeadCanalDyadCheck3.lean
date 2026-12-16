import Rule30.WatchHeadCanalDyadCheck2

/-! All fixed detector samples up to passage of the steering front. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad

set_option maxRecDepth 48000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem checked1000 : Verified true false false false := by
  unfold Verified
  decide +kernel

theorem checked1001 : Verified true false false true := by
  unfold Verified
  decide +kernel

theorem checked1100 : Verified true true false false := by
  unfold Verified
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
