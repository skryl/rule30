import Rule30.WatchHeadCanalLaneStrip

/-! The untouched orbit through tick 63810. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 280000
set_option maxRecDepth 4000
set_option Elab.async false

laneCone target phase 56448 127620 1024

theorem full : Across initial 63810 127620 target :=
  Across.join (u:=7362) (v:=56448) through target_certified

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
