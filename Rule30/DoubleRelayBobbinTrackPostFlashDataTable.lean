import Rule30.DoubleRelayBobbinTrackPostFlashDataWire

/-! Sixteen checks, including both single interventions and the
double intervention on every input. The finite observations are
at the same stationary site for every case. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data.View

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem table : ∀a b e f : Bool,
    read a b e f 1326=xor a e ∧ read a b e f 2802=xor b f := by
  decide +kernel

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data.View
