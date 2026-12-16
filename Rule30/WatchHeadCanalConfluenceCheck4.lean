import Rule30.WatchHeadCanalConfluenceCheck3

/-! One packed guard check per diagnostic history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence

set_option maxRecDepth 90000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem checked01100 : Trial.Verified ⟨false,true,true,false,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked01101 : Trial.Verified ⟨false,true,true,false,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked01110 : Trial.Verified ⟨false,true,true,true,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked01111 : Trial.Verified ⟨false,true,true,true,true⟩ := by
  unfold Trial.Verified
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
