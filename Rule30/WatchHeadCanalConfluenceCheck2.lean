import Rule30.WatchHeadCanalConfluenceCheck1

/-! One packed guard check per diagnostic history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence

set_option maxRecDepth 90000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem checked00100 : Trial.Verified ⟨false,false,true,false,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked00101 : Trial.Verified ⟨false,false,true,false,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked00110 : Trial.Verified ⟨false,false,true,true,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked00111 : Trial.Verified ⟨false,false,true,true,true⟩ := by
  unfold Trial.Verified
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
