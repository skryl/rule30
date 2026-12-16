import Rule30.WatchHeadCanalConfluenceCheck0

/-! One packed guard check per diagnostic history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence

set_option maxRecDepth 90000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem checked00001 : Trial.Verified ⟨false,false,false,false,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked00010 : Trial.Verified ⟨false,false,false,true,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked00011 : Trial.Verified ⟨false,false,false,true,true⟩ := by
  unfold Trial.Verified
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
