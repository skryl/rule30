import Rule30.WatchHeadCanalConfluenceCheck2

/-! One packed guard check per diagnostic history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence

set_option maxRecDepth 90000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem checked01000 : Trial.Verified ⟨false,true,false,false,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked01001 : Trial.Verified ⟨false,true,false,false,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked01010 : Trial.Verified ⟨false,true,false,true,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked01011 : Trial.Verified ⟨false,true,false,true,true⟩ := by
  unfold Trial.Verified
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
