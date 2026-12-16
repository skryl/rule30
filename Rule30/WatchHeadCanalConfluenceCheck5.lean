import Rule30.WatchHeadCanalConfluenceCheck4

/-! One packed guard check per diagnostic history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence

set_option maxRecDepth 90000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem checked10000 : Trial.Verified ⟨true,false,false,false,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked10001 : Trial.Verified ⟨true,false,false,false,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked10010 : Trial.Verified ⟨true,false,false,true,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked10011 : Trial.Verified ⟨true,false,false,true,true⟩ := by
  unfold Trial.Verified
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
