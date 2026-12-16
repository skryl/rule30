import Rule30.WatchHeadCanalConfluenceCheck6

/-! One packed guard check per diagnostic history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence

set_option maxRecDepth 90000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem checked11000 : Trial.Verified ⟨true,true,false,false,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked11001 : Trial.Verified ⟨true,true,false,false,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked11010 : Trial.Verified ⟨true,true,false,true,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked11011 : Trial.Verified ⟨true,true,false,true,true⟩ := by
  unfold Trial.Verified
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
