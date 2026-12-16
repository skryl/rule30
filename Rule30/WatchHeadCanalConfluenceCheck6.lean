import Rule30.WatchHeadCanalConfluenceCheck5

/-! One packed guard check per diagnostic history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence

set_option maxRecDepth 90000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem checked10100 : Trial.Verified ⟨true,false,true,false,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked10101 : Trial.Verified ⟨true,false,true,false,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked10110 : Trial.Verified ⟨true,false,true,true,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked10111 : Trial.Verified ⟨true,false,true,true,true⟩ := by
  unfold Trial.Verified
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
