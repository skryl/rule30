import Rule30.WatchHeadCanalConfluenceCheck7

/-! One packed guard check per diagnostic history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence

set_option maxRecDepth 90000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem checked11100 : Trial.Verified ⟨true,true,true,false,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked11101 : Trial.Verified ⟨true,true,true,false,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked11110 : Trial.Verified ⟨true,true,true,true,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked11111 : Trial.Verified ⟨true,true,true,true,true⟩ := by
  unfold Trial.Verified
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
