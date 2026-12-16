import Rule30.WatchHeadCanalHarbor

/-! Twelve packed full-cone checks up to plate passage at x339. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor

set_option maxRecDepth 48000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem checked000 : Trial.Verified ⟨none,false,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked001 : Trial.Verified ⟨none,false,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked010 : Trial.Verified ⟨none,true,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked011 : Trial.Verified ⟨none,true,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked100 : Trial.Verified ⟨some true,false,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked101 : Trial.Verified ⟨some true,false,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked110 : Trial.Verified ⟨some true,true,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked111 : Trial.Verified ⟨some true,true,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked200 : Trial.Verified ⟨some false,false,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked201 : Trial.Verified ⟨some false,false,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked210 : Trial.Verified ⟨some false,true,false⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem checked211 : Trial.Verified ⟨some false,true,true⟩ := by
  unfold Trial.Verified
  decide +kernel

theorem verified (c : Trial) : c.Verified := by
  rcases c with ⟨(_|(_|_)),(_|_),(_|_)⟩
  · exact checked000
  · exact checked001
  · exact checked010
  · exact checked011
  · exact checked200
  · exact checked201
  · exact checked210
  · exact checked211
  · exact checked100
  · exact checked101
  · exact checked110
  · exact checked111

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
