import Rule30.LampStopCarrier29RailLockCheck5

/-! Kernel checks along the 293-ray carrier and its alternative paths.
Each cut is a pair of 58-bit masks and a remaining depth. -/
namespace Rule30.LampStop.Carrier29.RailLock.Checked
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 800000000

private theorem cut51 : dead 482 ⟨0x15a54a55a9834b5,0x3ff7ee5ff9c3eff⟩=true := by decide +kernel

private theorem cut52 : dead 491 ⟨0x330aead4d505ae7,0x3b8ffffef507ef7⟩=true :=
  subtree (d:=9) (w:=0x166) (s:=⟨0x330aead4d505ae7,0x3b8ffffef507ef7⟩)
    (by decide +kernel) cut51

private theorem cut53 : dead 589 ⟨0xa3572e50cd1857,0x2a3f7bf50ef1c7f⟩=true :=
  subtree (d:=98) (w:=0x21a3e5d39b2fe801429e8acaf) (s:=⟨0xa3572e50cd1857,0x2a3f7bf50ef1c7f⟩)
    (by decide +kernel) cut52

private theorem cut54 : dead 590 ⟨0x2a2b4b150ab1468,0x2f2fcb978ab947c⟩=true :=
  fork (s:=⟨0x2a2b4b150ab1468,0x2f2fcb978ab947c⟩) (by decide +kernel) cut50 cut53

private theorem cut55 : dead 631 ⟨0x2a2aad557555528,0x2f2aafd77fffd3c⟩=true :=
  subtree (d:=41) (w:=0x972338ef3) (s:=⟨0x2a2aad557555528,0x2f2aafd77fffd3c⟩)
    (by decide +kernel) cut54

private theorem cut56 : dead 615 ⟨0x1ad5d4a9aa95154,0x1ffdfcf9fe9f954⟩=true := by decide +kernel

private theorem cut57 : dead 631 ⟨0x15d552aa8aaaad7,0x3dfffbffcaeaff7⟩=true :=
  subtree (d:=16) (w:=0xee1) (s:=⟨0x15d552aa8aaaad7,0x3dfffbffcaeaff7⟩)
    (by decide +kernel) cut56

private theorem cut58 : dead 632 ⟨0x2d2aabd74aead34,0x3f3ffbffcffffbc⟩=true :=
  fork (s:=⟨0x2d2aabd74aead34,0x3f3ffbffcffffbc⟩) (by decide +kernel) cut55 cut57

private theorem cut59 : dead 637 ⟨0x2ab29ababa59554,0x3ffbdfbfbe7d554⟩=true :=
  subtree (d:=5) (w:=0x1) (s:=⟨0x2ab29ababa59554,0x3ffbdfbfbe7d554⟩)
    (by decide +kernel) cut58

private theorem cut60 : dead 610 ⟨0x2a2b3154ab42b98,0x2f2fb97eebc3fdc⟩=true := by decide +kernel

private theorem cut61 : dead 637 ⟨0x154d654545a6aab,0x35cf75e5e7e7fff⟩=true :=
  subtree (d:=27) (w:=0x36ff96) (s:=⟨0x154d654545a6aab,0x35cf75e5e7e7fff⟩)
    (by decide +kernel) cut60

theorem cut62 : dead 638 ⟨0x35cb55a5a665554,0x3febd7e7e775ffe⟩=true :=
  fork (s:=⟨0x35cb55a5a665554,0x3febd7e7e775ffe⟩) (by decide +kernel) cut59 cut61

end Rule30.LampStop.Carrier29.RailLock.Checked
