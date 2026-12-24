import Rule30.LampStopCarrier29RailLockCuts

/-! Kernel checks along the 293-ray carrier and its alternative paths.
Each cut is a pair of 58-bit masks and a remaining depth. -/
namespace Rule30.LampStop.Carrier29.RailLock.Checked
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 800000000

private theorem cut1 : dead 550 ⟨0x66552d1559a54c,0x7757bf1ffdf7ce⟩=true := by decide +kernel

private theorem cut2 : dead 582 ⟨0x28b28d7545952a2,0x3cba8fffe5dd3f2⟩=true :=
  subtree (d:=32) (w:=0x195354fa) (s:=⟨0x28b28d7545952a2,0x3cba8fffe5dd3f2⟩)
    (by decide +kernel) cut1

private theorem cut3 : dead 627 ⟨0x2aac2d5556954d7,0x3aee3fffff9fef7⟩=true :=
  subtree (d:=45) (w:=0x4bdc3ff17aa) (s:=⟨0x2aac2d5556954d7,0x3aee3fffff9fef7⟩)
    (by decide +kernel) cut2

theorem cut4 : dead 684 ⟨0x2b145517a59ad2e,0x2b945f9fe7dff3f⟩=true :=
  subtree (d:=57) (w:=0x10c123cdf324e46) (s:=⟨0x2b145517a59ad2e,0x2b945f9fe7dff3f⟩)
    (by decide +kernel) cut3

private theorem cut5 : dead 619 ⟨0xb4baaaa6b94aa7,0x2fcfeaaf7fd4ff7⟩=true := by decide +kernel

theorem cut6 : dead 632 ⟨0x28d69eab3d54f5c,0x28ffdfabbf5efde⟩=true :=
  subtree (d:=13) (w:=0x10f6) (s:=⟨0x28d69eab3d54f5c,0x28ffdfabbf5efde⟩)
    (by decide +kernel) cut5

private theorem cut7 : dead 426 ⟨0x29aaaba55aaaa55,0x39ffebe75fffa55⟩=true := by decide +kernel

theorem cut8 : dead 437 ⟨0x2d2aa957d2d5174,0x3f2abdfff3ff97c⟩=true :=
  subtree (d:=11) (w:=0x700) (s:=⟨0x2d2aa957d2d5174,0x3f2abdfff3ff97c⟩)
    (by decide +kernel) cut7

end Rule30.LampStop.Carrier29.RailLock.Checked
