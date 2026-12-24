import Rule30.LampStopCarrier29RailLockCheck6

/-! Kernel checks along the 293-ray carrier and its alternative paths.
Each cut is a pair of 58-bit masks and a remaining depth. -/
namespace Rule30.LampStop.Carrier29.RailLock.Checked
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 800000000

private theorem cut63 : dead 679 ⟨0x354a8354a9a59aa,0x3fefc3fcfdf7dfa⟩=true :=
  subtree (d:=41) (w:=0x3ae6a3acfe) (s:=⟨0x354a8354a9a59aa,0x3fefc3fcfdf7dfa⟩)
    (by decide +kernel) cut62

private theorem cut64 : dead 475 ⟨0x1a2e7a5599a5454,0x1f2f7e75dde5e5e⟩=true := by decide +kernel

private theorem cut65 : dead 488 ⟨0x1555558a8a8aaa9,0x3ffd55cbcbcaafd⟩=true :=
  subtree (d:=13) (w:=0x356) (s:=⟨0x1555558a8a8aaa9,0x3ffd55cbcbcaafd⟩)
    (by decide +kernel) cut64

private theorem cut66 : dead 573 ⟨0x2aba2aab3faa9aa,0x3ebf2ffbbfffdff⟩=true :=
  subtree (d:=85) (w:=0x1e528bee63ddd49ccd51d0) (s:=⟨0x2aba2aab3faa9aa,0x3ebf2ffbbfffdff⟩)
    (by decide +kernel) cut65

private theorem cut67 : dead 597 ⟨0x172994aa55954b3,0x3fb9d4bf75dfcbb⟩=true :=
  subtree (d:=24) (w:=0x502c2c) (s:=⟨0x172994aa55954b3,0x3fb9d4bf75dfcbb⟩)
    (by decide +kernel) cut66

private theorem cut68 : dead 679 ⟨0xab57cab565a655,0x2ebf7eaff75e75f⟩=true :=
  subtree (d:=82) (w:=0x25fb37b40dc172301123f) (s:=⟨0xab57cab565a655,0x2ebf7eaff75e75f⟩)
    (by decide +kernel) cut67

private theorem cut69 : dead 680 ⟨0x2eaf42acf55655a,0x2fefc2fefd7757f⟩=true :=
  fork (s:=⟨0x2eaf42acf55655a,0x2fefc2fefd7757f⟩) (by decide +kernel) cut63 cut68

theorem cut70 : dead 681 ⟨0x2968c2f28d75567,0x39f8e3fa8ffd7f7⟩=true :=
  subtree (d:=1) (w:=0x0) (s:=⟨0x2968c2f28d75567,0x39f8e3fa8ffd7f7⟩)
    (by decide +kernel) cut69

end Rule30.LampStop.Carrier29.RailLock.Checked
