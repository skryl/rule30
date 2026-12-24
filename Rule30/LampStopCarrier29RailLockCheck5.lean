import Rule30.LampStopCarrier29RailLockCheck4

/-! Kernel checks along the 293-ray carrier and its alternative paths.
Each cut is a pair of 58-bit masks and a remaining depth. -/
namespace Rule30.LampStop.Carrier29.RailLock.Checked
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 800000000

private theorem cut38 : dead 706 ⟨0xb55552a7975555,0xfffff3f7d7f5fd⟩=true := by decide +kernel

private theorem cut39 : dead 716 ⟨0x11ab4d54aa9a5af,0x31ffef54bfde7ef⟩=true :=
  subtree (d:=10) (w:=0x34f) (s:=⟨0x11ab4d54aa9a5af,0x31ffef54bfde7ef⟩)
    (by decide +kernel) cut38

private theorem cut40 : dead 717 ⟨0x3154ab54b556668,0x397eebfeffd7778⟩=true :=
  fork (s:=⟨0x3154ab54b556668,0x397eebfeffd7778⟩) (by decide +kernel) cut37 cut39

private theorem cut41 : dead 725 ⟨0x15556aa8ad2ce55,0x1557fffcbf3ef55⟩=true :=
  subtree (d:=8) (w:=0x3) (s:=⟨0x15556aa8ad2ce55,0x1557fffcbf3ef55⟩)
    (by decide +kernel) cut40

private theorem cut42 : dead 726 ⟨0x15569d74b332955,0x3fffdffcfbba97f⟩=true :=
  fork (s:=⟨0x15569d74b332955,0x3fffdffcfbba97f⟩) (by decide +kernel) cut34 cut41

theorem cut43 : dead 751 ⟨0x15506666665a655,0x3ff87777777f77f⟩=true :=
  subtree (d:=25) (w:=0x152f06d) (s:=⟨0x15506666665a655,0x3ff87777777f77f⟩)
    (by decide +kernel) cut42

private theorem cut44 : dead 465 ⟨0x2aa5328bf5755aa,0x2aa7ba8fff7ffea⟩=true := by decide +kernel

private theorem cut45 : dead 481 ⟨0xa2aab2aab4d54b,0x2f2febabffef54b⟩=true :=
  subtree (d:=16) (w:=0x2c30) (s:=⟨0xa2aab2aab4d54b,0x2f2febabffef54b⟩)
    (by decide +kernel) cut44

private theorem cut46 : dead 556 ⟨0x51554b559e755a,0x5157cfd5df7f5e⟩=true :=
  subtree (d:=75) (w:=0x4f5506c9fe842cefe72) (s:=⟨0x51554b559e755a,0x5157cfd5df7f5e⟩)
    (by decide +kernel) cut45

private theorem cut47 : dead 500 ⟨0xa334b4aaababab,0x2a3bcfcaafffbfb⟩=true := by decide +kernel

private theorem cut48 : dead 556 ⟨0x3aeaab4aa618aa5,0x3fffffcff71cbf7⟩=true :=
  subtree (d:=56) (w:=0x9c4a9b921de592) (s:=⟨0x3aeaab4aa618aa5,0x3fffffcff71cbf7⟩)
    (by decide +kernel) cut47

private theorem cut49 : dead 557 ⟨0x5157ccd5514b56,0x79ffeeff514ff7⟩=true :=
  fork (s:=⟨0x5157ccd5514b56,0x79ffeeff514ff7⟩) (by decide +kernel) cut46 cut48

theorem cut50 : dead 589 ⟨0x35ca8d1af32e7a8,0x3febcf1ffbbf7e8⟩=true :=
  subtree (d:=32) (w:=0x68c5daca) (s:=⟨0x35ca8d1af32e7a8,0x3febcf1ffbbf7e8⟩)
    (by decide +kernel) cut49

end Rule30.LampStop.Carrier29.RailLock.Checked
