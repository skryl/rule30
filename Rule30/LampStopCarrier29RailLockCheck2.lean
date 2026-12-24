import Rule30.LampStopCarrier29RailLockCheck1

/-! Kernel checks along the 293-ray carrier and its alternative paths.
Each cut is a pair of 58-bit masks and a remaining depth. -/
namespace Rule30.LampStop.Carrier29.RailLock.Checked
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 800000000

private theorem cut9 : dead 428 ⟨0x12d6afd5d5ca5ab,0x33ffeffdffee5ff⟩=true := by decide +kernel

private theorem cut10 : dead 437 ⟨0x12d556a82d2ae8b,0x33fff7a83f3afcf⟩=true :=
  subtree (d:=9) (w:=0x11e) (s:=⟨0x12d556a82d2ae8b,0x33fff7a83f3afcf⟩)
    (by decide +kernel) cut9

private theorem cut11 : dead 438 ⟨0x332ab5a8333a94c,0x3bbffdfc3bbf9ce⟩=true :=
  fork (s:=⟨0x332ab5a8333a94c,0x3bbffdfc3bbf9ce⟩) (by decide +kernel) cut8 cut10

private theorem cut12 : dead 503 ⟨0x2aaacaacab559aa,0x3ffeeaaeebd7dff⟩=true :=
  subtree (d:=65) (w:=0x29fa4f8cd64cbe35) (s:=⟨0x2aaacaacab559aa,0x3ffeeaaeebd7dff⟩)
    (by decide +kernel) cut11

private theorem cut13 : dead 562 ⟨0xd56aaaaa8d5aba,0xff7ffaafcf5fbf⟩=true :=
  subtree (d:=59) (w:=0x2bf476e157c20c3) (s:=⟨0xd56aaaaa8d5aba,0xff7ffaafcf5fbf⟩)
    (by decide +kernel) cut12

theorem cut14 : dead 581 ⟨0x2b5555653145e66,0x3fff55773947f77⟩=true :=
  subtree (d:=19) (w:=0x30ef1) (s:=⟨0x2b5555653145e66,0x3fff55773947f77⟩)
    (by decide +kernel) cut13

private theorem cut15 : dead 285 ⟨0x12a55a617951995,0x3bf75e71fd51dd7⟩=true := by decide +kernel

private theorem cut16 : dead 286 ⟨0x2b5756518551556,0x3bf7f751c5f955f⟩=true :=
  subtree (d:=1) (w:=0x1) (s:=⟨0x2b5756518551556,0x3bf7f751c5f955f⟩)
    (by decide +kernel) cut15

theorem cut17 : dead 381 ⟨0x15555555306b554,0x1fd55557387ff5e⟩=true :=
  subtree (d:=95) (w:=0x3baaf097e07d4b9313598de9) (s:=⟨0x15555555306b554,0x1fd55557387ff5e⟩)
    (by decide +kernel) cut16

end Rule30.LampStop.Carrier29.RailLock.Checked
