import Rule30.LampStopCarrier29RailLockCheck7

/-! Kernel checks along the 293-ray carrier and its alternative paths.
Each cut is a pair of 58-bit masks and a remaining depth. -/
namespace Rule30.LampStop.Carrier29.RailLock.Checked
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 800000000

private theorem cut71 : dead 744 ⟨0x17333555869655d,0x3fbbbffdc7df55f⟩=true :=
  subtree (d:=63) (w:=0x43520fcdf368cf15) (s:=⟨0x17333555869655d,0x3fbbbffdc7df55f⟩)
    (by decide +kernel) cut70

private theorem cut72 : dead 690 ⟨0x14aaa553999a155,0x3eeaa5fbddde155⟩=true := by decide +kernel

private theorem cut73 : dead 700 ⟨0x1accd5559eaad69,0x3eeefd55dfaff79⟩=true :=
  subtree (d:=10) (w:=0x362) (s:=⟨0x1accd5559eaad69,0x3eeefd55dfaff79⟩)
    (by decide +kernel) cut72

private theorem cut74 : track 9 0x151 ⟨0x25d52d5d5554bf2,0x25ff2fff555cffa⟩=true := by decide +kernel

private theorem cut75 : track 110 0x2a24518d5e27fd882431a8bd6800 ⟨0x25332aaa6155296,0x27bbafff71fd3df⟩=true :=
  splice (n:=9) (d:=101) (w:=0x2a24518d5e27fd882431a8bd6800) (s:=⟨0x25332aaa6155296,0x27bbafff71fd3df⟩)
    (by decide +kernel) cut74

private theorem cut76 : track 111 0x5448a31abc4ffb104863517ad000 ⟨0x26aaad5551ad359,0x37aabfff51ffbdd⟩=true :=
  branch (n:=110) (w:=0x5448a31abc4ffb104863517ad000) (s:=⟨0x26aaad5551ad359,0x37aabfff51ffbdd⟩)
    (by decide +kernel) cut73 cut75

private theorem cut77 : track 154 0x2a24518d5e27fd882431a8bd680077be6bae67a ⟨0x28cccaaa7969aa2,0x28eeeeaf7d79ff2⟩=true :=
  splice (n:=111) (d:=43) (w:=0x2a24518d5e27fd882431a8bd680077be6bae67a) (s:=⟨0x28cccaaa7969aa2,0x28eeeeaf7d79ff2⟩)
    (by decide +kernel) cut76

private theorem cut78 : track 155 0x5448a31abc4ffb104863517ad000ef7cd75ccf4 ⟨0x28aaaead4559552,0x3caaafff45dd7f3⟩=true :=
  branch (n:=154) (w:=0x5448a31abc4ffb104863517ad000ef7cd75ccf4) (s:=⟨0x28aaaead4559552,0x3caaafff45dd7f3⟩)
    (by decide +kernel) cut71 cut77

private theorem cut79 : track 161 0x151228c6af13fec41218d45eb4003bdf35d733d13 ⟨0x2aaf999999a59aa,0x2befdddddde5dea⟩=true :=
  splice (n:=155) (d:=6) (w:=0x151228c6af13fec41218d45eb4003bdf35d733d13) (s:=⟨0x2aaf999999a59aa,0x2befdddddde5dea⟩)
    (by decide +kernel) cut78

private theorem cut80 : track 162 0x2a24518d5e27fd882431a8bd680077be6bae67a26 ⟨0x2be85555556556a,0x3ff85555557757f⟩=true :=
  branch (n:=161) (w:=0x2a24518d5e27fd882431a8bd680077be6bae67a26) (s:=⟨0x2be85555556556a,0x3ff85555557757f⟩)
    (by decide +kernel) cut43 cut79

private theorem cut81 : track 192 0xa8914635789ff62090c6a2f5a001def9aeb99e8994a99d6c ⟨0x6665ca2f54b5d3,0x27777ea3ffefdf3⟩=true :=
  splice (n:=162) (d:=30) (w:=0xa8914635789ff62090c6a2f5a001def9aeb99e8994a99d6c) (s:=⟨0x6665ca2f54b5d3,0x27777ea3ffefdf3⟩)
    (by decide +kernel) cut80

private theorem cut82 : track 234 0x2a24518d5e27fd882431a8bd680077be6bae67a2652a675b247be302a9b ⟨0x354a2a6ad52aaa5,0x3fef2e7ff53faa5⟩=true :=
  splice (n:=192) (d:=42) (w:=0x2a24518d5e27fd882431a8bd680077be6bae67a2652a675b247be302a9b) (s:=⟨0x354a2a6ad52aaa5,0x3fef2e7ff53faa5⟩)
    (by decide +kernel) cut81

theorem certificate : track 293 rail first=true :=
  splice (n:=234) (d:=59) (w:=rail) (s:=first)
    (by decide +kernel) cut82

end Rule30.LampStop.Carrier29.RailLock.Checked
