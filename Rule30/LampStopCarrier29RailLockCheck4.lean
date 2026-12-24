import Rule30.LampStopCarrier29RailLockCheck3

/-! Kernel checks along the 293-ray carrier and its alternative paths.
Each cut is a pair of 58-bit masks and a remaining depth. -/
namespace Rule30.LampStop.Carrier29.RailLock.Checked
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 800000000

private theorem cut27 : dead 387 ⟨0x15586a8aaa6a2e8,0x17dc7fcbff7f2f8⟩=true :=
  subtree (d:=5) (w:=0x7) (s:=⟨0x15586a8aaa6a2e8,0x17dc7fcbff7f2f8⟩)
    (by decide +kernel) cut26

private theorem cut28 : dead 581 ⟨0x14aaaa9aceba199,0x14ebffdfeffe1dd⟩=true :=
  subtree (d:=194) (w:=0xd7a20668f65458569a56e8a5cfca7285d17cc3ef06cd947) (s:=⟨0x14aaaa9aceba199,0x14ebffdfeffe1dd⟩)
    (by decide +kernel) cut27

private theorem cut29 : dead 582 ⟨0x14eb55572946155,0x3effffd7a9e7155⟩=true :=
  fork (s:=⟨0x14eb55572946155,0x3effffd7a9e7155⟩) (by decide +kernel) cut14 cut28

private theorem cut30 : dead 632 ⟨0x17296154c2ab0a3,0x3fa971fee3fb8f3⟩=true :=
  subtree (d:=50) (w:=0x3639e881b30f7) (s:=⟨0x17296154c2ab0a3,0x3fa971fee3fb8f3⟩)
    (by decide +kernel) cut29

private theorem cut31 : dead 633 ⟨0x28a951aaa35a8d2,0x3cbdd1fea3fe8f2⟩=true :=
  fork (s:=⟨0x28a951aaa35a8d2,0x3cbdd1fea3fe8f2⟩) (by decide +kernel) cut6 cut30

private theorem cut32 : dead 684 ⟨0x14ebaae85a652d1,0x3efffaf87e753f1⟩=true :=
  subtree (d:=51) (w:=0x13adfff20d654) (s:=⟨0x14ebaae85a652d1,0x3efffaf87e753f1⟩)
    (by decide +kernel) cut31

private theorem cut33 : dead 685 ⟨0x2a945a986655331,0x3e9e7f9c7757bb9⟩=true :=
  fork (s:=⟨0x2a945a986655331,0x3e9e7f9c7757bb9⟩) (by decide +kernel) cut4 cut32

theorem cut34 : dead 725 ⟨0x2aaa955752d31aa,0x3ffe9d77f3f39ff⟩=true :=
  subtree (d:=40) (w:=0xfc914f13b6) (s:=⟨0x2aaa955752d31aa,0x3ffe9d77f3f39ff⟩)
    (by decide +kernel) cut33

private theorem cut35 : dead 649 ⟨0x115152aa5454545,0x39797baa5e5e5e5⟩=true := by decide +kernel

private theorem cut36 : dead 650 ⟨0x29696baa5a5a5a5,0x39f9fbff7e7e7e7⟩=true :=
  subtree (d:=1) (w:=0x1) (s:=⟨0x29696baa5a5a5a5,0x39f9fbff7e7e7e7⟩)
    (by decide +kernel) cut35

theorem cut37 : dead 716 ⟨0x2e54b2ab5565a50,0x3f54bbfff577e78⟩=true :=
  subtree (d:=66) (w:=0x2d563e7104ce15d73) (s:=⟨0x2e54b2ab5565a50,0x3f54bbfff577e78⟩)
    (by decide +kernel) cut36

end Rule30.LampStop.Carrier29.RailLock.Checked
