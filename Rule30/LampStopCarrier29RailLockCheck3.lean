import Rule30.LampStopCarrier29RailLockCheck2

/-! Kernel checks along the 293-ray carrier and its alternative paths.
Each cut is a pair of 58-bit masks and a remaining depth. -/
namespace Rule30.LampStop.Carrier29.RailLock.Checked
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 800000000

private theorem cut18 : dead 146 ⟨0x3aaab96baa6ad55,0x3ffebdfbff7affd⟩=true := by decide +kernel

private theorem cut19 : dead 176 ⟨0x3354af56b2d699c,0x3bfeefffbbffdde⟩=true :=
  subtree (d:=30) (w:=0x390a1f8d) (s:=⟨0x3354af56b2d699c,0x3bfeefffbbffdde⟩)
    (by decide +kernel) cut18

private theorem cut20 : dead 170 ⟨0x196b4c68cd0aba9,0x3dffee78ef0abfd⟩=true := by decide +kernel

private theorem cut21 : dead 176 ⟨0xcab50a94d29663,0x2eabf8a9ef29773⟩=true :=
  subtree (d:=6) (w:=0x3c) (s:=⟨0xcab50a94d29663,0x2eabf8a9ef29773⟩)
    (by decide +kernel) cut20

private theorem cut22 : dead 177 ⟨0x2aaae8a9ab29552,0x2afef8fdebbdd52⟩=true :=
  fork (s:=⟨0x2aaae8a9ab29552,0x2afef8fdebbdd52⟩) (by decide +kernel) cut19 cut21

private theorem cut23 : dead 245 ⟨0x1a9aa5555555515,0x3f9ff75557fff95⟩=true :=
  subtree (d:=68) (w:=0x2723b58256b3fdf95) (s:=⟨0x1a9aa5555555515,0x3f9ff75557fff95⟩)
    (by decide +kernel) cut22

private theorem cut24 : dead 356 ⟨0x2aaaa7aaae6296a,0x3ffff7ffff7297f⟩=true :=
  subtree (d:=111) (w:=0x6fd8ff9bfdc2caca242c3704e489) (s:=⟨0x2aaaa7aaae6296a,0x3ffff7ffff7297f⟩)
    (by decide +kernel) cut23

private theorem cut25 : dead 381 ⟨0x2aaaaaaacf94aab,0x3affffffefd4ffb⟩=true :=
  subtree (d:=25) (w:=0x805734) (s:=⟨0x2aaaaaaacf94aab,0x3affffffefd4ffb⟩)
    (by decide +kernel) cut24

theorem cut26 : dead 382 ⟨0x1ad555572854f5a,0x1fffffffa85effe⟩=true :=
  fork (s:=⟨0x1ad555572854f5a,0x1fffffffa85effe⟩) (by decide +kernel) cut17 cut25

end Rule30.LampStop.Carrier29.RailLock.Checked
