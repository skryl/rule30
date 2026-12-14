import Rule30.WatchRayBit

/-!
A second adapter restores the visible pair and the external bit to
identical values on both branches while writing a deeper bit.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

def hide : Program :=
  turns 2 ++ pulses 46 38482016704505 ++ (.push 1 1 :: turns 18)

set_option maxHeartbeats 500000000
set_option maxRecDepth 36000

theorem tucked : Effect ⟨42,Duet.word 3⟩ Slot.alternate.pattern hide := by
  exact checked (limit:=12) (by decide +kernel)

theorem away : Effect ⟨42,Duet.word 1⟩ Slot.routed.pattern hide := by
  exact checked (limit:=16) (by decide +kernel)

end Rule30.Watched.Control.Motion.Vault.Ray
