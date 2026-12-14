import Rule30.WatchRayBit

/-!
A motion adapter sends every Duet state 1 or 3 into the side store.
All higher payload cells are unrestricted.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

def archive : Program :=
  turns 2 ++ pulses 44 16400189486783 ++ (.push 1 1 :: turns 17)

def stored (y : Nat) := y==Slot.one.pattern.bits ||
  y%2^Slot.delayed.pattern.size==Slot.delayed.pattern.bits

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000

theorem raised : check 12 70 stored archive ⟨42,[Duet.word 3]⟩=true := by
  decide +kernel

theorem lowered : check 8 Slot.alternate.pattern.size (· == Slot.alternate.pattern.bits)
    archive ⟨42,[Duet.word 1]⟩=true := by
  decide +kernel

end Rule30.Watched.Control.Motion.Vault.Ray
