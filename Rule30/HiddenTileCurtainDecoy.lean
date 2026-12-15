import Rule30.HiddenTileCurtainSeed

/-!
The ordinary short alarm 0010101101010 occurs during the entry
of every four-bit comparison. The full alarm remains silent.
Verify 7469 ticks on the upper suffix and recover it by backwards
uniqueness whenever a real comparison is reached.
-/
namespace Rule30.HiddenTile.Curtain.Decoy
open Restart (gap edge tone)
open Ruler (frame)

def goal : Nat := 0x2ad471b9d6bc6e75af152e213d4b884f7b2ad352cab4d471b436b26d0daf150e2118c3884f7b82d3dee0b4d47294351ca50daf1b9e2bc6e7884f52eaf3d4bab4d4b294fd2ca50dac9b9d6b26e7884632e2118cbab4f7b2ad3deca
def start : Nat := 0x3b8b6678fe967253b8fd6aa959ca41fcd265e43980ffbf30d89e34700f7c6d5addd3e78fd6f6e8449e83eb19a9666c7d56b3364957354808ee3d829841ab361de936569a80df30fad51fe7ae692188fe2538d307c9ea34d069dd7a59

def extend (n p : Nat) := p%2^734+2^734*(if n%2=0 then 341 else 170)

def check : Nat → Nat → Bool
  | 0, p => decide (p%2^734=goal)
  | n+1, p =>
    let z := extend (n+1) p
    decide (z%2^734=p%2^734 ∧ (z >>> 734)%512=tone 7475 (33733-(n+1)) ∧
      (6900≤n+1 → (z >>> (n+1-6900))%2^171≠mark) ∧
      (n+1=6777 → (z >>> 35)%2^13=Pace.mark)) && check n (tick z)

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
theorem verified : check 7469 start=true := by decide +kernel

end Rule30.HiddenTile.Curtain.Decoy
