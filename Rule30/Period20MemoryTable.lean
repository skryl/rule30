import Rule30.Period20MemoryWind

/-! Two recurrent instructions. At delay zero the trigger flips the store and the target. At delay one the store controls the target. Both restore the trigger and eastern program. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def loadedWord (long b go y : Bool) :=
  let rest := if long then (if go then 0x4e739d18 else 0xce739d18)
              else (if go then 0x518 else 0xd18)
  rest + 2*(!b).toNat + y.toNat

def spacing (long : Bool) := if long then 2560 else 160
def stored (long b go : Bool) := b ^^ (go && !long)
def target (long b go y : Bool) := y ^^ (go && (!long || !b))

set_option maxHeartbeats 24000000 in
theorem layout : ∀long b go y : Bool, ∀i : Fin (width long.toNat),
    (loadedWord long b go y).testBit i.val =
    if i.val=0 then y else seed b go long.toNat (18+↑i.val) := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 96000000 in
theorem execute : ∀long b go y : Bool,
    sweep (width long.toNat) (loadedWord long b go y) (spacing long) =
      loadedWord long (stored long b go) go (target long b go y) := by decide +kernel

end Rule30.Period20.Memory
