import Rule30.CompassCases
import Lean.Elab.Term

/-!
Overapproximate the possible wake words by finite sets. Each
snapshot is an ordinary numeral, and every transition to the next
snapshot is independently checked by kernel reduction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Cases
open Lean Elab Term

elab "wakeSnapshot " i:num : term => do
  return mkNatLit (reach 0x47 17 i.getNat)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 24000000

theorem ones : reach 0xb8 8 2=0 := by decide +kernel

private theorem stage0 : reach 0x47 17 0=wakeSnapshot 0 := by decide +kernel

private theorem stage1 : reach 0x47 17 1=wakeSnapshot 1 := by
  rw [reach,stage0]
  decide +kernel

private theorem stage2 : reach 0x47 17 2=wakeSnapshot 2 := by
  rw [reach,stage1]
  decide +kernel

private theorem stage3 : reach 0x47 17 3=wakeSnapshot 3 := by
  rw [reach,stage2]
  decide +kernel

private theorem stage4 : reach 0x47 17 4=wakeSnapshot 4 := by
  rw [reach,stage3]
  decide +kernel

private theorem stage5 : reach 0x47 17 5=wakeSnapshot 5 := by
  rw [reach,stage4]
  decide +kernel

private theorem stage6 : reach 0x47 17 6=wakeSnapshot 6 := by
  rw [reach,stage5]
  decide +kernel

private theorem stage7 : reach 0x47 17 7=wakeSnapshot 7 := by
  rw [reach,stage6]
  decide +kernel

private theorem stage8 : reach 0x47 17 8=wakeSnapshot 8 := by
  rw [reach,stage7]
  decide +kernel

private theorem stage9 : reach 0x47 17 9=wakeSnapshot 9 := by
  rw [reach,stage8]
  decide +kernel

theorem zeros : reach 0x47 17 10=0 := by
  rw [reach,stage9]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Cases
