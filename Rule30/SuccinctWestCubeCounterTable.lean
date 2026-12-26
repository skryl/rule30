import Rule30.SuccinctWestCubeCounterStep
import Rule30.SuccinctWestCubeRun

/-! Extra columns in front of the existing 256 lanes. The low
digit of the new register is immediately west of the former target,
and the high digit is one step farther west. Every column is checked
against 8576 ordinary steps per section. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 92000000

def head (m : Fin 4) : Nat :=
  match m.val with
  | 0 => 0x14351e03063d0f2129172100050d23013b043d322a3c2f1005260132293c000036123d2e2b3938020a310a0d03393b120d10282d323900323302100d36380000
  | 1 => 0xebcae1fcf9c2f0ded6e8defffaf2dcfec4fbc2cdd5c3d0effad9fecdd6c3ffff0a113d1e2809083e363e0a323f0604120e13172d0e090c3e303d2c0235070000
  | 2 => 0x14351e03063d0f2129172100050d23013b043d322a3c2f1005260132293c0000c9edc2d1d4c6c7fdf5cef5f2fcc6c4edf2efd7d2cdc6ffcdccfdeff2c9c7ffff
  | _ => 0xebcae1fcf9c2f0ded6e8defffaf2dcfec4fbc2cdd5c3d0effad9fecdd6c3fffff5eec2e1d7f6f7c1c9c1f5cdc0f9fbedf1ece8d2f1f6f3c1cfc2d3fdcaf8ffff

def tail (m : Fin 4) : Nat :=
  match m.val with
  | 0 => 0x3014351e03063d0f2129172100050d23013b043d322a3c2f1005260132293c2f0236123d2e2b3938020a310a0d03393b120d10282d323900323302100d3638
  | 1 => 0xffcfebcae1fcf9c2f0ded6e8defffaf2dcfec4fbc2cdd5c3d0effad9fecdd6c32f320a113d1e2809083e363e0a323f0604120e13172d0e090c3e303d2c023507
  | 2 => 0x3014351e03063d0f2129172100050d23013b043d322a3c2f1005260132293cd0fdc9edc2d1d4c6c7fdf5cef5f2fcc6c4edf2efd7d2cdc6ffcdccfdeff2c9c7
  | _ => 0xffcfebcae1fcf9c2f0ded6e8defffaf2dcfec4fbc2cdd5c3d0effad9fecdd6c3d0cdf5eec2e1d7f6f7c1c9c1f5cdc0f9fbedf1ece8d2f1f6f3c1cfc2d3fdcaf8

def bundle (m : Fin 4) := join 256 2 (head m) Roll.bundle
def landed (m : Fin 4) := join 256 2 (tail m) Roll.landed

theorem first : rounds 25 (bundle 0) 16=landed 0 := by decide +kernel
theorem second : rounds 25 (bundle 1) 16=landed 1 := by decide +kernel
theorem third : rounds 25 (bundle 2) 16=landed 2 := by decide +kernel
theorem fourth : rounds 25 (bundle 3) 16=landed 3 := by decide +kernel

theorem verified (m : Fin 4) : rounds 25 (bundle m) 16=landed m := by
  have e : m=0 ∨ m=1 ∨ m=2 ∨ m=3 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact first
  · exact second
  · exact third
  exact fourth

end Rule30.Succinct.West.Wave.Cube.Counter
