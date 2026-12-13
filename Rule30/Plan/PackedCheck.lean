import Rule30.Plan.PackedInput

/-!
Check each (left period, width) pair separately to bound the memory
needed by the kernel. The two alternating orientations are excluded
here and treated by Quiet.indistinguishable.
-/
namespace Rule30.Plan.Packed

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 20000

def Background (p l : Nat) : Prop :=
  (p = 3 ∧ l < 8) ∨ (p = 4 ∧ l < 16 ∧ l ≠ 5 ∧ l ≠ 10)

theorem checked {p l b : Nat} (bg : Background p l) (lo : 1 ≤ b) (hi : b ≤ 6) :
    check p l b = true := by
  have cases : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
  rcases bg with ⟨rfl, small⟩ | ⟨rfl, small, one, two⟩
  · have lengths : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
    rcases lengths with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · have lengths : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 6 ∨ l = 7 ∨
        l = 8 ∨ l = 9 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 := by omega
    rcases lengths with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Rule30.Plan.Packed
