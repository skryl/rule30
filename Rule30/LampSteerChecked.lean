import Rule30.LampSteerTable

/-! Check the 2048 physical branches in sixteen bounded batches. -/
namespace Rule30.LampSteer
set_option Elab.async false
set_option exponentiation.threshold 8192
set_option maxRecDepth 16000
set_option maxHeartbeats 60000000

private def block (i : Nat) := decide (∀ g : Fin 16, ∀ a : Input,
  check ⟨(16*i+g.val)%256,by omega⟩ a = true)

private theorem batch0 : block 0 = true := by decide +kernel
private theorem batch1 : block 1 = true := by decide +kernel
private theorem batch2 : block 2 = true := by decide +kernel
private theorem batch3 : block 3 = true := by decide +kernel
private theorem batch4 : block 4 = true := by decide +kernel
private theorem batch5 : block 5 = true := by decide +kernel
private theorem batch6 : block 6 = true := by decide +kernel
private theorem batch7 : block 7 = true := by decide +kernel
private theorem batch8 : block 8 = true := by decide +kernel
private theorem batch9 : block 9 = true := by decide +kernel
private theorem batch10 : block 10 = true := by decide +kernel
private theorem batch11 : block 11 = true := by decide +kernel
private theorem batch12 : block 12 = true := by decide +kernel
private theorem batch13 : block 13 = true := by decide +kernel
private theorem batch14 : block 14 = true := by decide +kernel
private theorem batch15 : block 15 = true := by decide +kernel

theorem checked (g : Op) (a : Input) : check g a = true := by
  have every (i : Nat) (h : i<16) : block i = true := by
    match i with
    | 0 => exact batch0
    | 1 => exact batch1
    | 2 => exact batch2
    | 3 => exact batch3
    | 4 => exact batch4
    | 5 => exact batch5
    | 6 => exact batch6
    | 7 => exact batch7
    | 8 => exact batch8
    | 9 => exact batch9
    | 10 => exact batch10
    | 11 => exact batch11
    | 12 => exact batch12
    | 13 => exact batch13
    | 14 => exact batch14
    | 15 => exact batch15
    | _+16 => omega
  have e := of_decide_eq_true (every (g.val/16) (by omega)) ⟨g.val%16,by omega⟩ a
  suffices f : (⟨(16*(g.val/16)+(g.val%16))%256,by omega⟩ : Op) = g by
    rw [←f]
    exact e
  exact Fin.ext (by dsimp;omega)

end Rule30.LampSteer
