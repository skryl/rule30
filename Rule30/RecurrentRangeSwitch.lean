import Rule30.RecurrentRangeData

/-! A mode change crosses 6,331 positions and replaces the entire
verified state. The latency below is sufficient for synchronization. -/
namespace Rule30.Recurrent.Range

set_option maxRecDepth 60000
set_option maxHeartbeats 80000000

def verify (w : Block) : Nat → Block → Bool
  | 0, z => z.fits w
  | n+1, z => decide (0<z.len) && decide (0<z.data) && verify w n z.cycle

theorem checked {w z : Block} {n : Nat} (h : verify w n z=true) :
    (Block.travel n z).fits w=true := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    rw [verify,Bool.and_eq_true] at h
    exact ih h.2

theorem disable : ∀ b, verify (code true true) 2336 (toggled false b mode)=true := by
  decide +kernel

theorem enable : verify (code false true) 2336 (toggled true true mode)=true := by
  decide +kernel

theorem changeMode (a b : Bool) : passes (toggled a b mode) 2336 (!a) true=true := by
  cases a with
  | false => exact checked (disable b)
  | true => cases b <;> exact checked enable

end Rule30.Recurrent.Range
