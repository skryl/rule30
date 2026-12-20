import Rule30.RingScan
import Rule30.Plan.Packed

/-! Packed Rule 30 in the frame of the growing right boundary.
No guard cells are needed because each low prefix evolves autonomously. -/
namespace Rule30.RingScan.Packed
open Plan.Packed (pack pack_bit)
set_option Elab.async false

def advance (n : Nat) := n ^^^ ((n <<< 1) ||| (n <<< 2))
def packed (x : Tape) (bound : Nat) : Nat → Nat
  | 0 => pack x bound
  | t+1 => advance (packed x bound t)

theorem fast (x : Tape) (bound t i : Nat) (l : i<bound) :
    (packed x bound t).testBit i=steps x t i := by
  induction t generalizing i with
  | zero => rw [packed,pack_bit,decide_eq_true l,Bool.true_and];rfl
  | succ t ih =>
    rw [packed,advance,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,steps]
    match i with
    | 0 => simp [push,ih _ l]
    | 1 => simp [push,ih _ l,ih 0 (by omega)]
    | i+2 =>
      rw [push,decide_eq_true (by omega),decide_eq_true (by omega),
        Bool.true_and,Bool.true_and,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl

end Rule30.RingScan.Packed
