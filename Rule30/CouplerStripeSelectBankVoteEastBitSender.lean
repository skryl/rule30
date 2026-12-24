import Rule30.CouplerStripeSelectBankVoteEastBitFrames

/-! After twelve ticks the new answer is high and the
adjacent operand is the complement of the eastern input. A
one-tick wait precedes the first CNOT. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Dial

variable {x : Row} {s : Nat} {b : Bool}

theorem look (h : Fast.Top (right x s) (-19) (send b)) (t i : Nat) :
    right x (s+t) (-19+↑i)=(Select.evolve (send b) t).testBit i := by
  rw [Switch.Register.add]
  exact Select.sound (show Select.Match (right x s) (-19) (send b) (i+2*t+1)
    from fun j _ => h j) t i (by omega)

theorem produced (h : Fast.Top (right x s) (-19) (send b)) :
    right x (s+12) (-17)=true ∧ right x (s+12) (-18)=(!b) ∧
      right x (s+12) (-16)=true ∧ right x (s+13) (-16)=false ∧
      right x (s+14) (-18)=b := by
  refine ⟨(look h 12 2).trans ?_,(look h 12 1).trans ?_,
    (look h 12 3).trans ?_,(look h 13 3).trans ?_,(look h 14 1).trans ?_⟩
  all_goals cases b <;> decide +kernel

theorem candidates (h : Fast.Top (right x s) (-19) (recv b)) :
    right x s (-16)=(!b) ∧ right x s (-17)=(!b) ∧ right x s (-18)=b ∧
      right x s (-19)=b := by
  refine ⟨(h 3).trans ?_,(h 2).trans ?_,(h 1).trans ?_,(h 0).trans ?_⟩
  all_goals cases b <;> decide

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
