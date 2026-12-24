import Rule30.CouplerStripeSelectBankVoteEastBitCheck

/-! The two arbitrary finite inputs differ exactly at
site 33. The top certificate includes the permanent blank tail. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Dial

theorem seed (b : Bool) : Seed (row b) 34 := word [false,b]

theorem load (b : Bool) : Fast.Top (row b) (-19) (code b) := by
  have a : ∀b : Bool,∀i : Fin 54,row b (-19+↑i.val)=(code b).testBit i.val := by
    decide +kernel
  have u : code b<2^54 := by cases b <;> decide
  intro i
  by_cases e : i<54
  · exact a b ⟨i,e⟩
  rw [(seed b).east _ (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem literal (b : Bool) : row b 33=b := read [false,b] 1 (by simp)

theorem oneBit (i : Int) (l : i≠33) : row false i=row true i := by
  by_cases v : i≤31
  · exact ((seed false).west _ v).trans ((seed true).west _ v).symm
  by_cases y : 34<i
  · rw [(seed false).east _ (by omega),(seed true).east _ (by omega)]
  obtain rfl|rfl : i=32 ∨ i=34 := by omega
  all_goals decide

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
