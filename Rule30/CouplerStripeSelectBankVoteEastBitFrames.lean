import Rule30.CouplerStripeSelectBankVoteEastBitLow

/-! The certified columns give the complete moving suffix
at the first two designated return times. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Dial

theorem frame (b : Bool) (t z : Nat) (w : z<2^54)
    (c : ∀i : Fin 54,Roll.atTime (code b) 54 t i.val=z.testBit i.val) :
    Fast.Top (right (row b) t) (-19) z := by
  have g : code b<2^54 := by cases b <;> decide
  intro i
  by_cases u : i<54
  · unfold right
    exact (Roll.read (load b) g (table b).1 t i u).trans (c ⟨i,u⟩)
  rw [East.quiet (seed b) _ _ (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem source (b : Bool) : Fast.Top (right (row b) date) (-19) (send b) :=
  frame b _ _ (by cases b <;> decide) (table b).2.1

theorem receiver (b : Bool) : Fast.Top (right (row b) (date+date)) (-19) (recv b) :=
  frame b _ _ (by cases b <;> decide) (table b).2.2.1

theorem cycle (b : Bool) : Cycle (row b) (-14) date := by
  have g := (source b).higher 5
  have u := (load b).higher 5
  have e : send b >>> 5=code b >>> 5 := by cases b <;> decide
  rw [e] at g
  intro i l
  rw [show i= -19+↑(5:Nat)+↑(i+14).toNat by omega,g,u]

theorem clock (b : Bool) : East.Clock (row b) date :=
  ⟨by decide,by decide,cycle b⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
