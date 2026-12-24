import Rule30.CouplerStripeBankForkTransport
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkHuge

/-! The two packed orbits are exactly the two low-control physical rows. A verified final Boolean implies the complete register certificate, including the infinite western half-lines. -/
namespace Rule30.WriteChain.Bank.ForkCheck
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

theorem outside (r : Bool) : tail (Fork.huge false r) := by
  intro j l
  rw [Fork.huge,if_neg (by omega),Window.pins,if_pos l]

theorem loaded (r : Bool) : holds (Fork.huge false r) 0 (start r) := by
  have b : ∀d : Bool,∀j : Fin 122,
      (start d).testBit j.val=Fork.huge false d (↑j.val+1) := by decide +kernel
  have h : ∀d : Bool,start d<2^122 := by decide +kernel
  intro i _
  rw [show ray (Fork.huge false r) 0=Fork.huge false r by funext j;simp [ray,Rule30.run]]
  by_cases a : i<122
  · exact b r ⟨i,a⟩
  have u : start r<2^i := Nat.lt_of_lt_of_le (h r) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow u,Fork.huge,if_neg (by omega),Window.pins,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem checked {x y : Nat}
    (a : holds (Fork.huge false false) 310000 x)
    (b : holds (Fork.huge false true) 310000 y)
    (g : check x y=true) : Fork.certificate := by
  have c := advance (outside _) a (by decide) 4
  have d := advance (outside _) a (by decide) 8
  simp only [check,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at g
  obtain ⟨⟨⟨⟨⟨v,z⟩,p⟩,q⟩,r⟩,s⟩ := g
  exact ⟨shared (outside _) (outside _) a b v rfl,
    shared (outside _) (outside _) c a z (by decide),
    (read a).trans p,(read b).trans q,(read c).trans r,(read d).trans s⟩

theorem sound (g : computed=true) : Fork.certificate := by
  have f (r : Bool) := advance (outside r) (loaded r) (by decide) 77500
  exact checked (f false) (f true) g

end Rule30.WriteChain.Bank.ForkCheck
