import Rule30.CouplerStripeBankForkBits
import Rule30.CouplerStripeBankWindowErase

/-! Bridge the finite checkpoint machine to positive rays. The incoming two bits are the reference carrier at sites minus one and zero. Everything east of the recorded prefix is arbitrary. -/
namespace Rule30.WriteChain.Bank.ForkCheck
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x : Row} {t w : Nat}

def holds (x : Row) (t w : Nat) :=
  ∀i : Nat,i<214124 → w.testBit i=ray x t (↑i+1)

def tail (x : Row) := Agree 0 x background

theorem carrier (h : tail x) (t : Nat) (i : Nat) (l : i<2) :
    ray x t (↑i-1)= (Shield.drive t).testBit i := by
  have a : ∀s : Fin 4,∀j : Fin 2,
      ray background s.val (↑j.val-1)=(Shield.drive s.val).testBit j.val := by decide +kernel
  have b : ray background t=ray background (t%4) := by
    have f := Carrier.add background (4*(t/4)) (t%4)
    rw [Strip.Head.Train.Compare.Order.Bridge.Bank.period,show 4*(t/4)+t%4=t by omega] at f
    exact f
  have r : Agree 0 x background := h
  rw [r.after _ _ (by omega),b,show Shield.drive t=Shield.drive (t%4) by simp [Shield.drive]]
  exact a ⟨t%4,by omega⟩ ⟨i,l⟩

def extend (w b : Nat) := (w <<< 2) ||| b

theorem neighbor (h : tail x) (a : holds x t w) (j : Nat) (l : j<214126) :
    (extend w (Shield.drive t)).testBit j=ray x t (↑j-1) := by
  rw [extend,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases e : j<2
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.false_or,carrier h t j e]
  have z : (Shield.drive t).testBit j=false := by
    apply Nat.testBit_lt_two_pow
    have r := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤j by omega)
    unfold Shield.drive
    split <;> omega
  rw [z,Bool.or_false,decide_eq_true (by omega),Bool.true_and,a _ (by omega),
    show (↑(j-2:Nat):Int)+1=↑j-1 by omega]

theorem step (h : tail x) (a : holds x t w) :
    holds x (t+1) (pulse w (Shield.drive t)) := by
  intro i l
  change ((extend w (Shield.drive t)) ^^^ ((extend w (Shield.drive t) >>> 1) ||| w)).testBit i=_
  rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    neighbor h a _ (by omega),neighbor h a _ (by omega),a i l,Carrier.advance,localRule,
    show (↑i:Int)+1-2=↑i-1 by omega,show (↑(1+i:Nat):Int)-1=↑i+1-1 by omega]

end Rule30.WriteChain.Bank.ForkCheck
