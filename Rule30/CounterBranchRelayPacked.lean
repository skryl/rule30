import Rule30.CounterBranchRelayField

/-! One exact step with both neighbours supplied by the periodic exterior. Every checked ray uses only this prefix, with no assumption about its eastern continuation. -/
namespace Rule30.CounterBranch.Relay
open Carrier (Agree ray)
open Transit.Wake
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def holds (v t w : Nat) :=
  ∀i : Nat,i<22643 → w.testBit i=ray (row v) t (↑i-134)

variable {v t w : Nat}

theorem initial (v : Nat) : holds v 0 v := by
  intro i l
  rw [start,row,if_neg (by omega),show (↑i-134+134:Int).toNat=i by omega]

def extend (x b : Nat) := (x <<< 2) ||| b

theorem neighbor (a : holds v t w) (j : Nat) (l : j<22645) :
    (extend w (drive t)).testBit j=ray (row v) t (↑j-136) := by
  rw [extend,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases e : j<2
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.false_or,edge v t j e]
  have z : (drive t).testBit j=false := by
    apply Nat.testBit_lt_two_pow
    have r := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤j by omega)
    unfold drive
    split <;> omega
  rw [z,Bool.or_false,decide_eq_true (by omega),Bool.true_and,a _ (by omega),
    show (↑(j-2:Nat):Int)-134=↑j-136 by omega]

theorem step (a : holds v t w) : holds v (t+1) (pulse w (drive t)) := by
  intro i l
  change ((extend w (drive t)) ^^^ ((extend w (drive t) >>> 1) ||| w)).testBit i=_
  rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    neighbor a _ (by omega),neighbor a _ (by omega),a i l,Carrier.advance,localRule,
    show (↑i:Int)-134-2=↑i-136 by omega,show (↑(1+i:Nat):Int)-136=↑i-134-1 by omega]

theorem chop (n i : Nat) : (mask n).testBit i=decide (i<n) := by
  rw [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

theorem several (a : holds v t w) (l : t%6=0) (d : Nat) :
    holds v (t+d) (small w d) := by
  induction d with
  | zero => exact a
  | succ d ih =>
    rw [←Nat.add_assoc,small,show drive d=drive (t+d) by
      rw [drive,drive,show (t+d)%6=d%6 by omega]]
    exact step ih

theorem full (a : holds v t w) (l : t%6=0) :
    holds v (t+6) (turn w) := by
  intro i b
  change (small w 6 &&& mask 22643).testBit i=_
  rw [Nat.testBit_and,chop,decide_eq_true b,Bool.and_true,several a l 6 i b]

theorem play (v n : Nat) : holds v (6*n) (blocks v n) := by
  induction n with
  | zero => exact initial _
  | succ n ih =>
    rw [Nat.mul_succ,blocks]
    exact full ih (by omega)

theorem read (a : holds v t w) {j : Nat} (l : j≤22508) :
    ray (row v) t j=bit w j := by
  rw [bit,a _ (by omega),show (↑(j+134:Nat):Int)-134=j by omega]

end Rule30.CounterBranch.Relay
