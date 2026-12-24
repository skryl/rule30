import Rule30.CouplerStripeSelectMailboxFlight

/-! An occupied slot and the recurring logic meet in the same 41-cell window after any waiting time. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Strip.Head.Train.Compare.Order.Bridge.Bank

def head (q : Bool) := Fork.evolve (Logic.code false q) 41
def block (q : Bool) (v : Data) := step (packet v) ||| (head q <<< 6)

theorem recur (q : Bool) : Clock.Returns (Logic.refRow q) 34 41 8 := by
  have h : Fork.word (Logic.code false q) (41+8) 35=Fork.word (Logic.code false q) 41 35 := by
    cases q <;> decide +kernel
  exact Fork.returns h

theorem blockLow (v : Data) (q : Bool) (i : Fin 4) :
    (block q v).testBit i.val=(step (packet v)).testBit i.val := by
  simp [block,Nat.testBit_shiftLeft,show ¬6≤i.val by omega]

theorem blockHigh (v : Data) (q : Bool) (i : Nat) (l : 4≤i) :
    (block q v).testBit i=Fork.tape (head q) (-6+↑i) := by
  have e : (step (packet v)).testBit i=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show step (packet v)<2^4 from
      (show ∀a b c : Bool,step (packet ⟨a,b,c⟩)<2^4 by decide) _ _ _)
      (Nat.pow_le_pow_right (by decide) l))
  rw [block,Nat.testBit_or,e,Bool.false_or,Nat.testBit_shiftLeft,Fork.tape]
  by_cases w : 6≤i
  · simp [w,show ¬(-6+(↑i:Int)<0) by omega,show (-6+(↑i:Int)).toNat=i-6 by omega]
  simp [w,show -6+(↑i:Int)<0 by omega]

variable {x : Row} {a b : Bool} {k : Nat} {v : Data}

theorem east (h : incoming x a b k v) (j : Int) (l : -2≤j) (r : j≤34) :
    ray x (scan k) j=Fork.tape (head (Logic.q a b)) j := by
  have p : Shared (front k+1) x (Logic.seed a b) := fun i m => h.2 _ (by omega)
  have g := p.after (scan k) (j-2*↑(scan k)) (by unfold front scan;omega)
  rw [Switch.Register.west,Switch.Register.west,Int.sub_add_cancel] at g
  rw [g,Logic.interior _ _ _ _ (by unfold Logic.edge scan;omega)]
  have y := (recur (Logic.q a b)).times k j r
  exact y.trans (congrFun (Fork.physical (Logic.code false (Logic.q a b)) 41) j)

theorem meet (h : incoming x a b k v) :
    Match (right x (scan k)) (front k-3) (block (Logic.q a b) v) 41 := by
  intro i l
  by_cases g : i<4
  · exact (approach h i g).trans (blockLow v (Logic.q a b) ⟨i,g⟩).symm
  rw [Switch.Register.west,show front k-3+↑i+2*↑(scan k)= -6+↑i by unfold front scan;omega,
    east h _ (by omega) (by omega),blockHigh _ _ _ (by omega)]

end Rule30.WriteChain.Select.Mailbox
