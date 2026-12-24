import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanCircuit

/-! Truncating the evolving prefix between checkpoints is exact.
The first candidate above 400 needs only 87868 recorded cells.
All larger indices can be dropped after any number of ticks. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
open Carrier (ray Agree)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

def frame (z t : Nat) := word z t 87868

theorem value (z t k : Nat) (l : k<87868) :
    (frame z t).testBit k=ray (tape z) t k := by
  rw [frame,word,Nat.testBit_and,ones_bit,decide_eq_true l,Bool.and_true,atRay]

theorem compose (z i n : Nat) : frame (frame z i) n=frame z (i+n) := by
  have v : word (frame z i) 0 87868=word z i 87868 := by
    simp [frame,word,evolve,Nat.and_assoc]
  have g := (same v).after n
  rw [←Carrier.add,←Carrier.add,Nat.zero_add] at g
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases a : k<87868
  · rw [value _ _ _ a,value _ _ _ a]
    exact g k (by omega)
  simp [frame,word,Nat.testBit_and,ones_bit,a]

theorem join (z v w i n j : Nat) (h : frame z i=v) (e : frame v n=w)
    (l : i+n=j) : frame z j=w := by
  rw [←l,←compose,h,e]

def checkpoint := frame 0x2473 176768

def high (x : Nat) (t : Nat) := (frame x t).testBit 87867

def low (x : Nat) (t : Nat) := frame x t &&& ones 87867

def verified (x : Nat) :=
  (low x 16 == low x 0) && (frame x 32 == frame x 0) &&
  (high x 16 != high x 32)

theorem finish (v : Nat) (h : frame 0x2473 176768=v) (e : verified v=true) :
    verified checkpoint=true := by rw [checkpoint,h,e]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
