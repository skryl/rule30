import Rule30.CouplerStripeBankForkPhysical
import Rule30.CouplerStripeBankForkCompute
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkHugeAddress

/-! One initial control chooses the first surviving ray of a second input. At a common unbounded sequence of times the chosen ray reads the original input without decoding. -/
namespace Rule30.WriteChain.Bank.ForkCheck
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

theorem certificate : Fork.certificate := sound verified

theorem address (q : Bool) (t : Nat) (l : 310000≤t) :
    Fork.Address (Fork.huge q false) (Fork.huge q true) t (Fork.destination q) :=
  Fork.hugeAddress certificate q t l

theorem readAt (q r : Bool) (k : Nat) :
    ray (Fork.huge q r) (310016+32*k) (Fork.destination q)=r :=
  Fork.hugeRead certificate q r k

theorem simultaneous (q r : Bool) (k : Nat) :
    ray (Fork.huge q r) (310016+32*k) 30=q ∧
    ray (Fork.huge q r) (310016+32*k) (Fork.destination q)=r := by
  refine ⟨?_,readAt q r k⟩
  have a := (Fork.through q r).after (310016+32*k) 30 (by decide)
  have b (n : Nat) : ray (Window.pins q r) (8*n) 30=q := by
    induction n with
    | zero => exact (Window.literalPins q r).1
    | succ n ih =>
      have f := flips (Window.lower q r) (8*n+4)
      have e := flips (Window.lower q r) (8*n)
      simp only [Strip.Head.Train.Compare.Order.Bridge.Bank.get,Shield.firstRank,show span 0=4 by rfl,Nat.zero_add,
        show (↑(30:Nat):Int)=30 by rfl] at f e
      rw [show 8*(n+1)=8*n+4+4 by omega,f,e,Bool.not_not,ih]
  rw [a,show 310016+32*k=8*(38752+4*k) by omega,b]

end Rule30.WriteChain.Bank.ForkCheck
