import Rule30.GridLogicLiteralCode
import Rule30.GridLogicCoupling

/-!
The next initial bit at site -48 is the actual XOR operand.
This library and the unconditional-guard library are independent.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Plan.Packed (ones)
open DelayWord (replace)

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem literal_batch0 : ∀ i : Batch,
    PairCheck literalCode (input 0 i) := by
  unfold PairCheck
  decide +kernel

theorem literal_batch1 : ∀ i : Batch,
    PairCheck literalCode (input 1 i) := by
  unfold PairCheck
  decide +kernel

theorem literal_batch2 : ∀ i : Batch,
    PairCheck literalCode (input 2 i) := by
  unfold PairCheck
  decide +kernel

theorem literal_batch3 : ∀ i : Batch,
    PairCheck literalCode (input 3 i) := by
  unfold PairCheck
  decide +kernel

theorem literal_check : ∀ s : Input, PairCheck literalCode s :=
  groups _ literal_batch0 literal_batch1 literal_batch2 literal_batch3

theorem last_zero : literalCode 38=0 := by decide +kernel

def lit (k : Key) (s : Input) (w : Digits) := board literalCode 38 k s w

theorem literal (k : Key) (s : Input) (w : Digits) :
    let x := lit k s w
    x (-48)=w 0 ∧ run x 48 1=value k s ∧ run x 49 1=(value k s ^^ w 0) :=
  ⟨(raw_cell _ _ _ _).1,raw_pair last_zero literal_check k s w⟩

theorem following (k : Key) (s : Input) :
    ∃ a : Product.Mask,∀ w : Digits,
      let x := lit k s w
      run x 48 1=value k s ∧
      run x 49 1=(value k s ^^ w 0) ∧
      run x 51 1=Product.applyGate a (value k s ^^ w 0) (w 1) (w 2) :=
  two_gates last_zero literal_check k s

theorem switch (k : Key) (s : Input) (w : Digits) :
    let x := lit k s w
    let y := run x 48
    let z := replace y 1 (!y 1)
    step z 1=(run x 49 1 ^^ !y 2) ∧
      (y 2=true → run z 2 1= !run x 50 1) :=
  ⟨immediate _,fun h => second_tick h⟩

end Rule30.Grid.Logic
