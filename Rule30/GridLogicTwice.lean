import Rule30.GridLogicTwiceCode
import Rule30.GridLogicReach

/-!
For every four-input function, a literal program sets site 1 at
tick 49 and enables two consecutive two-tick links at that site.
The last program digit is always a one, leaving site -49 low.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem twice_batch0 : ∀ i : Batch,
    ActiveCheck twiceCode (input 0 i) := by
  unfold ActiveCheck
  decide +kernel

theorem twice_batch1 : ∀ i : Batch,
    ActiveCheck twiceCode (input 1 i) := by
  unfold ActiveCheck
  decide +kernel

theorem twice_batch2 : ∀ i : Batch,
    ActiveCheck twiceCode (input 2 i) := by
  unfold ActiveCheck
  decide +kernel

theorem twice_batch3 : ∀ i : Batch,
    ActiveCheck twiceCode (input 3 i) := by
  unfold ActiveCheck
  decide +kernel

theorem twice_check : ∀ s,ActiveCheck twiceCode s :=
  groups _ twice_batch0 twice_batch1 twice_batch2 twice_batch3

theorem spacer_check : twiceCode 39=Plan.Packed.ones lanes := by decide +kernel

def twice (k : Key) (s : Input) (w : Digits) := board twiceCode 40 k s w

theorem common (k : Key) (s : Input) (w : Digits) : twice k s w (-49)=false := by
  have e := Product.literal 0 (packet s) (tape twiceCode 40 k s w) 40
  dsimp only at e
  rw [show Wire.Stream.beginTime 0=9 from rfl,show -↑(9+40:Nat)=(-49:Int) by decide,
    show Wire.Beat.clock 0 (-49)=true by decide,
    show tape twiceCode 40 k s w 40=(twiceCode 39).testBit k.val by simp [tape],
    spacer_check,Plan.Packed.ones_bit,
    decide_eq_true (show k.val<lanes from k.isLt),Bool.xor_self] at e
  exact e

theorem repeated (k : Key) (s : Input) (w : Digits) :
    let x := twice k s w
    let y := run x 49
    let z := run x 51
    y 1=value k s ∧ twoLink y ∧ z 1=(y 1 ^^ source y) ∧
      twoLink z ∧ run x 53 1=(z 1 ^^ source z) :=
  successive twice_check k s w

end Rule30.Grid.Logic
