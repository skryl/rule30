import Rule30.GridLogicOutputCode
import Rule30.GridLogicGroups

/-! Every four-input truth table at site 1, tick 33. -/
namespace Rule30.Grid.Logic
open Wire (Digits)

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem output_batch0 : ∀ i : Batch,
    slice (result outputCode (input 0 i) 23 33 1) 0=target (input 0 i) := by
  decide +kernel

theorem output_batch1 : ∀ i : Batch,
    slice (result outputCode (input 1 i) 23 33 1) 0=target (input 1 i) := by
  decide +kernel

theorem output_batch2 : ∀ i : Batch,
    slice (result outputCode (input 2 i) 23 33 1) 0=target (input 2 i) := by
  decide +kernel

theorem output_batch3 : ∀ i : Batch,
    slice (result outputCode (input 3 i) 23 33 1) 0=target (input 3 i) := by
  decide +kernel

theorem output_check : ∀ s : Input, slice (result outputCode s 23 33 1) 0=target s :=
  groups _ output_batch0 output_batch1 output_batch2 output_batch3

theorem output (k : Key) (s : Input) (w : Digits) :
    run (board outputCode 23 k s w) 33 1=value k s := by
  have a := high_bit _ _ k s w 33 1 0 (by decide) (output_check s)
  rw [show -(↑(23:Nat):Int)-9+↑(33:Nat)+↑(0:Nat)=1 by decide] at a
  exact a

theorem eighth (k : Key) (s : Input) (w : Digits) :
    Product.state 0 (packet s) (tape outputCode 23 k s w) 8=value k s := output k s w

end Rule30.Grid.Logic
