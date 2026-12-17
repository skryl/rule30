import Rule30.GridLogicAddressCode
import Rule30.GridLogicOutput

/-!
The 65,536 functions can also select which fresh literal switches
the sensitivity of a gate. The address is computed in the row
itself and agrees with a one-site reading on the next tick.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Wire.Head (flip)
open Product (instruction state rowAt)
open Product.Memory (branch visible second)
open Plan.Packed (ones)

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem address_batch0 : ∀ i : Batch,
    slice (result addressCode (input 0 i) 22 34 1) 0=(target (input 0 i) ^^^ ones lanes) := by
  decide +kernel

theorem address_batch1 : ∀ i : Batch,
    slice (result addressCode (input 1 i) 22 34 1) 0=(target (input 1 i) ^^^ ones lanes) := by
  decide +kernel

theorem address_batch2 : ∀ i : Batch,
    slice (result addressCode (input 2 i) 22 34 1) 0=(target (input 2 i) ^^^ ones lanes) := by
  decide +kernel

theorem address_batch3 : ∀ i : Batch,
    slice (result addressCode (input 3 i) 22 34 1) 0=(target (input 3 i) ^^^ ones lanes) := by
  decide +kernel

theorem address_check : ∀ s : Input, slice (result addressCode s 22 34 1) 0=(target s ^^^ ones lanes) :=
  groups _ address_batch0 address_batch1 address_batch2 address_batch3

theorem address (k : Key) (s : Input) (w : Digits) :
    (!run (board addressCode 22 k s w) 34 3)=value k s := by
  have a := complement _ _ k s w 34 1 0 (by decide) (address_check s)
  rw [show -(↑(22:Nat):Int)-9+↑(34:Nat)+↑(0:Nat)=3 by decide] at a
  exact a

theorem chooses (k : Key) (s : Input) (w : Digits) :
    branch (rowAt 0 (packet s) (tape addressCode 22 k s w) 8)=value k s := by
  rw [visible]
  exact address k s w

theorem fresh (p : Library) (d : Nat) (k : Key) (s : Input) (w : Digits) (i : Nat) :
    tape p d k s (flip w i)=flip (tape p d k s w) (d+1+i) := by
  funext j
  by_cases h : j=d+1+i
  · subst j
    simp [tape,Wire.Head.flip,show ¬d+1+i=0 by omega,
      show ¬d+1+i≤d by omega,show d+1+i-d-1=i by omega]
  rw [Wire.Head.flip,if_neg h,tape,tape]
  split
  · rfl
  split
  · rfl
  rw [Wire.Head.flip,if_neg (by omega)]

/-- At tick 33 the address is already fixed. Toggling the second
incoming control flips the keep decision exactly on the positive
inputs of the original table. Neither input run contains edits. -/
theorem controls (k : Key) (s : Input) (w : Digits) :
    let x := tape addressCode 22 k s w
    let y := tape addressCode 22 k s (flip w 2)
    let a := instruction 0 (packet s) x 8
    let b := instruction 0 (packet s) y 8
    state 0 (packet s) x 8=state 0 (packet s) y 8 ∧
      (a.keep ^^ b.keep)=value k s := by
  dsimp only
  rw [fresh]
  have q := second 0 (packet s) (tape addressCode 22 k s w) (3*8)
  exact ⟨q.1,q.2.2.trans (chooses k s w)⟩

end Rule30.Grid.Logic
