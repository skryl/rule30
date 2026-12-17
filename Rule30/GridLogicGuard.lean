import Rule30.GridLogicGuardCode
import Rule30.GridLogicAddress

/-!
A library with an unconditional handoff. On all 1,048,576
program/input pairs the cell to the east is low. The new operand
at site 0 is independent of any later tape digit. Its polarity can
depend on both the data and the program.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Wire.Head (lag operand time)
open DelayWord (replace)

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem guard_batch0 : ∀ i : Batch,
    slice (result guardCode (input 0 i) 38 48 2) 0=target (input 0 i) ∧
      slice (result guardCode (input 0 i) 38 48 2) 1=0 := by
  decide +kernel

theorem guard_batch1 : ∀ i : Batch,
    slice (result guardCode (input 1 i) 38 48 2) 0=target (input 1 i) ∧
      slice (result guardCode (input 1 i) 38 48 2) 1=0 := by
  decide +kernel

theorem guard_batch2 : ∀ i : Batch,
    slice (result guardCode (input 2 i) 38 48 2) 0=target (input 2 i) ∧
      slice (result guardCode (input 2 i) 38 48 2) 1=0 := by
  decide +kernel

theorem guard_batch3 : ∀ i : Batch,
    slice (result guardCode (input 3 i) 38 48 2) 0=target (input 3 i) ∧
      slice (result guardCode (input 3 i) 38 48 2) 1=0 := by
  decide +kernel

theorem guard_check : ∀ s : Input, slice (result guardCode s 38 48 2) 0=target s ∧
      slice (result guardCode s 38 48 2) 1=0 :=
  groups _ guard_batch0 guard_batch1 guard_batch2 guard_batch3

def guard (k : Key) (s : Input) (w : Digits) := board guardCode 38 k s w

theorem pair (k : Key) (s : Input) (w : Digits) :
    let y := run (guard k s w) 48
    y 1=value k s ∧ y 2=false := by
  have a := high_bit _ _ k s w 48 2 0 (by decide) (guard_check s).1
  have b := low_bit _ _ k s w 48 2 1 (by decide) (guard_check s).2
  rw [show -(↑(38:Nat):Int)-9+↑(48:Nat)+↑(0:Nat)=1 by decide] at a
  rw [show -(↑(38:Nat):Int)-9+↑(48:Nat)+↑(1:Nat)=2 by decide] at b
  exact ⟨a,b⟩

theorem xor_gate (k : Key) (s : Input) (w : Digits) :
    let y := run (guard k s w) 48
    run (guard k s w) 49 1=(value k s ^^ y 0) ∧
      ∀ a b,step (replace (replace y 1 a) 0 b) 1=(a ^^ b) := by
  let y := run (guard k s w) 48
  have a : y 1=value k s := (pair k s w).1
  have b : y 2=false := (pair k s w).2
  change step y 1=(value k s ^^ y 0) ∧ _
  constructor
  · change (y 0 ^^ (y 1 || y 2))=_
    rw [a,b,Bool.or_false,Bool.xor_comm]
  intro i j
  let z := replace (replace y 1 i) 0 j
  change (z 0 ^^ (z 1 || z 2))=_
  simp [z,replace,b,Bool.xor_comm]

theorem supplied (k : Key) (s : Input) (w : Digits) :
    let v := Wire.Head.flip w 0
    run (guard k s w) 48 0≠run (guard k s v) 48 0 ∧
      run (guard k s w) 49 1≠run (guard k s v) 49 1 := by
  dsimp only [guard,board]
  rw [fresh]
  have d := Wire.Head.flipped (tape guardCode 38 k s w) (38+1+0)
  have a := Product.enters 0 (packet s) (t:=39) (k:=0) d
  rw [Int.natCast_zero,Int.neg_zero] at a
  exact ⟨a.1,(Wire.Stream.every 0 (packet s) d).2.1⟩

theorem cascade (k : Key) (s : Input) (w : Digits) (j : Nat) :
    let x := guard k s w
    let t := time x 1 48 j
    let y := run x t
    time x 1 48 1=49 ∧ 48+j≤t ∧ t≤48+2*j ∧
      run x (time x 1 48 (j+1)) 1=(y 1 ^^ operand y 1) ∧
      run (replace y 1 (!y 1)) (lag y 1) 1= !run x (time x 1 48 (j+1)) 1 := by
  let x := guard k s w
  have b : run x 48 (1+1)=false := (pair k s w).2
  have l : time x 1 48 1=49 := by
    rw [time,time,lag,b,if_neg (by decide)]
  exact ⟨l,(Wire.Head.speed _ _ _ _).1,(Wire.Head.speed _ _ _ _).2,
    Wire.Head.chain x 1 48 j⟩

end Rule30.Grid.Logic
