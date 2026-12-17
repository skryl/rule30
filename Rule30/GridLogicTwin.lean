import Rule30.GridLogicTwinCode

/-!
A binary truth table delivers F to site 1. Two entirely fresh
literal bits q and r then act as successive XOR operands. The first
operand becomes the control of the third delay.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Plan.Packed (ones ones_bit)
open Rotor.Front.Pair.Compass.Four (stripe)

def bits (n : Nat) (v : Bool) := if v then ones n else 0

theorem bits_read (v : Bool) {n i : Nat} (h : i<n) : (bits n v).testBit i=v := by
  cases v <;> simp [bits,ones_bit,h]

def TwinCheck (s : Batch) (q r : Bool) : Prop :=
  let word := result (extend twinCode 29 q r) (pairInput s) 31 39 6
  let f := stripe s.val 4
  let a := bits 16 q
  let b := bits 16 r
  clipped word 0=((a ||| f) ^^^ b) ∧
    clipped word 1=a ∧ clipped word 2=f ∧ clipped word 3=0 ∧
    clipped word 4=f ∧ (clipped word 4 ||| clipped word 5)=f

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem twin_batch0 : ∀ q r,TwinCheck 0 q r := by
  unfold TwinCheck
  decide +kernel

theorem twin_batch1 : ∀ q r,TwinCheck 1 q r := by
  unfold TwinCheck
  decide +kernel

theorem twin_batch2 : ∀ q r,TwinCheck 2 q r := by
  unfold TwinCheck
  decide +kernel

theorem twin_batch3 : ∀ q r,TwinCheck 3 q r := by
  unfold TwinCheck
  decide +kernel

theorem twin_check (s : Batch) (q r : Bool) : TwinCheck s q r := by
  have f : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by decide +revert
  rcases f with h|h|h|h
  · rw [h];exact twin_batch0 _ _
  · rw [h];exact twin_batch1 _ _
  · rw [h];exact twin_batch2 _ _
  rw [h];exact twin_batch3 _ _

theorem fields (k : Binary) (s : Batch) (w : Digits) :
    let x := run (twin k s w) 39
    let f := binary k s
    x (-1)=((w 0 || f) ^^ w 1) ∧ x 0=w 0 ∧ x 1=f ∧ x 2=false ∧ x 3=f ∧
      (x 3 || x 4)=f := by
  let a := extend twinCode 29 (w 0) (w 1)
  let word := result a (pairInput s) 31 39 6
  let y := run (twin k s w) 39
  have c (j : Nat) (l : j<6) : (clipped word j).testBit k.val=y (-1+↑j) := by
    unfold y twin
    rw [expanded]
    exact clipped_bit _ _ _ _ _ l
  have u : (stripe s.val 4).testBit k.val=binary k s :=
    stripe.correct _ _ _ k.isLt
  have g := twin_check s (w 0) (w 1)
  unfold TwinCheck at g
  dsimp only at g
  obtain ⟨b,d,e,h,i,m⟩ := g
  let take := fun a : Nat => a.testBit k.val
  have b0 := congrArg take b
  have b1 := congrArg take d
  have b2 := congrArg take e
  have b3 := congrArg take h
  have b4 := congrArg take i
  have b5 := congrArg take m
  dsimp only [take] at b0 b1 b2 b3 b4 b5
  rw [Nat.testBit_xor,Nat.testBit_or,u,bits_read _ k.isLt,bits_read _ k.isLt,c _ (by decide)] at b0
  rw [bits_read _ k.isLt,c _ (by decide)] at b1
  rw [u,c _ (by decide)] at b2 b4
  rw [Nat.zero_testBit,c _ (by decide)] at b3
  rw [Nat.testBit_or,u,c _ (by decide),c _ (by decide)] at b5
  exact ⟨b0,b1,b2,b3,b4,b5⟩

end Rule30.Grid.Logic
