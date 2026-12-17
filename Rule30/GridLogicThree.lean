import Rule30.GridLogicThreeCode

/-!
Every three-input gate has a direct link to its successors for
two consecutive ticks. The first new operand is unmasked. The
second responds to the next digit with a data-dependent polarity.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Plan.Packed (ones ones_bit)
open Rotor.Front.Pair.Compass.Four (stripe)

def lower (z j : Nat) := slice z j &&& ones 256

def ThreeCheck (s : Triple) : Prop :=
  let z := result threeCode (triple s) 39 48 4
  let f := stripe s.val 8
  lower z 0=0 ∧ lower z 1=f ∧ lower z 2=0 ∧ lower z 3=f

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem three_check : ∀ s, ThreeCheck s := by
  unfold ThreeCheck
  decide +kernel

theorem three_zero (k : Ternary) (s : Triple) (w : Digits) :
    let y := run (board threeCode 39 (ternaryKey k) (triple s) w) 48
    y 0=false ∧ y 1=ternary k s ∧ y 2=false ∧ y 3=ternary k s := by
  let z := result threeCode (triple s) 39 48 4
  let y := run (board threeCode 39 (ternaryKey k) (triple s) w) 48
  have l (j : Nat) (h : j<4) : (lower z j).testBit k.val=y (↑j) := by
    have g := slice_bit threeCode 39 (ternaryKey k) (triple s) w 48 4 j h
    rw [show -(↑(39:Nat):Int)-9+↑(48:Nat)=0 by decide,Int.zero_add] at g
    rw [lower,Nat.testBit_and,ones_bit,decide_eq_true k.isLt,Bool.and_true]
    exact g
  have f : (stripe s.val 8).testBit k.val=ternary k s :=
    stripe.correct _ _ _ k.isLt
  have a := three_check s
  unfold ThreeCheck at a
  dsimp only at a
  obtain ⟨b,c,d,e⟩ := a
  let take := fun a : Nat => a.testBit k.val
  have b0 := congrArg take b
  have b1 := congrArg take c
  have b2 := congrArg take d
  have b3 := congrArg take e
  dsimp only [take] at b0 b1 b2 b3
  rw [l _ (by decide),Nat.zero_testBit] at b0 b2
  rw [l _ (by decide),f] at b1 b3
  exact ⟨b0,b1,b2,b3⟩

theorem three_fields (k : Ternary) (s : Triple) (w : Digits) :
    let y := run (three k s w) 48
    y 0=w 0 ∧ y 1=ternary k s ∧ y 2=false ∧ y 3=ternary k s := by
  obtain ⟨a,b,c,d⟩ := three_zero k s w
  have e := DelayWord.Ladder.toggle (above (p:=threeCode) (ternaryKey k) (triple s) w) 48
  obtain ⟨i,j⟩ := raw_cell threeCode (ternaryKey k) (triple s) w
  rw [Ruler.frame,Ruler.frame,show -48+↑(48:Nat)=(0:Int) by decide,a,i,j,
    show threeCode 38=0 by decide,Nat.zero_testBit,Bool.xor_false,Bool.xor_false] at e
  exact ⟨e,(side _ _ _ 1 (by decide)).trans b,
    (side _ _ _ 2 (by decide)).trans c,(side _ _ _ 3 (by decide)).trans d⟩

theorem three_repeat (k : Ternary) (s : Triple) (w : Digits) :
    let x := three k s w
    let y := run x 48
    let z := run x 49
    let f := ternary k s
    y 1=f ∧ z 1=(f ^^ w 0) ∧ run x 50 1=(f ^^ w 0 ^^ z 0) ∧
      directLink y ∧ directLink z := by
  let y := run (three k s w) 48
  let z := step y
  let f := ternary k s
  obtain ⟨a,b,c,d⟩ := three_fields k s w
  have e : z 1=(f ^^ w 0) := by
    change (y 0 ^^ (y 1 || y 2))=_
    unfold y
    rw [a,b,c,Bool.or_false,Bool.xor_comm]
  have g : z 2=false := by
    change (y 1 ^^ (y 2 || y 3))=false
    unfold y
    rw [b,c,d,Bool.false_or,Bool.xor_self]
  refine ⟨b,e,?_,(sensitive _).mpr c,(sensitive _).mpr g⟩
  change (z 0 ^^ (z 1 || z 2))=_
  rw [e,g,Bool.or_false,Bool.xor_comm]
  rfl

theorem three_supplied (k : Ternary) (s : Triple) (w : Digits) :
    let x := three k s w
    let z := three k s (Wire.Head.flip w 1)
    run x 49 0≠run z 49 0 ∧ run x 50 1≠run z 50 1 := by
  dsimp only [three,board]
  rw [fresh]
  have d := Wire.Head.flipped (tape threeCode 38 (ternaryKey k) (triple s) w) (38+1+1)
  have a := Product.enters 0 (packet (triple s)) (t:=40) (k:=0) d
  rw [Int.natCast_zero,Int.neg_zero] at a
  exact ⟨a.1,(Wire.Stream.every 0 (packet (triple s)) d).2.1⟩

end Rule30.Grid.Logic
