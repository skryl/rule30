import Rule30.GridFeedbackChain

/-!
The 8,192 lanes cover every function and every assignment of
five raw inputs. The packed cones end on specified cells at
ticks 71, 73 and 75. No later tape digit reaches these cells.
-/
namespace Rule30.Grid.Feedback.Chain
open Logic (Ternary slice result)
open Plan.Packed (ones ones_bit)
open Wire (Digits)

def peek (z i : Nat) := slice z i &&& ones 8192
def early := result table 0 65 71 7
def middle := result table 0 65 73 5
def late := result table 0 65 75 3
def product := arg 2 ^^^ (arg 0 &&& arg 1)
def write := truth ^^^ (product &&& arg 3) ^^^ arg 4

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

theorem first_table : peek early 4=arg 0 ∧
    (peek early 5 ||| peek early 6)=ones 8192 := by decide +kernel

theorem second_table : peek middle 2=product ∧
    (peek middle 3 ||| peek middle 4)=(arg 0 ||| arg 1) ∧
    peek middle 4=arg 0 := by decide +kernel

theorem third_table : peek late 0=write ∧ peek late 2=product := by decide +kernel

theorem sample (g : Ternary) (h : Five) (w : Digits) (t n i : Nat) (p : i<n) :
    (peek (result table 0 65 t n) i).testBit (lane g h).val=
      run (row g h w) t (-74+↑t+↑i) := by
  rw [peek,Nat.testBit_and,ones_bit,decide_eq_true (narrow g h),Bool.and_true,
    installed,Logic.slice_bit _ _ _ _ w _ _ _ p]
  rw [show -(↑(65:Nat):Int)-9= -74 by decide]

def bit (h : Five) (i : Nat) := h.val.testBit i
def firstValue (h : Five) := bit h 2 ^^ (bit h 0 && bit h 1)
def lastValue (g : Ternary) (h : Five) :=
  Logic.ternary g (triple h) ^^ (firstValue h && bit h 3) ^^ bit h 4

theorem product_bit (g : Ternary) (h : Five) :
    product.testBit (lane g h).val=firstValue h := by
  rw [product,Nat.testBit_xor,Nat.testBit_and,arg_bit,arg_bit,arg_bit]
  rfl

theorem write_bit (g : Ternary) (h : Five) :
    write.testBit (lane g h).val=lastValue g h := by
  rw [write,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_and,truth_bit,product_bit,arg_bit,arg_bit]
  rfl

theorem start (g : Ternary) (h : Five) (w : Digits) :
    let x := run (row g h w) 71
    x 1=bit h 0 ∧ Logic.awake x=true := by
  let read := fun z : Nat => z.testBit (lane g h).val
  have a := congrArg read first_table.1
  have b := congrArg read first_table.2
  dsimp only [read] at a b
  rw [early,sample g h w _ _ _ (by decide),arg_bit] at a
  rw [early,Nat.testBit_or,sample g h w _ _ _ (by decide),sample g h w _ _ _ (by decide),
    ones_bit,decide_eq_true (narrow g h)] at b
  exact ⟨a,b⟩

theorem first_write (g : Ternary) (h : Five) (w : Digits) :
    let y := run (row g h w) 73
    y 1=firstValue h ∧ Logic.awake y=(bit h 0 || bit h 1) ∧ y 3=bit h 0 := by
  let read := fun z : Nat => z.testBit (lane g h).val
  have a := congrArg read second_table.1
  have b := congrArg read second_table.2.1
  have c := congrArg read second_table.2.2
  dsimp only [read] at a b c
  rw [middle,sample g h w _ _ _ (by decide),product_bit] at a
  rw [middle,Nat.testBit_or,Nat.testBit_or,sample g h w _ _ _ (by decide),
    sample g h w _ _ _ (by decide),arg_bit,arg_bit] at b
  rw [middle,sample g h w _ _ _ (by decide),arg_bit] at c
  exact ⟨a,b,c⟩

theorem second_write (g : Ternary) (h : Five) (w : Digits) :
    let z := run (row g h w) 75
    z 1=lastValue g h ∧ z 3=firstValue h := by
  let read := fun z : Nat => z.testBit (lane g h).val
  have a := congrArg read third_table.1
  have b := congrArg read third_table.2
  dsimp only [read] at a b
  rw [late,sample g h w _ _ _ (by decide),write_bit] at a
  rw [late,sample g h w _ _ _ (by decide),product_bit] at b
  exact ⟨a,b⟩

end Rule30.Grid.Feedback.Chain
