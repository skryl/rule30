import Rule30.CompassQueueFlareResendTrainAccept
import Lean.Elab.Term

/-! An autonomous step to the next Flare entrance, checked with both possible eastern neighbors. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise

open Center (word_bit)
open Center.Reverse (word short)
open Center.Masks (full pre zeroes repeatBlock pre_step repeat_bit zeroes_bit full_bit)
open Port (Rest Waiting doubleLow firstDouble)
set_option Elab.async false
variable {x : Row} {a : Int} {j k n t u : Nat}

def edge (l : Nat) := bit (53+39*↑l)

def upper : Nat := repeatBlock (2^15) (2^0x1e0e) 4

def block : Nat :=
  2^(3*8+4) |||
  2^(35*8+4) |||
  2^(99*8+4) |||
  2^(163*8+4) |||
  2^(227*8+4) |||
  2^(259*8+4) |||
  2^(291*8+4) |||
  2^(355*8+4) |||
  2^(419*8+4) |||
  2^(483*8+4)

def cover : Nat := repeatBlock (2^12) block 7
def stop : Nat := zeroes 19 2 ||| cover

def guardAt (t : Nat) (b : Bool) :=
  if t%11=2 then (if b then 0x8a2a else 0x0101)
  else if t%11=3 then (if b then 0x5515 else 0x1001)
  else if edge t=b then 65535 else 0

def enter (t : Nat) (b : Bool) (z : Nat) :=
  if guardAt t b=0 then full 19 else
    (full 19 ^^^ repeatBlock 16 (guardAt t b) 15) ||| pre 19 b z

def backward (t z : Nat) :=
  let v := enter t false z &&& enter t true z
  if t%11=9 then stop ||| v else
  if t=29 ∨ t=40 then upper ||| v else v

def test : Nat → Nat
  | 0 => stop
  | k+1 => backward (74-k) (test k)

def start : Nat := repeatBlock 4 1 17

def segment (k a : Nat) : Nat → Nat
  | 0 => a
  | i+1 => backward (74-(k+i)) (segment k a i)

theorem join {i k a b : Nat} (h : test k=a) (q : segment k a i=b) : test (k+i)=b := by
  suffices s : test (k+i)=segment k a i by exact s.trans q
  clear q
  induction i with
  | zero => exact h
  | succ i ih => rw [Nat.add_succ,test,segment,ih]

open Lean Elab

-- The elaborator proposes checkpoint values. Every step between
-- consecutive checkpoints is checked separately by the kernel.
elab "riseCheckpoint% " prev:ident k:num i:num : term => do
  let c ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo prev)
  let some (.lit (.natVal a)) := c.value? | throwError "expected a numeral"
  return mkRawNatLit (segment k.getNat a i.getNat)
elab "riseInitial%" : term => return mkRawNatLit stop

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise
