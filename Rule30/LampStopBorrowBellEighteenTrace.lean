import Rule30.LampStopBorrowBellPeriodic
import Rule30.Packet

/-!
A period-18 column can be propagated west one site at a time.
The only information needed from its eastern neighbor is the OR
with the current bit. Each word holds one bit per clock phase.
-/
namespace Rule30.LampStop.Borrow.Bell.Eighteen
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 12000

abbrev Pair := Nat × Nat
def rotate (a : Nat) := ((a%2^18) >>> 1) ||| (a <<< 17)
def left (v : Pair) : Pair :=
  let u := ((rotate v.1) ^^^ v.2) % 2^18
  (u,(u ||| v.1)%2^18)
def seek (v : Pair) : Nat → Pair
  | 0 => v
  | n+1 => seek (left v) n

def Tape (x : Row) (j : Int) (v : Pair) :=
  ∀t,(run x t j=v.1.testBit (t%18)) ∧
    (run x t j || run x t (j+1))=v.2.testBit (t%18)

variable {x : Row} {j : Int} {v : Pair}

theorem rotate_bit (a t : Nat) : (rotate a).testBit (t%18)=a.testBit ((t+1)%18) := by
  rw [rotate,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  by_cases h : t%18=17
  · rw [h,show (t+1)%18=0 by omega]
    simp
  rw [decide_eq_false (show ¬17≤t%18 by omega),Bool.false_and,Bool.or_false,
    decide_eq_true (show 1+t%18<18 by omega),Bool.true_and,show 1+t%18=(t+1)%18 by omega]

theorem Tape.prepend (h : Tape x j v) : Tape x (j-1) (left v) := by
  intro t
  have d : run x t (j-1)=(run x (t+1) j ^^ (run x t j || run x t (j+1))) := by
    simp [run,Rule30.step,localRule]
  have b : run x t (j-1)=(left v).1.testBit (t%18) := by
    rw [d,(h (t+1)).1,(h t).2,left]
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (show t%18<18 by omega),
      Bool.true_and,Nat.testBit_xor,rotate_bit]
  refine ⟨b,?_⟩
  rw [b,Int.sub_add_cancel,(h t).1,left]
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (show t%18<18 by omega),
    Bool.true_and,Nat.testBit_or]

theorem Tape.traverse (h : Tape x j v) (n : Nat) : Tape x (j-↑n) (seek v n) := by
  induction n generalizing j v with
  | zero => simpa [seek] using h
  | succ n ih =>
    rw [seek,show j-↑(n+1)=j-1-↑n by omega]
    exact ih h.prepend

end Rule30.LampStop.Borrow.Bell.Eighteen
