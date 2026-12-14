import Rule30.TappedPack
import Rule30.Interleave

namespace Rule30.Ruler.Tapped.Six
open CoupledCPU CoupledCPU.Interleave
def upper (x : Row) : State := ((x (-12),x (-18)),(x (-15),x (-19)))

def upperBits (a : Nat) : State :=
  ((a.testBit 8,a.testBit 2),(a.testBit 5,a.testBit 1))

theorem Strip.upper {x : Row} {a : Nat} (h : Strip x a) : Six.upper x=upperBits a := by
  rw [upperBits,h.body 8 (by decide),h.body 2 (by decide),
      h.body 5 (by decide),h.body 1 (by decide)];rfl

def word : Nat → Nat
  | 0 => 0xfbf11eca4c
  | 1 => 0xfbf11ecb2d
  | 2 => 0xfbf11eca6b
  | 3 => 0xfbf11ecb02
  | 4 => 0xfbf11eca4b
  | 5 => 0xfbf11ecb29
  | 6 => 0xfbf11eca6c
  | 7 => 0xfbf11ecb05
  | 8 => 0xfbf11eca4e
  | 9 => 0xfbf11ecb2e
  | 10 => 0xfbf11eca68
  | 11 => 0xfbf11ecb00
  | 12 => 0xfbf11eca49
  | 13 => 0xfbf11ecb2a
  | 14 => 0xfbf11eca6f
  | 15 => 0xfbf11ecb07
  | 16 => 0xfbf11e8a4c
  | 17 => 0xfbf11e8ba8
  | 18 => 0xfbf11e8a7d
  | 19 => 0xfbf11e8b8d
  | 20 => 0xfbf11e8a4a
  | 21 => 0xfbf11e8bac
  | 22 => 0xfbf11e8a7b
  | 23 => 0xfbf11e8b89
  | 24 => 0xfbf11e8a4e
  | 25 => 0xfbf11e8bab
  | 26 => 0xfbf11e8a7f
  | 27 => 0xfbf11e8b8f
  | 28 => 0xfbf11e8a48
  | 29 => 0xfbf11e8baf
  | 30 => 0xfbf11e8a79
  | 31 => 0xfbf11e8b8b
  | _ => 0

def advance (i : Nat) := if i%16=15 then i-15 else i+1
def successor (i : Nat) := word (advance i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem verified :
    Batch.evaluate 32 (Batch.ribbon 32 word) 2048 = Batch.ribbon 32 successor := by
  decide +kernel
def command (edited : Bool) : Op := if edited then 0xa7b else 0xa18
def slot (edited : Bool) (n : Nat) := 16*edited.toNat+n%16
def launch (k : Nat) (edited : Bool) :=
  let x := frame (begin k) 4224
  if edited then Channel.flipAt x (-6) else x

private theorem next_slot (b : Bool) (n : Nat) :
    slot b (n+1)=advance (slot b n) := by
  unfold slot advance
  cases b <;> simp [Bool.toNat] <;> split <;> omega

private theorem arithmetic (b : Bool) (n : Nat) :
    upperBits (word (slot b (n+1))) =
      Interleave.next (command b) (upperBits (word (slot b n))) := by
  rw [next_slot]
  have p : ∀ (b : Bool) (j : Fin 16),
      upperBits (word (advance (16*b.toNat+j.val))) =
      Interleave.next (command b) (upperBits (word (16*b.toNat+j.val))) := by
    decide +kernel
  exact p b ⟨n%16,by omega⟩

set_option maxRecDepth 8192 in
theorem states (k : Nat) (b : Bool) (n : Nat) :
    Strip (frame (launch k b) (24576*n)) (word (slot b n)) := by
  induction n with
  | zero =>
    have a : Strip (frame (begin k) 4224) 0xfbf11eca4c :=
      (start k).later (n:=352) (by decide +kernel)
    rw [Nat.mul_zero,origin]
    cases b
    · exact a
    exact a.flip 14 (by decide)
  | succ n ih =>
    have v := verified
    rw [Batch.evaluate_eq] at v
    have small : slot b n < 32 := by unfold slot;cases b <;> simp [Bool.toNat] <;> omega
    rw [Nat.mul_succ,add,next_slot]
    exact Batch.sound (n:=2048) (L:=32) (j:=slot b n) (f:=word) (g:=successor) small ih v

/-- Read four later physical sites as two ordinary binary registers.
Their initial state is identical. A single raw change to the output
of a borrow switches which instruction is applied at every round. -/
theorem switch (k : Nat) (b : Bool) (n : Nat) :
    upper (frame (launch k b) (24576*n)) =
      pace (command b) (pair 2 0) n := by
  rw [(states k b n).upper]
  induction n with
  | zero => cases b <;> decide +kernel
  | succ n ih => rw [arithmetic,pace_succ,ih]

theorem visible (k m : Nat) :
    let t := 24576*(16*m)
    let x := launch k false
    let y := launch k true
    upper (frame x t)=pair 2 0 ∧ upper (frame y t)=pair 2 0 ∧
    upper (frame x (t+24576))=pair 3 1 ∧
    upper (frame y (t+24576))=pair 1 1 := by
  dsimp only
  rw [← Nat.mul_succ,(states k false _).upper,(states k true _).upper,
      (states k false _).upper,(states k true _).upper]
  rw [slot,slot,slot,slot,show 16*m%16=0 by omega,show (16*m).succ%16=1 by omega]
  decide +kernel

end Rule30.Ruler.Tapped.Six
