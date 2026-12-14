import Rule30.FourCarry

/-!
Every digit of five consecutive numbers is visible on its original
ray at dates independent of the data. The compact schedule staggers
the higher digits by 324 ticks.
-/
namespace Rule30.Four
open Diamond (Digits number)
open Diagonal.Packets.Ground (right)

def dense (d : Digits) := seed (d 0) (d 1) (drop d 2)

def digit : Nat → Int
  | 0 => 24
  | 1 => -125
  | k+2 => addr k

def phase : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k+2 => clock k

def read (r : Row) (j : Nat) : Digits := fun i =>
  right r (phase i+date j) (digit i)

theorem loaded (d : Digits) (i : Nat) : dense d (digit i)=d i := by
  have z := original (d 0) (d 1) (drop d 2)
  match i with
  | 0 => exact (z 0).1
  | 1 => exact (z 0).2.1
  | k+2 =>
    rw [dense,digit,(z k).2.2,drop,Nat.add_comm]

theorem stream (d : Digits) (j : Nat) (h : j≤4) : read (dense d) j=sub d j := by
  funext i
  match i with
  | 0 => simpa only [read,dense,digit,phase,Nat.zero_add] using
      (low_digits d (drop d 2) j h).1
  | 1 => simpa only [read,dense,digit,phase,Nat.zero_add] using
      (low_digits d (drop d 2) j h).2
  | k+2 =>
    rw [read,dense,phase,digit,high _ _ _ _ _ h,show k+2=2+k by omega,
      high_bit _ _ _ _ h,value]
    rfl

theorem consecutive (d : Digits) (j : Nat) (h : j<4) :
    read (dense d) (j+1)=Twice.dec (read (dense d) j) := by
  rw [stream _ _ h,stream _ _ (by omega),sub]

theorem difference (d : Digits) (n j : Nat) (h : j≤4) (w : 2≤n) :
    number (read (dense d) j) n+j=
      number d n+(if number d n<j then 2^n else 0) := by
  rw [stream _ _ h]
  exact (crossing d n j (Nat.le_trans h (Nat.pow_le_pow_right (by decide : 0<2) w))).1

theorem finite (d : Digits) (n : Nat) (h : ∀ i≥n+2,d i=false) :
    (∀ j<edge n,dense d j=left j) ∧ (∀ j≥80,dense d j=false) := by
  refine ⟨?_,blank _ _ _⟩
  apply fixed
  intro k hk
  rw [drop,h _ (by omega)]

end Rule30.Four
