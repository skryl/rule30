import Rule30.OneTable

/-! The counter holds a candidate write duration. Increasing candidates
use powers of a fixed radix. A comparison against the current row
length succeeds for the first time exactly at the correct power. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Queue (body)
open Plan (Target)
open Pulse (Word)

variable (p : Target)

def power (k i : Nat) := k%block p+block p*i

def guess (b k i : Nat) := 32*(unit p.prog*(b*8^power p k i))

theorem first (b k : Nat) : guess p b k 0=budget p (slot p k) b := by
  simp [budget,slot,guess,power]

theorem larger (b k i : Nat) :
    guess p b k i*radix p=guess p b k (i+1) := by
  unfold guess radix power
  rw [Nat.mul_succ (block p),←Nat.add_assoc,Nat.pow_add (_:Nat) (k%block p+_)]
  simp only [Nat.mul_assoc]

theorem ready (k : Nat) : power p k (k/block p)=k := Nat.mod_add_div _ _

theorem short (k i : Nat) (l : i<k/block p) : power p k i<k := by
  apply Nat.lt_of_lt_of_eq _ (ready p k)
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left l (block_pos p)) _

theorem delay (b k i t : Nat) (h : 0<b) :
    cost b t≤guess p b k i ↔ t≤4*(unit p.prog*8^power p k i) := by
  have e : guess p b k i=(8*b)*(4*(unit p.prog*8^power p k i)) := by
    unfold guess
    rw [Nat.mul_left_comm (unit p.prog) b]
    simp only [←Nat.mul_assoc]
    rw [Nat.mul_right_comm 8 b 4]
  rw [cost,e,←Nat.mul_assoc (2*b),Nat.mul_right_comm 2 b 4,show 2*4=8 from rfl]
  exact Nat.mul_le_mul_left_iff (Nat.mul_pos (by decide) h)

theorem rejected (b n i : Nat) (w : Word) (h : 0<b) (l : i<spare p n w) :
    ¬cost b (now p n w+1+i)≤guess p b (size n w) i := by
  rw [delay p _ _ _ _ h,now]
  have u := Nat.pow_le_pow_right (by decide : 0<8) (short p (size n w) i l)
  rw [Nat.pow_succ] at u
  have a := (bounds n w).1
  change 8^size n w<2*_ at a
  have y : 4*8^power p (size n w) i≤ForwardTandem.opening n w := by omega
  have e := Nat.mul_le_mul_left (unit p.prog) y
  rw [Nat.mul_left_comm _ 4] at e
  omega

theorem large (k : Nat) : k+1≤8^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

theorem accepted (b n : Nat) (w : Word) (h : 0<b) :
    cost b (now p n w+1+spare p n w)≤guess p b (size n w) (spare p n w) := by
  rw [delay p _ _ _ _ h,spare,ready,now]
  have a := Nat.mul_le_mul_left (unit p.prog) (bounds n w).2
  rw [Nat.mul_left_comm _ 2] at a
  have t := Nat.div_le_self (size n w) (block p)
  have v := large (size n w)
  have j := Nat.le_mul_of_pos_left (8^size n w) (by have := min_unit p.prog;omega : 0<unit p.prog)
  unfold size at *
  omega

end Rule30.One
