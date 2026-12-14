import Rule30.Plan.Packed
import Rule30.FrontPass

/-!
A lane stores the trajectory of one full right half-line. The
packed update shifts by whole sites, so all later values in each
lane are exact. These lemmas do not depend on the program size.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four
open Ruler
open Plan.Packed (ones join join_left join_right update update_bit)

def joinBit (n l h : Nat) := join n 1 l h

theorem joinBit.here {n l h j : Nat} (lt : j<n) :
    (joinBit n l h).testBit j=l.testBit j := by
  simpa [Plan.Packed.bit,joinBit] using
    join_left (x:=l) (y:=h) (i:=0) lt (show 0<1 by decide)

theorem joinBit.later (n l h j i : Nat) :
    (joinBit n l h).testBit (n*(i+1)+j)=h.testBit (n*i+j) := by
  exact join_right (L:=n) (n:=1) (x:=l) (y:=h) (i:=i+1) (j:=j) (by omega)

def stripe (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if k=n then ones (2^n) <<< (2^n)
    else joinBit (2^n) (stripe k n) (stripe k n)

def sweep (n : Nat) (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => sweep n (update n w) t

def Holds (x : Row) (n j w : Nat) :=
  ∀ i : Nat, x i=w.testBit (n*i+j)

variable {x : Row} {n j w : Nat}

theorem Holds.step (h : Holds x n j w) : Holds (frame x 1) n j (update n w) := by
  intro i
  rw [tick,show ↑i+1=(↑(i+1:Nat):Int) by omega,show ↑i+2=(↑(i+2:Nat):Int) by omega,
    h,h,h]
  exact (update_bit (L:=n) (i:=i) (j:=j) w).symm

theorem Holds.after (h : Holds x n j w) (t : Nat) :
    Holds (frame x t) n j (sweep n w t) := by
  induction t generalizing x w with
  | zero => rw [origin,sweep];exact h
  | succ t ih => rw [sweep,Nat.add_comm,add];exact ih h.step

theorem stripe.correct (k n i : Nat) (lt : i<2^n) :
    (stripe k n).testBit i=i.testBit k := by
  induction n generalizing i with
  | zero =>
    have e : i=0 := by omega
    simp [e,stripe]
  | succ n ih =>
    rw [Nat.pow_succ] at lt
    by_cases hi : i<2^n
    · rw [stripe]
      split
      · rename_i h
        rw [h,Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and,
          Nat.testBit_lt_two_pow hi]
      rw [joinBit.here hi,ih _ hi]
    let j := i-2^n
    have lj : j<2^n := by unfold j;omega
    have e : i=2^n+j := by unfold j;omega
    rw [e,stripe]
    split
    · rename_i h
      rw [h,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
        Plan.Packed.ones_bit,decide_eq_true (by omega),Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow lj]
      rfl
    rename_i ne
    have l : (joinBit (2^n) (stripe k n) (stripe k n)).testBit (2^n+j) =
        (stripe k n).testBit j := by
      simpa only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] using
        joinBit.later (2^n) (stripe k n) (stripe k n) j 0
    rw [l,ih _ lj]
    by_cases lower : k<n
    · rw [Nat.testBit_two_pow_add_gt lower]
    have b : 2^n*2≤2^k := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (show j<2^k by omega),
      Nat.testBit_lt_two_pow (show 2^n+j<2^k by omega)]

end Rule30.Rotor.Front.Pair.Compass.Four
