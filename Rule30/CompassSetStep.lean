import Rule30.CompassScatter
import Rule30.CompassPermutation
import Rule30.CenterGap

/-!
The set computation allows arbitrary new cells on the right at
each step. The actual row always picks one of these extensions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Cases
open Center.Reverse (short)
open Center.Reverse renaming word → grab
open Ruler

variable {s p w n d : Nat} {x : Row} {j : Int}

theorem cut (x : Row) (j : Int) (le : w≤n) : grab x j n%2^w=grab x j w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases lt : i<w
  · rw [Center.word_bit _ _ (by omega),Center.word_bit _ _ lt,decide_eq_true lt]
    rfl
  rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem push_two (x : Row) (j : Int) (n : Nat) :
    4*grab x (j+2) n + grab x j 2=grab x j (n+2) := by
  conv => lhs;rhs;rw [grab,grab,grab]
  conv => rhs;rw [grab,grab,show j+1+1=j+2 by omega]
  omega

theorem pass (x : Row) (j : Int) (n : Nat) :
    E (grab x j (n+2))%2^n=grab (frame x 1) j n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases e : i<n
  · rw [decide_eq_true e,Bool.true_and,E_bit,Center.word_bit _ _ (by omega),
      Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),
      Center.word_bit _ _ e,Rotor.tick,
      show j+↑(i+1:Nat)=j+i+1 by omega,show j+↑(i+2:Nat)=j+i+2 by omega]
  rw [decide_eq_false e,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem trim_word (x : Row) (j : Int) (w d : Nat) :
    grab x j (w+d)>>>d=grab x (j+d) w := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [←Nat.add_assoc,Nat.add_comm d 1,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 1,
      show 2^1=2 by decide,Center.Reverse.tail,ih]
    congr 1
    omega

theorem Mem.step (h : Mem s (grab x (j+2) w)) (hp : grab x j 2=p) (d : Nat) :
    Mem (Cases.step s w p d) (grab (frame x 1) (j+d) w) := by
  have q := short x j 2
  rw [←hp]
  rw [←cut x (j+2) (show w≤w+d by omega)] at h
  have a := ((h.grow d).push (Nat.mod_lt _ (Nat.two_pow_pos _))) q
  rw [Nat.mod_eq_of_lt (short _ _ _),push_two,
    ←Nat.mod_eq_of_lt (short x j (w+d+2))] at a
  have r := a.output
  rw [pass] at r
  have e := (r.trim (short _ _ _) (show d≤w+d by omega)).1
  rw [trim_word] at e
  exact e

theorem Mem.select {f : Nat} (h : Mem f (grab x j 3)) (le : 3≤w) :
    Mem (Cases.select f w) (grab x j w) := by
  rw [←cut x j le] at h
  have q := h.grow (w-3)
  rwa [show 3+(w-3)=w by omega,Nat.mod_eq_of_lt (short _ _ _)] at q

end Rule30.Rotor.Front.Pair.Compass.Cases
