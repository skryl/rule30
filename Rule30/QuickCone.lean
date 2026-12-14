import Rule30.QuickMemory

/-!
A finite prefix with a final one has the same length of guaranteed
agreement after one tick, because OR sees a one. A final zero can
lose one bit. Iteration certifies gate layouts with arbitrary suffixes.
-/
namespace Rule30.Quick

open Watched (tick tick_zero tick_next)

def trim (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if x.testBit k then k+1 else k

theorem Agree.forward {x y b : Nat} (h : Agree x y b) (c : Bool) :
    Agree (Watched.tick c x) (Watched.tick c y) (trim y b) := by
  cases b with
  | zero => intro i hi;cases hi
  | succ k =>
    rw [trim]
    split
    · rename_i p
      intro i hi
      by_cases a : i<k
      · exact h.tick c i a
      rw [show i=k by omega]
      cases k with
      | zero => rw [tick_zero,tick_zero,h 0 (by decide),p];simp [localRule]
      | succ k =>
        rw [tick_next,tick_next,h k (by omega),h (k+1) (by omega),p]
        simp [localRule]
    exact h.tick c

def kept (y b : Nat) : Nat → Nat
  | 0 => b
  | d+1 => trim (sweep y d) (kept y b d)

def width (y b : Nat) : Nat → Nat
  | 0 => b
  | n+1 => kept (word y n) (width y b n) 8

theorem Agree.kept {x y b : Nat} (h : Agree x y b) (d : Nat) :
    Agree (Quick.sweep x d) (Quick.sweep y d) (Quick.kept y b d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.forward _

theorem Agree.width {x y b : Nat} (h : Agree x y b) (n : Nat) :
    Agree (word x n) (word y n) (Quick.width y b n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.kept 8

theorem Agree.ready {x y b : Nat} (h : Agree x y b) (hb : 3≤b) (a : Ready y) :
    Ready x := by
  unfold Ready
  rw [h 1 (by omega),h 0 (by omega),h 2 (by omega)]
  exact a

theorem Agree.smaller {x y b k : Nat} (h : Agree x y b) (hb : k≤b) :
    Agree x y k := fun i hi => h i (by omega)

theorem Agree.mark {x y b : Nat} (h : Agree x y b) (hb : 5≤b) :
    Quick.mark x=Quick.mark y := by
  unfold Quick.mark enable operand
  rw [h 0 (by omega),h 2 (by omega),h 3 (by omega),h 4 (by omega)]

theorem Agree.of_or (y z b : Nat) : Agree (y ||| (z <<< b)) y b := by
  intro i hi
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬b≤i),
    Bool.false_and,Bool.or_false]

end Rule30.Quick
