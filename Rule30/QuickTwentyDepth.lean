import Rule30.QuickTwentyLoop

/-!
A right prefix ordinarily loses one known cell on a tick. A high
last cell masks its unknown right neighbor, allowing the entire
prefix to be retained on that tick.
-/
namespace Rule30.Quick.Twenty
open Decade (Schedule)

def bound (y n : Nat) := if y.testBit (n-1) then n else n-1

def depth (y : Nat) (f : Schedule) (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => bound (Decade.word y f t) (depth y f n t)

variable {x y n : Nat}

private theorem kept (a : Agree x y n) (c : Bool) :
    Agree (Watched.tick c x) (Watched.tick c y) (bound y n) := by
  unfold bound
  by_cases z : n=0
  · subst n;simp [Agree]
  split
  · next b =>
      intro i l
      by_cases p : i+1<n
      · have d : Agree x y ((n-1)+1) := by rw [show n-1+1=n by omega];exact a
        exact d.tick c _ (by omega)
      rw [show n-1=i by omega] at b
      have v := (a i l).trans b
      cases i with
      | zero => rw [Watched.tick_zero,Watched.tick_zero,b,v];simp [localRule]
      | succ i => rw [Watched.tick_next,Watched.tick_next,b,v,a i (by omega)];simp [localRule]
  exact Agree.tick (by rw [show n-1+1=n by omega];exact a) _

theorem track (a : Agree x y n) (f : Schedule) (t : Nat) :
    Agree (Decade.word x f t) (Decade.word y f t) (depth y f n t) := by
  induction t with
  | zero => exact a
  | succ t ih => exact kept ih _

end Rule30.Quick.Twenty
