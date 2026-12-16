import Rule30.CompassQueueFlareFocusPath
import Rule30.CompassQueueFlareFocusOrigin

/-! Correct the polarity of the first N consecutive head taps
by one time translation. Neither a tape nor a command trace enters
the translation. Later corrections preserve every earlier address. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Fast (Clock)
open Flare.Focus (age aged location)

variable (q : Clock)

def anchor (k : Nat) := 2^(3*(k/3))

def offset : Nat → Nat
  | 0 => 0
  | k+1 =>
    let t := offset k
    if q.row (t+anchor k) (q.tap (k+1)) then t+2^(k+1) else t

theorem bound (k : Nat) : offset q k<2^(k+1) := by
  induction k with
  | zero => simp [offset]
  | succ k ih =>
    rw [offset,Nat.pow_succ 2 (k+1)]
    split <;> omega

theorem step (k : Nat) (i : Int) (l : q.tap (k+1)<i) :
    q.row (offset q (k+1)) i=q.row (offset q k) i := by
  rw [offset]
  split
  · exact (q.front _ _).2 _ l
  rfl

theorem settled {n m : Nat} (h : n≤m) (i : Int) (l : q.tap (n+1)<i) :
    q.row (offset q m) i=q.row (offset q n) i := by
  induction m with
  | zero => rw [show n=0 by omega]
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e]
    have g : q.tap (m+1)<i := by
      by_cases r : n=m
      · rwa [r] at l
      exact Int.lt_trans (q.decreasing (by omega : n+1<m+1)) l
    rw [step q _ _ g,ih (by omega)]

theorem first (k : Nat) :
    q.row (offset q (k+1)+anchor k) (q.tap (k+1))=false := by
  rw [offset]
  split
  · rename_i h
    rw [Nat.add_right_comm,Bool.eq_not_of_ne (q.front _ (k+1)).1,h]
    rfl
  rename_i h
  exact Bool.eq_false_iff.mpr h

def Tuned (k : Nat) := q.row (anchor k) (q.tap (k+1))=false
def finite (n : Nat) := Flare.Focus.age q (offset q n)

theorem tuned {n k : Nat} (l : k<n) : Tuned (finite q n) k := by
  rw [Tuned,finite,Flare.Focus.aged,Flare.Focus.location]
  have g (i : Int) (h : q.tap (k+1)≤i) :=
    settled q (show k+1≤n by omega) i (Int.lt_of_lt_of_le (q.decrease (k+1)) h)
  rw [q.add,Ruler.same g _ _ (by omega),←q.add,first]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
