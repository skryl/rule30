import Rule30.WatchHeadCanalLandingSolo

/-! Calibrate the sparse taps against a single expected payload.
Blocks contain 16 slots. One shift suffices for all covered blocks,
independently of the source trajectory or the initial tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
namespace Pattern
open Fast (Clock)
open Flare.Focus (age aged location)

open Compass.Pulse (Word)

variable (q : Clock) (v : Word) (p : Nat)
def anchor (k : Nat) := Queue.launch (3*p+48*((k-3*p)/48)) v

def offset : Nat → Nat
  | 0 => 0
  | k+1 =>
    let t := offset k
    if !(q.row (t+anchor v p k) (q.tap (k+1))) then t+2^(k+1) else t

theorem bound (k : Nat) : offset q v p k<2^(k+1) := by
  induction k with
  | zero => simp [offset]
  | succ k ih =>
    rw [offset,Nat.pow_succ 2 (k+1)]
    split <;> omega

theorem step (k : Nat) (i : Int) (l : q.tap (k+1)<i) :
    q.row (offset q v p (k+1)) i=q.row (offset q v p k) i := by
  rw [offset]
  split
  · exact (q.front _ _).2 _ l
  rfl

theorem settled {n m : Nat} (h : n≤m) (i : Int) (l : q.tap (n+1)<i) :
    q.row (offset q v p m) i=q.row (offset q v p n) i := by
  induction m with
  | zero => rw [show n=0 by omega]
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e]
    have g : q.tap (m+1)<i := by
      by_cases r : n=m
      · rwa [r] at l
      exact Int.lt_trans (q.decreasing (by omega : n+1<m+1)) l
    rw [step q v p _ _ g,ih (by omega)]

theorem first (k : Nat) :
    q.row (offset q v p (k+1)+anchor v p k) (q.tap (k+1))=true := by
  rw [offset]
  split
  · rename_i h
    rw [Bool.not_eq_true'] at h
    rw [Nat.add_right_comm,Bool.eq_not_of_ne (q.front _ (k+1)).1,h]
    rfl
  rename_i h
  cases e : q.row (offset q v p k+anchor v p k) (q.tap (k+1))
  · simp [e] at h
  rfl

def Tuned (k : Nat) := q.row (anchor v p k) (q.tap (k+1))=true
def finite (n : Nat) := Flare.Focus.age q (offset q v p n)

theorem tuned {n k : Nat} (l : k<n) : Tuned (finite q v p n) v p k := by
  rw [Tuned,finite,Flare.Focus.aged,Flare.Focus.location]
  have g (i : Int) (h : q.tap (k+1)≤i) :=
    settled q v p (show k+1≤n by omega) i (Int.lt_of_lt_of_le (q.decrease (k+1)) h)
  rw [q.add,Ruler.same g _ _ (by omega),←q.add,first]


end Pattern
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
