import Rule30.CompassQueueFast
import Rule30.HiddenTile

/-! Finite differences with an odd physical stride. Summing over an
odd-width window commutes with every difference and preserves a
constant one. These facts let us read the spacing of moving queue taps
even with a non-dyadic header period. -/
namespace Rule30.QueueVeto.Stride
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)

abbrev Trace := Nat → Bool

def diff (h : Nat) (f : Trace) : Nat → Nat → Bool
  | 0,t => f t
  | k+1,t => diff h f k t ^^ diff h f k (t+h)

def total (f : Trace) : Nat → Nat → Bool
  | 0,_ => false
  | n+1,t => total f n t ^^ f (t+n)

theorem combine (h : Nat) (f : Trace) (n m : Nat) :
    diff h f (n+m)=diff h (diff h f n) m := by
  induction m with
  | zero => rfl
  | succ m ih => funext t;rw [←Nat.add_assoc,diff,diff,ih]

theorem power (h : Nat) (f : Trace) (k t : Nat) :
    diff h f (2^k) t=(f t ^^ f (t+h*2^k)) := by
  induction k generalizing f t with
  | zero => rw [Nat.pow_zero,Nat.mul_one];rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,combine,ih,ih,ih f (t+h*2^k),Nat.add_assoc,Nat.mul_add]
    exact (by decide : ∀a b c : Bool, (a ^^ b ^^ (b ^^ c))=(a ^^ c)) _ _ _

theorem sumChange (f : Trace) (n t : Nat) :
    total (fun s => f s ^^ f (s+1)) n t=(f t ^^ f (t+n)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,Nat.add_assoc]
    exact (by decide : ∀a b c : Bool, (a ^^ b ^^ (b ^^ c))=(a ^^ c)) _ _ _

theorem commute (f : Trace) (h n k t : Nat) :
    diff h (total f n) k t=total (diff h f k) n t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [diff,ih,ih]
    clear ih
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,total,total,←ih,diff,show t+h+n=t+n+h by omega]
      exact (by decide : ∀a b c d : Bool,
        (a ^^ c ^^ (b ^^ d))=(a ^^ b ^^ (c ^^ d))) _ _ _ _

theorem constant {f : Trace} (h : Nat) (e : h%2=1) (b : Bool) (c : ∀t,f t=b) (t : Nat) :
    total f h t=b := by
  have g (n : Nat) : total f n t=(decide (n%2=1) && b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,ih,c]
      by_cases z : n%2=1
      · rw [decide_eq_true z,decide_eq_false (by omega)]
        cases b <;> rfl
      rw [decide_eq_false z,decide_eq_true (by omega)]
      cases b <;> rfl
  rw [g,decide_eq_true e,Bool.true_and]

theorem zero {h m : Nat} {f : Trace} {b : Bool}
    (u : ∀t,diff h f m t=b) {n : Nat} (a : m<n) (t : Nat) :
    diff h f n t=false := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [diff]
    by_cases p : m=n
    · rw [←p,u,u,Bool.xor_self]
    rw [ih (by omega),ih (by omega)];rfl

end Rule30.QueueVeto.Stride
