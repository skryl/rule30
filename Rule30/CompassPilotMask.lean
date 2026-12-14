import Rule30.CompassPilotDifference

/-!
A mask on consecutive samples. One parity bit accumulates all
selected samples. A list of n entries uses the current sample
and at most the next n−1 samples.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Pulse (Word)

def weighted : Word → Trace → Trace
  | [], _ => fun _ => false
  | b::u, x => fun t => (b && x t) ^^ weighted u x (t+1)

def combine (u v : Word) := List.zipWith (· ^^ ·) u v

theorem width (u v : Word) : (combine u v).length=min u.length v.length :=
  List.length_zipWith

theorem xor (u v : Word) (x : Trace) (t : Nat) (h : u.length=v.length) :
    weighted (combine u v) x t=(weighted u x t ^^ weighted v x t) := by
  induction u generalizing v t with
  | nil => cases v <;> simp_all [weighted,combine]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      change (((a ^^ b) && x t) ^^ weighted (combine u v) x (t+1))=_
      rw [ih v (t+1) (by simpa using h),weighted,weighted.eq_2 x b v]
      exact (by decide : ∀ a b c d e : Bool,
        (((a ^^ b) && c) ^^ (d ^^ e))=(((a && c) ^^ d) ^^ ((b && c) ^^ e))) _ _ _ _ _

theorem padding (u : Word) (x : Trace) : weighted (u++[false]) x=weighted u x := by
  induction u with
  | nil => funext t; rfl
  | cons b u ih => rw [List.cons_append,weighted,weighted.eq_2 x b u,ih]

theorem commute (u : Word) (x : Trace) : weighted u (delta x)=delta (weighted u x) := by
  induction u with
  | nil => funext t; rfl
  | cons b u ih =>
    funext t
    rw [weighted,ih,delta,weighted.eq_2 x b u]
    simp only [delta]
    exact (by decide : ∀ a b c d e : Bool,
      ((a && (b ^^ c)) ^^ (d ^^ e))=(((a && b) ^^ d) ^^ ((a && c) ^^ e))) _ _ _ _ _

theorem shift (u : Word) (x : Trace) (t s : Nat) :
    weighted u (fun a => x (a+s)) t=weighted u x (t+s) := by
  induction u generalizing t with
  | nil => rfl
  | cons b u ih =>
    simp only [weighted]
    rw [ih,show t+1+s=t+s+1 by omega]

theorem localRead (u : Word) (x y : Trace) (t : Nat)
    (h : ∀ i<u.length, x (t+i)=y (t+i)) : weighted u x t=weighted u y t := by
  induction u generalizing t with
  | nil => rfl
  | cons b u ih =>
    have p := h 0 (by simp)
    rw [Nat.add_zero] at p
    simp only [weighted]
    rw [p,ih]
    intro i a
    rw [Nat.add_assoc]
    exact h _ (by simp;omega)

def basis : Nat → Word
  | 0 => [true]
  | n+1 => combine (basis n++[false]) (false::basis n)

theorem long (n : Nat) : (basis n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [basis,width,ih]

theorem effects (n : Nat) (x : Trace) : weighted (basis n) x=difference n x := by
  induction n generalizing x with
  | zero => funext t;simp [basis,weighted,difference]
  | succ n ih =>
    funext t
    rw [basis,xor _ _ _ _ (by simp),padding,weighted.eq_2 x false,difference,←ih,commute,delta]
    simp

end Rule30.Rotor.Front.Pair.Compass.Pilot
