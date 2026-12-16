import Rule30.CopperGuardDelete

/-!
An ordinary final packet cannot create the count, even if some of
that last packet has already been consumed. A fresh flag always does.
Both claims allow any earlier packet prefix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Queue (launch body limit)

theorem low {a b k : Nat} (x : a≤2^k)
    (l : 2468*2^k≤b) (u : b≤2472*2^k) : ¬Seen a b := by
  have z := Nat.two_pow_pos k
  apply stable (k:=k+3) <;> rw [Nat.pow_add 2 k 3] <;> omega

theorem high {a b k : Nat} (x : a≤2^k)
    (l : 2496*2^k≤b) (u : b≤4096*2^k) : ¬Seen a b := by
  have z := Nat.two_pow_pos k
  apply stable (k:=k+4) <;> rw [Nat.pow_add 2 k 4] <;> omega

theorem whole (j : Nat) (u : Word) (b : Bool)
    {a : Nat} (x : a≤2^(limit j u)) :
    ¬Seen a (launch j (u++letter (some b))) := by
  rw [Queue.added]
  have f := Queue.range j u
  cases b
  · rw [show body (letter (some false))=2468 by decide]
    exact low x (by omega) (by omega)
  rw [show body (letter (some true))=3492 by decide]
  exact high x (by omega) (by omega)

theorem fresh (j : Nat) (u : Word) {a : Nat} (x : a≤2^(limit j u)) :
    Seen a (launch j (u++flag)) := by
  rw [Queue.added,show body flag=2486 by decide]
  have f := Queue.range j u
  apply hit (k:=limit j u+4) <;> rw [Nat.pow_add 2 (limit j u) 4] <;> omega

theorem residual (k : Nat) (b : Bool) (p : Nat) (h : p≤4)
    {a : Nat} (x : a≤2^k) :
    ¬Seen a (launch (k+3*p) ((letter (some b)).drop p)) := by
  rw [Queue.formula,Nat.pow_add 2 k (3*p),Nat.mul_assoc]
  have bounds :
      (2468≤2^(3*p)*(body ((letter (some b)).drop p)+1) ∧
        2^(3*p)*(body ((letter (some b)).drop p)+1)≤2472) ∨
      (2496≤2^(3*p)*(body ((letter (some b)).drop p)+1) ∧
        2^(3*p)*(body ((letter (some b)).drop p)+1)≤4096) := by
    rcases (show p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      cases b <;> decide
  rw [Nat.mul_comm (2^k)]
  rcases bounds with y|y
  · exact low x (Nat.mul_le_mul_right _ y.1) (Nat.mul_le_mul_right _ y.2)
  exact high x (Nat.mul_le_mul_right _ y.1) (Nat.mul_le_mul_right _ y.2)

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
