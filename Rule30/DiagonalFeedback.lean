import Rule30.DiagonalGates

/-!
Diagnostics for the moving end of the growing word. There is one
ordinary orbit from the gate seed. Toggle one gate answer in a second
copy after any pass. The entire previous input diagonal remains
unchanged, and every later block is redirected, on this same schedule.
-/
namespace Rule30.Diagonal.Gates
open GrowingWord Sections

variable {x : Row} {n k : Nat} {b : Bool}

theorem follows (h : Blank x) (input : drop (pairAt x n) k = stock)
    (mark : drop (pairAt x (n+1)) k = pulse b) (r : Nat) :
    let y := Sweep.toggle (run x (n+1+k+1)) ((n:Int)-k-1)
    run y (5*(r+1)) ((n:Int)-k-1-3*(r+1)) = (!b) := by
  have e : pairAt x (n+1) (k+1) = (b,true) := congrFun mark 1
  have a : Sweep.plant x (n+1) (k+1) (!b,true) =
      Sweep.toggle (run x (n+1+k+1)) ((n:Int)-k-1) := by
    have u := Sweep.only_one x (n+1) (k+1) false
    rw [e,show n+1+(k+1) = n+1+k+1 by omega,
      show Sweep.site (n+1) (k+1) false = (n:Int)-k-1 by
        simp only [Sweep.site,Bool.false_eq_true,if_false];omega] at u
    exact u
  dsimp only
  rw [← a]
  have d := congrFun (redirected h input (a:=!b) mark (!b) r) 1
  rw [drop,Sweep.later _ _ _ _ _ _ (by omega)] at d
  have e' := congrArg Prod.fst d
  change run _ _ _ = (!b) at e'
  refine Eq.trans ?_ e'
  congr 1 <;> omega

variable (g : Fin 16) (a b : Bool)

theorem stock_each (n : Nat) :
    drop (pairAt (row g a b) n) (10+4*n) = stock := by
  cases n with
  | zero => exact stock_at g a b
  | succ n =>
    rw [Nat.mul_succ,← Nat.add_assoc,shift,show n+1=1+n by omega,pulse_at]
    exact clear _ _

/-- A single physical cell, even arbitrarily far beyond the beginning
of the program, changes every subsequent reporting cell. -/
theorem causal (n r : Nat) :
    let y := Sweep.toggle (run (row g a b) (12+5*n)) (-11-3*(n:Int))
    run y (5*(r+1)) (-11-3*(↑(n+r+1):Int)) = !(Register.eval g a b) := by
  have m := pulse_at g a b n
  rw [show 1+n=n+1 by omega] at m
  have e := follows (blank g a b) (stock_each g a b n) m r
  dsimp only at e ⊢
  rw [show n+1+(10+4*n)+1 = 12+5*n by omega,
    show (n:Int)-↑(10+4*n)-1 = -11-3*↑n by omega,
    show (-11:Int)-3*↑n-3*(↑r+1)= -11-3*↑(n+r+1) by omega] at e
  exact e

end Rule30.Diagonal.Gates
