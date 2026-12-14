import Rule30.CompassEcho
import Rule30.CompassPeriod

/-!
The delayed response is on the ordinary orbit. It can coincide
with a stationary read by choosing the command index, regardless
of the later commands running at the front.
-/
namespace Rule30.Rotor.Front.Pair.Compass
open Ruler

theorem after (x : Row) (n t : Nat) (j : Int) :
    frame (checkpoint x n) t j=run x (820*n+t) (base n+j+t) := by
  rw [checkpoint,move,shift,← add,frame]
  unfold base
  congr 1
  omega

theorem gate (p : Program) (c n q : Nat) (lo : 9*q+3≤count p c n) :
    let x := seed p c
    let t := 820*n+2020*q+670
    let j := base n+2020*q+670
    let high := decide (9*q+3<count p c n)
    run x t (j-1)=p n ∧ run x t j=false ∧ run x t (j+1)=high ∧
    run x (t+1) j=(p n ^^ high) := by
  have h := (ready p c n).probe q lo
  dsimp only at h ⊢
  simp only [after] at h
  rw [show 820*n+10*probe q=820*n+2020*q+670 by unfold probe;omega,
    show base n+ -1+↑(10*probe q:Nat)=base n+2020*q+670-1 by unfold probe;omega,
    show base n+0+↑(10*probe q:Nat)=base n+2020*q+670 by unfold probe;omega,
    show base n+1+↑(10*probe q:Nat)=base n+2020*q+670+1 by unfold probe;omega,
    show 820*n+(10*probe q+1)=820*n+2020*q+670+1 by unfold probe;omega,
    show base n+ -1+↑(10*probe q+1:Nat)=base n+2020*q+670 by unfold probe;omega] at h
  exact h

theorem stationary (p : Program) (c m : Nat)
    (lo : 54*m+30≤count p c (101*m+56)) :
    let x := seed p c
    let n := 101*m+56
    let t := 940*n+10
    let high := decide (54*m+30<count p c n)
    run x t 9=p n ∧ run x t 10=false ∧ run x t 11=high ∧
    run x (t+1) 10=(p n ^^ high) := by
  have a := gate p c (101*m+56) (6*m+3) (by omega)
  dsimp only at a ⊢
  rw [show base (101*m+56)+2020*↑(6*m+3:Nat)+670=10 by unfold base;omega,
    show 820*(101*m+56)+2020*(6*m+3)+670=940*(101*m+56)+10 by omega,
    show 9*(6*m+3)+3=54*m+30 by omega] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass
