import Rule30.CopperGuardRailFixed
/-!
In a finite-state observer, sufficiently long runs of identical
samples have ultimately periodic effects. A computable common
period suffices, without a cycle search or external advice.
-/
namespace Rule30.Copper.GuardPause
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false
open GuardRail (view shift base Next Often Run states promote)

open Triad (iterateAdd)
variable {α : Type} {m : Nat}

def cycle : Nat → Nat
  | 0 => 1
  | n+1 => cycle n*(n+1)

theorem positive (m : Nat) : 0<cycle m := by
  induction m with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem factor {q : Nat} (h : 0<q) (u : q≤m) : q∣cycle m := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [cycle]
    rcases Nat.lt_or_eq_of_le u with l|rfl
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _
    exact Nat.dvd_mul_left _ _

structure Bound (α : Type) (m : Nat) where
  code : α → Nat
  bound : ∀x,code x<m
  unique : ∀x y,code x=code y → x=y

variable (b : Bound α m) (f : α → α) (x : α)

include b in
theorem repetition :
    ∃i j : Nat,i<j ∧ j≤m ∧ iterateSource f x i=iterateSource f x j := by
  apply Classical.byContradiction
  intro h
  suffices m+1≤m by omega
  apply Triad.numbers (fun t => b.code (iterateSource f x t)) _ _ (fun i _ => b.bound _)
  intro i j l r e
  have a := b.unique _ _ e
  rcases Nat.lt_trichotomy i j with z|z|z
  · exact False.elim (h ⟨i,j,z,by omega,a⟩)
  · exact z
  exact False.elim (h ⟨j,i,z,by omega,a.symm⟩)

theorem loop {i j : Nat} (a : iterateSource f x i=iterateSource f x j)
    (l : i<j) (t : Nat) (u : i≤t) (n : Nat) :
    iterateSource f x (t+(j-i)*n)=iterateSource f x t := by
  induction n with
  | zero => simp
  | succ n ih =>
    let k := t-i+(j-i)*n
    rw [Nat.mul_succ,show t+((j-i)*n+(j-i))=j+k by unfold k;omega,
        iterateAdd,←a,←iterateAdd,show i+k=t+(j-i)*n by unfold k;omega,ih]

include b in
theorem repeated {t : Nat} (l : m≤t) (n : Nat) :
    iterateSource f x (t+cycle m*n)=iterateSource f x t := by
  obtain ⟨i,j,a,h,e⟩ := repetition b f x
  obtain ⟨q,d⟩ := factor (show 0<j-i by omega) (show j-i≤m by omega)
  rw [d,Nat.mul_assoc]
  exact loop _ _ e a t (by omega) _

end Rule30.Copper.GuardPause
