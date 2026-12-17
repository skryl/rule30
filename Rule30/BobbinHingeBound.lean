import Rule30.BobbinHinge

/-! Uniform numerical bounds from source size and sweep number. Neither input needs to be executed to obtain them. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Fifo.Gear.Counter.Coda (raw date)
open Fifo.Gear.Counter.Exit (rounds)
set_option Elab.async false
set_option maxRecDepth 400

open HiddenTile.Ivy.Fifo (tick table takeOne)
variable (q : Job)

theorem span (w : Word) (j : Nat) :
    j+(line source w j).length≤w.length+5*j := by
  induction j with
  | zero => rw [Nat.zero_add];exact Nat.le_refl _
  | succ j ih =>
    have f : (table source j).length≤5 :=
      (show ∀p,(Fifo.birth p).length≤5 from by decide) (phase j)
    rw [tick]
    cases h : line source w j with
    | nil =>
      change j+1+0≤_
      omega
    | cons b v =>
      rw [h,List.length_cons] at ih
      cases b <;> simp only [takeOne,Bool.false_eq_true,↓reduceIte,List.length_append] <;> omega

theorem deadline (w : Word) (n : Nat) : stamp w (n+1)≤w.length*6^n := by
  induction n with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    rw [stamp,stamp,Nat.zero_add];exact Nat.le_refl _
  | succ n ih =>
    have a := span w (stamp w (n+1))
    have b := Nat.le_mul_of_pos_right w.length (Nat.pow_pos (by decide : 0<6) (n:=n))
    rw [Nat.pow_succ,←Nat.mul_assoc,stamp]
    omega

def bound := width q*6^q.depth
def capacity := width q+5*probe q+bound q

theorem first (a : Bool) : width q≤resume q a := by
  have e := (baseSize q a).symm
  have f : stamp (base q a) 1=(base q a).length := by rw [stamp,stamp,Nat.zero_add];rfl
  rw [e,←f]
  have m (n : Nat) : stamp (base q a) 1≤stamp (base q a) (n+1) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      simp only [stamp] at ih ⊢;omega
  exact m q.depth

theorem byThen (a : Bool) : resume q a≤bound q := by
  rw [bound,←baseSize q a]
  exact deadline (base q a) q.depth

theorem measured (a : Bool) : (line source (base q a) (probe q)).length≤capacity q := by
  have e := span (base q a) (probe q)
  rw [baseSize] at e
  unfold capacity
  omega


end Rule30.ForwardLoom.Bobbin.Hinge
