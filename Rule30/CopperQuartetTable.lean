import Rule30.CopperQuartetStride

/-! NOR on two independently supplied displacements. The start and odd rate depend only on the common reference trace, never on the two chosen bits. -/
namespace Rule30.Copper.Quartet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def nor (x y : Bool) := !(x || y)

namespace Grid
def lookup (a b c d x y : Bool) :=
  if x then (if y then d else b) else (if y then c else a)
def reverse (a c : Bool) := a==c
def swap (b c : Bool) := b ^^ c
def complement (a c d : Bool) := !(if reverse a c then d else a)

private theorem table :
    ∀a b c d x y : Bool,(a ^^ b)≠(c ^^ d) →
      (lookup a b c d (x ^^ reverse a c) (y ^^ reverse a c) ^^
        (x && swap b c) ^^ complement a c d)=nor x y := by decide

variable (g : Grid) (f : Nat → Bool)

def square (x y : Bool) := f (g.base f+g.diff x y)
def rev := reverse (g.square f false false) (g.square f false true)
def change := swap (g.square f true false) (g.square f false true)
def alt := complement (g.square f false false) (g.square f false true) (g.square f true true)
def rate := g.speed (g.rev f) (g.change f)
def start := g.origin (g.base f) (g.rev f) (g.alt f)

theorem oddRate : g.rate f%2=1 := g.odd _ _

theorem read (x y : Bool) :
    f (g.base f+g.diff x y)=lookup
      (g.square f false false) (g.square f true false) (g.square f false true)
      (g.square f true true) x y := by
  cases x <;> cases y <;> rfl

variable {g f}

theorem oddSquare (h : g.Anti f) :
    (g.square f false false ^^ g.square f true false)≠
      (g.square f false true ^^ g.square f true true) := by
  simp only [square,diff,if_true,Bool.false_eq_true,if_false,Nat.zero_add,Nat.add_zero]
  rw [Nat.add_comm g.u g.v,←Nat.add_assoc]
  exact nonlinear h

theorem calibrated (h : g.Anti f) (x y : Bool) :
    f (g.start f+g.rate f*g.diff x y)=nor x y := by
  rw [start,rate,evaluate h,g.read f]
  exact table _ _ _ _ x y (oddSquare h)

end Grid

end Rule30.Copper.Quartet
