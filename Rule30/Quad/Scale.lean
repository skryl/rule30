import Rule30.Quad.Pair
import Rule30.Polynomial

/-!
Each variable contributes one of three equal-cost conjugation patterns
per input sign. Negation exchanges the two affected lanes. Products
are built by nesting these patterns and sums by concatenating them.
-/
namespace Rule30.Quad.Poly
open Polynomial (Expr Inputs eval lengths)
open Balance (height)

def letter (u : List Op) : Balance.Sign → List Op
  | .pos => exchange 0 2 u ++ exchange 2 1 u
  | .neg => exchange 1 2 u ++ exchange 2 0 u
  | .dot => exchange 0 1 u ++ exchange 1 0 u

def letterCost (a : Cost) := add (charge a) (charge a)

variable {u : List Op} {a : Cost} {x : Int}

theorem letter_ok (h : Pair u a x) (v : Balance.Sign) :
    Pair (letter u v) (letterCost a) (Square.weight v*x) := by
  cases v with
  | pos =>
    have z := (move h 0 2 (by decide)).concat (move h 2 1 (by decide))
    have e : gain 0 1 (Square.weight .pos*x) =
        fun s => gain 0 2 x s + gain 2 1 x s := by
      funext s
      rw [Square.weight,Int.one_mul]
      unfold gain
      omega
    rw [Pair,e]
    exact z
  | neg =>
    have z := (move h 1 2 (by decide)).concat (move h 2 0 (by decide))
    have e : gain 0 1 (Square.weight .neg*x) =
        fun s => gain 1 2 x s + gain 2 0 x s := by
      funext s
      rw [Square.weight,Int.neg_mul,Int.one_mul]
      unfold gain
      split <;> split <;> omega
    rw [Pair,e]
    exact z
  | dot =>
    have z := (move h 0 1 (by decide)).concat (move h 1 0 (by decide))
    have e : gain 0 1 (Square.weight .dot*x) =
        fun s => gain 0 1 x s + gain 1 0 x s := by
      funext s
      rw [Square.weight,Int.zero_mul]
      unfold gain
      split <;> split <;> omega
    rw [Pair,e]
    exact z

theorem multiply (h : Pair u a x) (w : List Balance.Sign) :
    Pair (w.flatMap (letter u)) (times w.length (letterCost a)) (height w*x) := by
  induction w with
  | nil =>
    have eq : times 0 (letterCost a) = ⟨0,0⟩ := by simp [times]
    simpa [eq,height] using empty
  | cons s w ih =>
    have e : height (s::w) = Square.weight s+height w := by
      cases s <;> simp [height,Square.weight,List.count_cons] <;> omega
    have c : times (s::w).length (letterCost a) =
        add (letterCost a) (times w.length (letterCost a)) := by
      simp only [times,add,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [e,Int.add_mul,c]
    exact plus (letter_ok h s) ih

def cost (n : Nat → Nat) : Expr → Cost → Cost
  | .one, a => a
  | .var i, a => times (n i) (letterCost a)
  | .neg e, a => charge (cost n e a)
  | .add e f, a => add (cost n e a) (cost n f a)
  | .mul e f, a => cost n e (cost n f a)

def scale (w : Inputs) : Expr → List Op → List Op
  | .one,u => u
  | .var i,u => (w i).flatMap (letter u)
  | .neg e,u => exchange 1 0 (scale w e u)
  | .add e f,u => scale w e u ++ scale w f u
  | .mul e f,u => scale w e (scale w f u)

theorem scale_ok (w : Inputs) (e : Expr) (h : Pair u a x) :
    Pair (scale w e u) (cost (lengths w) e a) (eval w e * x) := by
  induction e generalizing u a x with
  | one => simpa [eval,scale,cost] using h
  | var i => exact multiply h (w i)
  | neg p ih =>
    rw [eval,Int.neg_mul]
    exact negative (ih h)
  | add p q ih jh =>
    rw [eval,Int.add_mul]
    exact plus (ih h) (jh h)
  | mul p q ih jh =>
    rw [eval,Int.mul_assoc]
    exact ih (jh h)

def word (w : Inputs) (e : Expr) := scale w (.mul e e) unit
def budget (n : Nat → Nat) (e : Expr) := cost n (.mul e e) unitCost
def square (x : Int) := x*x

theorem square_ok (w : Inputs) (e : Expr) :
    Pair (word w e) (budget (lengths w) e) (square (eval w e)) := by
  have h := scale_ok w (.mul e e) unit_ok
  rw [Int.mul_one] at h
  exact h

end Rule30.Quad.Poly
