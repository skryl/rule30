import Rule30.CouplerStripeBankPinAdvance

/-! Any prefix of the two-cell program. The data moves one site west per tick, and at the next boundary the entire remaining program is present. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Pin

def compute : Bits → List Bits → Bits
  | p, [] => p
  | p, q::xs => compute (step q p.2) xs

def elapsed : List Bits → List Bits → Nat
  | [], _ => 0
  | _::xs, ys => start (xs++ys)+1 + elapsed xs ys

def west (x : Row) (d : Nat) := Stripe.offset (ray x d) (-2*↑d)

theorem westAt (x : Row) (u d : Nat) (i : Int) :
    west (ray x u) d i=run x (u+d) (↑u-↑d+i) := by
  rw [west,Stripe.offset,←Stripe.rayAdd,ray,Stripe.offset]
  congr 1;omega

theorem add (x : Row) (d t : Nat) :
    west x (t+1+d)=west (after x t) d := by
  funext i
  rw [west,west,after,Stripe.offset,Stripe.offset,←Stripe.rayAdd,across,ray,ray,
    Stripe.offsetRun]
  simp only [Stripe.offset]
  congr 1;unfold shift;omega

theorem execute (x : Row) (p : Bits) (xs ys : List Bits)
    (h : Loaded x p (xs++ys)) :
    Loaded (west x (elapsed xs ys)) (compute p xs) ys := by
  induction xs generalizing x p with
  | nil =>
    have e : west x 0=x := by
      funext i
      rw [west,Stripe.atZero,Stripe.offset]
      simp
    rw [elapsed,e,compute]
    exact h
  | cons q xs ih =>
    rw [elapsed,add,compute]
    rw [List.cons_append] at h
    exact ih _ _ h.advance

theorem physical (x : Row) (p : Bits) (xs ys : List Bits) (u : Nat)
    (h : Loaded (ray x u) p (xs++ys)) :
    let d := elapsed xs ys
    run x (u+d) (↑u-↑d+8)=(compute p xs).2 ∧
    run x (u+d) (↑u-↑d+9)=(compute p xs).1 ∧
    ∀i,range (span ys) i → run x (u+d) (↑u-↑d+i)=tape (compute p xs) ys i := by
  have a := execute _ _ _ _ h
  dsimp only
  rw [←westAt,←westAt]
  refine ⟨a.digits.2,a.digits.1,?_⟩
  intro i l
  rw [←westAt]
  exact a _ l

end Pin

end Rule30.WriteChain.Bank
