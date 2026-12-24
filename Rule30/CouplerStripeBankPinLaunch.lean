import Rule30.CouplerStripeBankPinRoute
import Rule30.CouplerStripeWeftCompare

/-! The very first high on one moving ray starts the chosen program. No contents of the unread register or instructions have to be supplied at later times. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Pin

def machine (d a b : Nat) (p : Bits) (xs : List Bits) := encode d a b (tape p xs)

theorem initialLoad (p : Bits) (xs : List Bits) :
    Loaded (tape p xs) p xs := fun _ _ => rfl

variable {p : Bits} {xs : List Bits} {d : Nat}

theorem normal (h : Weft.Cycle (tape p xs) (span xs) d) (a b j : Nat)
    (l : j≤count a b) : Loaded (ray (machine d a b p xs) (visit d j)) p xs :=
  fun i r => h.hold a b j l i r

theorem changed (h : Weft.Cycle (tape p xs) (span xs) d) (a b : Nat) :
    Loaded (ray (machine d a b p xs) (endAt d a b)) (step p (test a b)) xs := by
  intro i l
  rw [machine,h.changed a b i l]
  exact (initialLoad p xs).replace (test a b) i l

theorem every (p : Bits) (xs : List Bits) (a b : Nat) :
    Loaded (ray (machine (span xs) a b p xs) (endAt (span xs) a b))
      (step p (test a b)) xs := changed (Weft.uniform _ (enough _)) _ _

theorem reported (h : Weft.Cycle (tape p xs) (span xs) d) (a b j : Nat)
    (l : j<endAt d a b) :
    run (machine d a b p xs) j (↑j+11)=true ↔ j+1=endAt d a b :=
  (result h.1 a b (tape p xs)).signal j l

theorem fresh (p : Bits) (xs : List Bits) (a b : Nat) :
    let x := machine (span xs) a b p xs
    (∀i<(10:Int)-↑(span xs),x i=false) ∧
      Tail x Stripe.blank ↑(extent (span xs) (2*a) (2*b+1)) :=
  finite (enough _) a b (tape p xs) (before p xs)

theorem stream (p : Bits) (xs ys : List Bits) (a b : Nat) :
    let w := span (xs++ys)
    let x := machine w a b p (xs++ys)
    let u := endAt w a b
    let n := elapsed xs ys
    let q := compute (step p (test a b)) xs
    run x (u+n) (↑u-↑n+8)=q.2 ∧ run x (u+n) (↑u-↑n+9)=q.1 ∧
    ∀i,range (span ys) i → run x (u+n) (↑u-↑n+i)=tape q ys i :=
  physical _ _ _ _ _ (every _ _ _ _)

end Pin

end Rule30.WriteChain.Bank
