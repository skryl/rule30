import Rule30.CouplerStripeBankLinkProgram

/-! The join never touches any input ray or any intermediate instruction. The translation below remains the same for all observations. -/
namespace Rule30.WriteChain.Bank.Link
open Duplex (Bits)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
open Pin (compute span elapsed tape)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge (line site)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def origin (xs : List Bits) (d a b n : Nat) :=
  displacement (duration xs d a b) n-port (waitFor xs)

def view (x : Row) (z : Int) := Stripe.offset x (-z)

theorem viewAt (x : Row) (z : Int) (t : Nat) (i : Int) :
    run (view x z) t i=run x t (i-z) := by
  rw [view,Stripe.offsetRun,Stripe.offset,show i+ -z=i-z by omega]

theorem saved (p : Bits) (xs : List Bits) (d a b n : Nat) (w : Nat → Bool) (t : Nat) :
    Tail (ray (view (machine p xs d a b n w) (origin xs d a b n)) t)
      (ray (input p xs d a b) t) (10-↑(span (code xs))) := by
  apply Stripe.rayTail
  intro i l
  have e := length xs
  rw [view,Stripe.offset,machine,origin,east _ _ _ _ _ _ _ (by unfold port;omega)]
  congr 1
  omega

theorem first (p : Bits) (xs : List Bits) (d a b n : Nat) (w : Nat → Bool)
    (j : Nat) (l : j<time d a b) :
    run (machine p xs d a b n w) j (↑j+11-origin xs d a b n)=true ↔ j+1=time d a b := by
  have f : Pulse (input p xs d a b) (alarm d a b) (Duplex.order a b) := fire _ _ _ _
  have k : alarm d a b+1=time d a b := stamp _ _ _
  rw [←viewAt,Int.add_comm (↑j) 11]
  have e := saved p xs d a b n w j 11 (by omega)
  exact (iff_of_eq (congrArg (fun z => z=true) e)).trans
    ((f.unique _ (by omega)).trans (by omega))

variable {p : Bits} {xs : List Bits} {d : Nat}

theorem restored (h : schedule p xs d) (a b n : Nat) (w : Nat → Bool)
    (j : Nat) (l : j≤min a b) :
    Pin.Loaded (ray (view (machine p xs d a b n w) (origin xs d a b n)) (visit d j))
      p (code xs) := by
  intro i r
  have e : visit d j<time d a b :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le l) (positive _)
  have k : alarm d a b+1=time d a b := stamp _ _ _
  have f : Pulse (input p xs d a b) (alarm d a b) (Duplex.order a b) := fire _ _ _ _
  rw [saved _ _ _ _ _ _ _ _ i r.1,held (fun t z => f.waiting t (by omega)) i r.2,
    idleEq,referenceRow,Weft.Cycle.cell h j i r]

theorem ready (h : schedule p xs d) (a b n : Nat) (w : Nat → Bool) :
    Pin.Loaded (ray (view (machine p xs d a b n w) (origin xs d a b n)) (time d a b))
      (Pin.step p (test a b)) (code xs) :=
  fun i r => (saved _ _ _ _ _ _ _ _ i r.1).trans (start h a b i r)

end Rule30.WriteChain.Bank.Link
