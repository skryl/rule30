import Rule30.CouplerStripeBankLinkOutput
import Rule30.CouplerStripeBankLinkMount

/-! A compiler on fixed backgrounds. Programs can use their full width as the spacing exponent or supply a checked shorter recurrence. -/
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

def duration (xs : List Bits) (d a b : Nat) := time d a b+waitFor xs

def machine (p : Bits) (xs : List Bits) (d a b n : Nat) (w : Nat → Bool) :=
  mount (input p xs d a b) (referenceRow p xs) (duration xs d a b) (waitFor xs) n w

variable {p : Bits} {xs : List Bits} {d : Nat}

theorem live (h : schedule p xs d) (a b n : Nat) (w : Nat → Bool) :
    installed (machine p xs d a b n w) (duration xs d a b) n w (answer p xs (test a b)) :=
  load (timing h a b) n w

theorem patch (h : schedule p xs d) (a b n : Nat) (w : Nat → Bool) :
    let t := duration xs d a b
    let y := machine p xs d a b n w
    (∀i : Int,i≤ -28*↑t → y i=Carrier.background i) ∧
    (∀i : Int,max 0 (port (waitFor xs)+↑(extent d a b))-displacement t n<i → y i=false) :=
  finite (timing h a b) n w (fun i l => ends d a b _ i (Int.le_of_lt l))

theorem sameTime (xs : List Bits) (d a b a' b' : Nat) (h : min a b=min a' b') :
    duration xs d a b=duration xs d a' b' := by rw [duration,duration,time,time,h]

theorem common (p : Bits) (xs : List Bits) (d a b a' b' n : Nat) (w : Nat → Bool)
    (h : min a b=min a' b') :
    Carrier.Agree (-displacement (duration xs d a b) n)
      (machine p xs d a b n w) (machine p xs d a' b' n w) := by
  rw [machine,machine,←sameTime xs d a b a' b' h]
  exact identical _ _ _ _ _ _ _

theorem width (xs ys : List Bits) :
    span (xs++ys)=2*elapsed xs ys+span ys := by
  induction xs with
  | nil => rw [List.nil_append,elapsed];omega
  | cons p xs ih => rw [List.cons_append,Pin.width,ih,elapsed];omega

theorem length (xs : List Bits) :
    span (code xs)=2*waitFor xs+2 := by
  have e := width (code xs) []
  rw [List.append_nil] at e
  exact e

end Rule30.WriteChain.Bank.Link
