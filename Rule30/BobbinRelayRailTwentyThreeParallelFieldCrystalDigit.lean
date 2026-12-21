import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalStock

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two records extract a chosen bit from the least significant base-four digit. The remaining quotient travels on the 48-tick carrier.
-/

namespace Field.Crystal.Digit
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

inductive Which where
  | low
  | high
  deriving Repr, DecidableEq

def bit : Which → Nat → Bool
  | .low,i => decide (i%2=1)
  | .high,i => decide (2≤i%4)

def raw : Which → Nat
  | .low => 0x3c2e1de60b72756ef1d43116ffad875a4d571b3b41c3af673c7cef53f795e7dd3ccf2c60539931a074eac4707387cc5d20c51ded7256e7c51d3e6ad235aaa97eab123e28f8bc62f18ba8f8ba8f8a3e2f18bc62f18ba8f8bc62f18bc62f18ba8f8ba8
  | .high => 0x1c3af673c7cef53f795e7de63aea6e2b382de89b97a15650b89cd808f55a89a8090639e415d89233615f11e6de32ab07fb4fceabc9daa842ea3e2f18bc62f18bc62ea3e2f18ba8f8bc62f18ba8f8bc62f18ba8f8bc62f18bc62f18ba8f8ba8

def width : Which → Nat
  | .low => 783
  | .high => 759

def carrier : Which → Trace
  | .low => digits "122121221202021222201221200212221212222021212212"
  | .high => digits "021222201221200212221212222021212212122121221202"

def extra : Which → Nat
  | .low => 18
  | .high => 6

def delay : Which → Nat
  | .low => 498
  | .high => 486

def lead (q : Which) :=
  (Twin.train (carrier q).reverse [] 10).reverse++(carrier q).take (extra q)

def finish (q : Which) (r : Nat) :=
  (carrier q).take (extra q-(bit q r).toNat)++[warm]

def load (q : Which) (s : Tape) := plate (width q) (raw q) (lead q) s

def input (x : Tape) (n i : Nat) := Future x n ((stack i).reverse++face)

def start (r : Nat) := (stack r).reverse++face

def Works (q : Which) (r : Nat) := ∀i,
  Piece (film (stack 4) i (start r))
    (film (carrier q).reverse (i+12) (finish q r)) (width q) (raw q)

theorem group (h : input x n (4*i+r)) : Future x n (film (stack 4) i (start r)) := by
  rw [input,stack,Nat.add_comm,append_train,List.reverse_append,List.append_assoc] at h
  rw [film,←groups]
  exact h

theorem align (q : Which) (i r : Nat) :
    film (carrier q).reverse (i+12) (finish q r)=lead q++film pulse48.reverse i (front (bit q r)) := by
  induction i with
  | zero =>
    rw [finish]
    cases q <;> cases bit _ r <;> rfl
  | succ i ih =>
    rw [show i+1+12=1+(i+12) by omega,←film_more,film,ih,
      show (Twin.train (carrier q).reverse [] 1).reverse=carrier q from
        by simp [Twin.train],←List.append_assoc,
      show carrier q++lead q=lead q++pulse48 from by cases q <;> rfl,List.append_assoc,
      Nat.add_comm i 1,←film_more]
    rfl

theorem execute {q : Which} (e : Works q r) (hn : 2≤n) (h : input x n (4*i+r))
    (d : drop x n=load q s) :
    live (steps x (delay q)) (n+width q) i (bit q r) ∧
      drop (steps x (delay q)) (n+width q)=s := by
  have p : Piece (film (stack 4) i (start r))
      (film (carrier q).reverse (i+12) (finish q r)) (width q) (raw q) := e i
  rw [align] at p
  rw [show delay q=(lead q).length by cases q <;> rfl]
  exact p.clock hn (group h) d

end Field.Crystal.Digit

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
