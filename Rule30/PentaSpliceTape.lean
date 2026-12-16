import Rule30.PentaSpliceTrace
import Rule30.TwoFeedbackCrossGuard

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

/-- The installer supplies the mode and one operand. It does not
have access to the accumulator or to the next generated wire. -/
structure Tape where
  code : Nat → Bool × Bool

theorem shield {n : Nat} (h : Pins x n y) (p b : Bool) :
    Pins (deck p b x) (92+n) (deck p b y) := by
  have t := Dense.pins (qs:=[140453,140453,140453]) (by decide +kernel) h
  have s : Pins (short p x) (18+(57+n)) (short p y) := preserve (guard p) t
  have u : Pins (west p x) (73+n) (west p y) := fun i lo hi => s (i-2) (by omega) (by omega)
  rw [show 92+n=19+(73+n) by omega]
  exact preserve (Dense.shielded (q:=Five.code b)
    ((show ∀a : Bool,Dense.safe (Five.code a)=true by decide +kernel) b)) u

def Tape.stateAt (z : Tape) (d : Bool) : Nat → Bool
  | 0 => d
  | i+1 => op (z.code i).1 (z.code i).2 (z.stateAt d i)

def Tape.build (z : Tape) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => deck (z.code i).1 (z.code i).2 (z.build (i+1) k)

def Tape.store (z : Tape) (i : Nat) : Row :=
  fun j => z.build i (((-j).toNat+91)/92) j

def Tape.begin (z : Tape) (d : Bool) : Row := fun j =>
  if j<0 then z.store 0 j else if j<8 then (packet (state d)).testBit j.toNat else false

variable {k m n : Nat}

theorem Tape.stable (p : Tape) (i : Nat) (h : k≤m) (g : k≤n) :
    Pins (p.build i m) (92*k) (p.build i n) := by
  induction k generalizing i m n with
  | zero => intro j lo hi;omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        rw [build,build]
        rw [show 92*(k+1)=92+92*k by omega]
        exact shield (ih (i+1) (by omega : k≤m) (by omega : k≤n)) _ _

theorem Tape.pins (p : Tape) (i n : Nat) : Pins (p.store i) (92*n) (p.build i n) := by
  intro j lo hi
  let k := ((-j).toNat+91)/92
  exact p.stable i (Nat.min_le_left k n) (Nat.min_le_right k n) j (by unfold k;omega) hi

theorem Tape.supply (p : Tape) (i : Nat) :
    LeftEq (p.store i) (deck (p.code i).1 (p.code i).2 (p.store (i+1))) := by
  intro j hi
  let k := ((-j).toNat+91)/92
  have e := p.pins i (k+1) j (by unfold k;omega) hi
  rw [build] at e
  exact e.trans (shield (p.pins (i+1) k) (p.code i).1 (p.code i).2 j (by unfold k;omega) hi).symm

end Rule30.Penta.Splice
