import Rule30.CompassPilotParity
import Rule30.CompassRingSensor

/-!
Two index bits per letter suffice on both boards. On Queue they
give the letter and its presence. On Ring the current letter and
two bits give the next letter or the end.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Pulse (Word)

abbrev Pair := Bool × Bool

def chunk (n k : Nat) : Pair := (n.testBit (k+1),n.testBit (k+2))

def inputs (q : Queue.Panel) (x : Row) (k : Nat) : Pair :=
  (release q x (k+1),release q x (k+2))

def letter (p : Pair) : Option Bool := if p.2 then some p.1 else none

def followingBit (b : Bool) (p : Pair) : Option Bool :=
  if p.1=b then some false else if p.2=b then none else some true

theorem get {q : Queue.Panel} {x : Row} {N : Nat}
    (h : Board q x N) (k : Nat) : inputs q x k=chunk N k := by
  rw [inputs,observed h,observed h,chunk]

theorem lower {d m : Nat} (u : d<2^m) (v : 2<m) (n : Nat) :
    chunk (2^m*n+d) 0=chunk d 0 := by
  rw [chunk,chunk,Nat.testBit_two_pow_mul_add n u,Nat.testBit_two_pow_mul_add n u,
    if_pos (by omega),if_pos (by omega)]

theorem upper {d m : Nat} (u : d<2^m) (n k : Nat) :
    chunk (2^m*n+d) (k+m)=chunk n k := by
  rw [chunk,chunk,Nat.testBit_two_pow_mul_add n u,Nat.testBit_two_pow_mul_add n u,
    if_neg (by omega),if_neg (by omega),show k+m+1-m=k+1 by omega,
    show k+m+2-m=k+2 by omega]

theorem Q (w : Word) (e : Bool) (n : Nat) :
    letter (chunk (Queue.body w+e.toNat) (3*n))=(w.drop n).head? := by
  induction n generalizing w e with
  | zero =>
    cases w with
    | nil => cases e <;> decide
    | cons b w =>
      rw [Queue.body,show 4+2*b.toNat+8*Queue.body w+e.toNat=
        2^3*Queue.body w+(4+2*b.toNat+e.toNat) by omega,
        Nat.mul_zero,lower (m:=3) (by cases b <;> cases e <;> decide) (by decide)]
      cases b <;> cases e <;> rfl
  | succ n ih =>
    cases w with
    | nil =>
      have z (i : Nat) : e.toNat.testBit (i+1)=false := by
        rw [Nat.testBit_add_one,show e.toNat/2=0 by cases e <;> rfl,Nat.zero_testBit]
      rw [Queue.body,Nat.zero_add,chunk,z,z]
      rfl
    | cons b w =>
      rw [Queue.body,show 4+2*b.toNat+8*Queue.body w+e.toNat=
        2^3*Queue.body w+(4+2*b.toNat+e.toNat) by omega,
        Nat.mul_succ,upper (m:=3) (by cases b <;> cases e <;> decide),List.drop_succ_cons]
      exact ih _ false

theorem R (w : Word) (e : Bool) (n : Nat) {b : Bool} {v : Word} (h : w.drop n=b::v) :
    followingBit b (chunk (Ring.body w+e.toNat) (4*n))=v.head? := by
  induction n generalizing w e with
  | zero =>
    rw [List.drop_zero] at h
    rw [h,Ring.body,show Ring.digit b v.head?+16*Ring.body v+e.toNat=
      2^4*Ring.body v+(Ring.digit b v.head?+e.toNat) by omega,Nat.mul_zero,
      lower (m:=4) (by have := Ring.digits b v.head?;cases e <;> simp <;> omega) (by decide)]
    generalize v.head?=a
    rcases a with _|(_|_) <;> cases b <;> cases e <;> decide
  | succ n ih =>
    cases w with
    | nil => contradiction
    | cons c w =>
      rw [Ring.body,show Ring.digit c w.head?+16*Ring.body w+e.toNat=
        2^4*Ring.body w+(Ring.digit c w.head?+e.toNat) by omega,Nat.mul_succ,
        upper (m:=4) (by have := Ring.digits c w.head?;cases e <;> simp <;> omega)]
      exact ih _ false h

end Rule30.Rotor.Front.Pair.Compass.Pilot
