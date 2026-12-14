import Rule30.CompassRadixEncoding

/-!
A binary queue in the Chime ranks. In increasing bit order each
symbol occupies 0,b,1. The prefix below j consists of ones. The first
three empty bits 0,0,0 at a symbol boundary denote the end.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Tally (point indexed quotient)
open Gray (state index)
open Pulse (Word)

def body : Word → Nat
  | [] => 0
  | b::w => 4+2*b.toNat+8*body w

def rank (j : Nat) (w : Word) := point j (body w)
def limit (j : Nat) (w : Word) := j+3*w.length

theorem twice (w : Word) : 2*(body w/2)=body w := by
  cases w with
  | nil => rfl
  | cons b w => rw [body];omega

theorem selected (j : Nat) (w : Word) : j=index (rank j w) := by
  apply (Turn.address (k:=body w/2) _).1
  rw [rank,indexed,twice]

theorem quotientAt (j : Nat) (w : Word) :
    rank j w/2^(j+1)=body w/2 := by
  rw [rank,Nat.pow_succ,←Nat.div_div_eq_div_mul,quotient]

theorem empty (j : Nat) : rank j []=2^j-1 := by simp [rank,body,point]

theorem scaled (j : Nat) (w : Word) :
    rank j w+1=2^j*(body w+1) := indexed _ _

theorem bounded (w : Word) : body w<2^(3*w.length) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [body,List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 from rfl]
    cases b <;> simp [Bool.toNat] <;> omega

theorem below (j : Nat) (w : Word) : rank j w<2^(limit j w) := by
  change rank j w+1≤2^(limit j w)
  rw [limit,Nat.pow_add,scaled]
  exact Nat.mul_le_mul_left _ (bounded w)

theorem consLimit (j : Nat) (b : Bool) (w : Word) :
    limit j (b::w)=limit (j+3) w := by
  rw [limit,limit,List.length_cons];omega

theorem append (u v : Word) :
    body (u++v)=body u+2^(3*u.length)*body v := by
  induction u with
  | nil => simp [body]
  | cons b u ih =>
    rw [List.cons_append,body,body,ih,List.length_cons,Nat.mul_succ,Nat.pow_add,
      show 2^3=8 from rfl,Nat.mul_comm _ 8,Nat.mul_assoc 8,Nat.mul_add 8,Nat.add_assoc];omega

theorem extend (j : Nat) (u v : Word) :
    rank j (u++v)=rank j u+2^(limit j u)*body v := by
  apply Nat.add_right_cancel (m:=1)
  rw [scaled,Nat.add_right_comm,scaled,append,Nat.add_right_comm (body u),
    Nat.mul_add (2^j),limit,Nat.pow_add,Nat.mul_assoc]

theorem marker (j : Nat) (b : Bool) (w : Word) :
    (rank j (b::w)).testBit (j+2)=true := by
  rw [show j+2=1+(j+1) by omega,Nat.testBit_add,quotientAt,Nat.testBit_add_one,
    Nat.testBit_zero,body]
  cases b <;> simp [Bool.toNat] <;> omega

theorem blank (j : Nat) : (rank j []).testBit (j+2)=false := by
  rw [show j+2=1+(j+1) by omega,Nat.testBit_add,quotientAt,body]
  rfl

theorem record (j : Nat) (b : Bool) (w : Word) :
    (state (rank j (b::w))).record j=b := by
  rw [(Turn.terms (selected ..)).1,quotientAt,body]
  cases b <;> simp [Bool.toNat] <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue
