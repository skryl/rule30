import Rule30.CompassQueueMarked
import Rule30.WatchHeadPilotPins

/-!
Four-bit symbols with one-symbol lookahead. The final nibble is
always twelve. Each base-16 suffix has residue modulo 13 determined
by exactly its head or by emptiness. The stream launches at index
16^j times one plus this number.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open Pulse (Word)
open HeadPilot (q live)

def digit (b : Bool) (next : Option Bool) : Nat :=
  (match next with
  | none => 10
  | some false => 12
  | some true => 6) + 2*b.toNat

def body : Word → Nat
  | [] => 12
  | b::w => digit b w.head? + 16*body w

def scale (j : Nat) := 2^(4*j)
def launch (j : Nat) (w : Word) := scale j*(body w+1)
def row (j : Nat) (w : Word) := live (launch j w)

theorem digits (b : Bool) (head : Option Bool) :
    6≤digit b head ∧ digit b head≤14 ∧ digit b head%2=0 := by
  cases head with
  | none => cases b <;> decide
  | some u => cases b <;> cases u <;> decide

theorem shape (w : Word) : 12≤body w ∧ body w%2=0 := by
  induction w with
  | nil => decide
  | cons b w ih => have := digits b w.head?;rw [body];omega

theorem large {v : Word} (h : v≠[]) : 198≤body v := by
  cases v with
  | nil => contradiction
  | cons b w => have := (shape w).1;have := digits b w.head?;rw [body];omega

theorem stepScale (j : Nat) : scale (j+1)=scale j*16 := by
  rw [scale,scale,Nat.mul_succ,Nat.pow_add]

theorem positive (j : Nat) : 0<scale j := Nat.two_pow_pos _

theorem tip (j : Nat) : launch j []=scale j*13 := rfl

theorem clock (j : Nat) (b : Bool) (w : Word) :
    launch j (b::w)=scale (j+1)*body w+scale j*(digit b w.head?+1) := by
  rw [launch,body,stepScale,Nat.mul_assoc,←Nat.mul_add]
  congr 1;omega

def skip (j : Nat) (b : Bool) (w : Word) := scale j*(15-digit b w.head?)

theorem skipped (j : Nat) (b : Bool) (w : Word) :
    0<skip j b w ∧ skip j b w<scale (j+1) ∧
      launch j (b::w)+skip j b w=launch (j+1) w := by
  have u := digits b w.head?
  rw [skip,clock,launch,Nat.mul_succ (scale (j+1)),Nat.add_assoc,←Nat.mul_add,
    show digit b w.head?+1+(15-digit b w.head?)=16 by omega,stepScale]
  exact ⟨Nat.mul_pos (positive j) (by omega),
    Nat.mul_lt_mul_of_pos_left (by omega) (positive j),rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Ring
