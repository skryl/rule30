import Rule30.ForwardLoomSpindleEdit

/-! A stationary NAND on two independent records. Two ordinary
pair rotations generate both complementary words. A single repeated
table processes every later queue, including the nonhalting loop.
Each protected state is a literal residual queue in this family. -/
namespace Rule30.ForwardLoom.Spindle.Nand
open Bobbin (source B X Y consume five)
open Bobbin.Logic (bit pair)
open HiddenTile.Ivy.Fifo (line Word)
open HiddenTile.Holly (Phase)

inductive Rest where
  | empty | zeros | shortB | shortY | bx | yy | byy | fixed
  deriving DecidableEq, Repr

def tape : Rest → Word
  | .empty => []
  | .zeros => [false,false,false]
  | .shortB => B ++ [false,false]
  | .shortY => Y ++ [false,false]
  | .bx => B ++ [false] ++ X
  | .yy => Y ++ [false] ++ Y
  | .byy => B ++ [false] ++ Y
  | .fixed => pair true true

def advance : Rest → Rest
  | .empty => .empty
  | .zeros => .empty
  | .shortB => .zeros
  | .shortY => .shortB
  | .bx => .shortY
  | .yy => .bx
  | .byy => .shortB
  | .fixed => .fixed

def encode : Rest → Phase
  | .empty => 4
  | .zeros => 3
  | .shortB => 1
  | .shortY => 6
  | .bx => 8
  | .yy => 7
  | .byy => 5
  | .fixed => 0

def enter : Bool → Bool → Rest
  | true,true => .byy
  | true,false => .bx
  | false,true => .yy
  | false,false => .fixed

def pending (a b : Bool) : Slots := ⟨a,b,true⟩
def rear (a b : Bool) := bit b ++ [false] ++ bit (!a)

def path (a b : Bool) : Nat → Rest
  | 0 => enter (!a) (!b)
  | k+1 => advance (path a b k)

def value (a b : Bool) : Nat → Phase
  | 0 => code (pending a b)
  | 1 => code (pending b (!a))
  | k+2 => encode (path a b k)

theorem decode (q r : Rest) : encode q=encode r ↔ q=r := by
  cases q <;> cases r <;> decide

theorem pop (r : Rest) : consume (tape r)=tape (advance r) := by cases r <;> rfl

theorem staged (a b : Bool) :
    line source (pair a b) 5=rear a b ∧
    line source (pair a b) 10=[false] ++ bit (!a) ++ bit (!b) := by
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem started (a b : Bool) :
    encode (enter a b)=code (pending a b) ∧
    tape (enter a b)=[false] ++ bit a ++ bit b := by
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem queue (a b : Bool) (k : Nat) :
    line source (pair a b) (5*(k+2))=tape (path a b k) := by
  induction k with
  | zero => exact (staged a b).2.trans (started _ _).2.symm
  | succ k ih => rw [show k+1+2=k+2+1 by omega,five,ih,path,pop]

theorem vacant (a b : Bool) (k : Nat) :
    value a b k=4 ↔ line source (pair a b) (5*k)=[] := by
  match k with
  | 0 => cases a <;> cases b <;> decide
  | 1 => cases a <;> cases b <;> decide +kernel
  | k+2 => rw [value,queue];cases path a b k <;> decide

end Rule30.ForwardLoom.Spindle.Nand
