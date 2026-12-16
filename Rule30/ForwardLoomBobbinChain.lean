import Rule30.ForwardLoomBobbinCircuit
import Rule30.ForwardLoomBobbinCompare

/-! A small independent circuit example. Two exchanges on a
77-record tape control three newly generated high appends.
The third writes NAND. Exhaustion computes XOR. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chain
open HiddenTile.Ivy.Fifo (Word line tick table takeOne)
open Action (value write)
def opening : Word := [false,false,false,true,false,false,false,true,true,false,false]

def ending : Word := [false,false,false,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,false,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,false,false,true,true,false,false,false,false,true,false,true,false,false,false,true,false,false,false,false,true,false,false,false]

def bits (x y : Bool) := opening++[!y,y,false,!x,x]++ending
def tape (x y : Bool) := load (bits x y)
def initial (x y : Bool) := State.mk 0
  [0,3,3,value y,2+value x,2,0,2,3,4,1,1,0,0,3,1,2,1,1,0,1,4,3]
def both (x y : Bool) := !(x && y)

theorem setup (x y : Bool) :
    (bits x y).length=77 ∧ (tape x y).length=386 ∧
    count 1 (bits x y)=initial x y ∧ (printed (bits x y)).length=169 := by
  cases x <;> cases y <;> decide +kernel

def fast (p : Digit) : Tape → State
  | [] => ⟨p,[]⟩
  | r::xs => pre (put p r) (fast (next p r) xs)

theorem fast.eq (p : Digit) (xs : Tape) : fast p xs=send p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons r xs ih => rw [fast,send.cons,ih]

def advance (s : State) : Nat → State
  | 0 => s
  | n+1 =>
    let u := advance s n
    fast u.write u.ones

theorem advance.eq (s : State) (n : Nat) : advance s n=turns s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance,turns,turn,←ih]
    exact fast.eq _ _

def span (s : State) : Nat → Nat
  | 0 => 940
  | n+1 => span s n+(children (advance s n).ones).length

def date (x y : Bool) (n : Nat) := stamp (tape x y) (3+n)
def row (x y : Bool) (n : Nat) := children (advance (initial x y) n).ones

variable (x y : Bool)

theorem clock : stamp (tape x y) 2=771 ∧ stamp (tape x y) 3=940 := by
  obtain ⟨e,_,_,g⟩ := setup x y
  rw [tape,time]
  constructor
  · rw [e]
  rw [stamp,time,printedAt,e,g]

theorem atRow (n : Nat) : line source (tape x y) (date x y n)=row x y n := by
  rw [date,show 3+n=2+n+1 by omega,stamp,produced,exact,turns.add,tape,
      transduction,(setup x y).2.2.1,row,advance.eq]

theorem atTime (n : Nat) : date x y n=span (initial x y) n := by
  induction n with
  | zero => exact (clock x y).2
  | succ n ih =>
    have e : date x y (n+1)=date x y n+(line source (tape x y) (date x y n)).length :=
      rfl
    rw [e,atRow,ih,span,row]

end Rule30.ForwardLoom.Bobbin.Fifo.Chain
