import Rule30.BobbinLogicReturnCyclerTwinProductDigit
import Rule30.BobbinLogicTailTrioEnd

/-! Low-digit affine programs over the same unbounded register.
The relation specifies the observed branch and time. Neither is
given to the compiler. All pending tables are part of the input. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail
open Calls.Tail
open Calls.Tail.Trio (Site)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

def program (v : Tape) : List Table → Tape
  | [] => v
  | d::ds => install d (program v ds)

def input (v : Tape) (ds : List Table) (n : Nat) : Word := Trio.tape (program v ds) n

inductive Runs : List Table → Nat → Nat → Nat → Prop where
  | done (n : Nat) : Runs [] n n 0
  | step (d : Table) (i : Site) (x : Nat) {ds : List Table} {m t : Nat}
      (h : Runs ds (image d i x) m t) :
      Runs (d::ds) (5*x+Trio.digit i) m (duration d i+t)

theorem programAppend (v : Tape) (ds es : List Table) :
    program v (ds++es)=program (program v es) ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [List.cons_append,program,ih,program]

theorem installed (v : Tape) (ds : List Table) (n : Nat) :
    scan 0 (input v ds n)=Trio.board (program v ds) n := Energy.install _ _

variable {ds : List Table} {n m t : Nat}

theorem walk (h : Runs ds n m t) (v : Tape) :
    turns (Trio.board (program v ds) n) t=Trio.board v m := by
  induction h with
  | done => rfl
  | step d i x _ ih => rw [program,turns.add,call,ih]

theorem checkpoint (h : Runs ds n m t) (es : List Table) (v : Tape) :
    let w := input v (ds++es) n
    read w (stamp w t)=Trio.board (program v es) m := by
  dsimp only
  rw [Fifo.exact,installed,programAppend,walk h]

theorem continues (h : Runs ds n m t) (v : Tape) (j : Nat) :
    let w := input v ds n
    read w (stamp w (t+j))=turns (Trio.board v m) j := by
  dsimp only
  rw [Fifo.exact,installed,turns.add,walk h]

theorem raw (h : Runs ds n m t) (v : Tape) (j : Nat) :
    let w := input v ds n
    line source w (stamp w (t+j+1))=children (turns (Trio.board v m) j).ones := by
  dsimp only
  rw [stamp,produced,continues h]

theorem empties (h : Runs ds n m t) (v : Tape) :
    (∃j,line source (input v ds n) j=[]) ↔ drains (Trio.board v m) := by
  rw [Fifo.halt,installed,Depth.drop _ t,walk h]

/-- The first call on 5x+3 computes 7x+1. That result chooses
between a reset and multiplication by eleven on the next call. -/
def exampleTable (i : Site) : Nat × Nat :=
  match i.val with
  | 0 => (7,1)
  | 1 => (0,4)
  | _ => (11,3)

theorem resetFamily (j : Nat) :
    Runs [exampleTable,exampleTable] (25*j+3) 4 544 := by
  have h := Runs.step exampleTable 1 (7*j) (Runs.done _)
  have h1 : image exampleTable 0 (5*j)=5*(7*j)+Trio.digit 1 := by
    change 7*(5*j)+1=5*(7*j)+1
    omega
  have h2 : image exampleTable 1 (7*j)=4 := by change 0*(7*j)+4=4;rw [Nat.zero_mul]
  rw [←h1,h2] at h
  rw [show 25*j+3=5*(5*j)+Trio.digit 0 by change 25*j+3=5*(5*j)+3;omega]
  exact Runs.step exampleTable 0 (5*j) h

theorem growFamily (j : Nat) :
    Runs [exampleTable,exampleTable] (25*j+23) (77*j+58) 694 := by
  have h := Runs.step exampleTable 2 (7*j+5) (Runs.done _)
  have h1 : image exampleTable 0 (5*j+4)=5*(7*j+5)+Trio.digit 2 := by
    change 7*(5*j+4)+1=5*(7*j+5)+4
    omega
  have h2 : image exampleTable 2 (7*j+5)=77*j+58 := by
    change 11*(7*j+5)+3=77*j+58
    omega
  rw [←h1,h2] at h
  rw [show 25*j+23=5*(5*j+4)+Trio.digit 0 by change 25*j+23=5*(5*j+4)+3;omega]
  exact Runs.step exampleTable 0 (5*j+4) h

/-- A fixed final table consumes the last low digit. It either drains
or leaves a permanent live high, independently of the remaining quotient. -/
def terminal (a : Site → Bool) :=
  Trio.Branch.install (fun _ => none) (fun i => Trio.Branch.answer (a i))

theorem halts {i : Site} {x : Nat} (h : Runs ds n (5*x+Trio.digit i) t) (a : Site → Bool) :
    (∃j,line source (input (terminal a) ds n) j=[]) ↔ a i=true := by
  apply Trio.Branch.iff_answer
  refine ⟨t+Trio.Branch.duration (fun _ => none),?_⟩
  rw [turns.add,walk h,terminal,Trio.Branch.run (Trio.Branch.prepared _ _) i x]
  rfl

def test (i : Site) := decide (i=2)
def exampleInput (n : Nat) := input (terminal test) [exampleTable,exampleTable] n

theorem drainsFamily (j : Nat) :
    ∃t,line source (exampleInput (25*j+3)) t=[] :=
  (halts (i:=2) (x:=0) (resetFamily j) test).mpr rfl

theorem liveFamily (j : Nat) :
    ¬∃t,line source (exampleInput (125*j+23)) t=[] := by
  have h := growFamily (5*j)
  rw [show 25*(5*j)+23=125*j+23 by omega,
    show 77*(5*j)+58=5*(77*j+11)+Trio.digit 0 by change 77*(5*j)+58=5*(77*j+11)+3;omega] at h
  exact fun e => Bool.false_ne_true ((halts (i:=0) (x:=77*j+11) h test).mp e)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail
