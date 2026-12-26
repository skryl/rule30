import Rule30.BobbinLogicTailTrioCarry

/-! A controller encoded by any fixed number of dynamic bits.
Two words around an independent field reveal those bits as the
field's entering history. The same read removes an extra low 3
from the live unary operand. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
open Action (rep)
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends convert realizes)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

def binaryMenu (f : Bool → Tape) :=
  rightLink ++ select (fun i =>
    convert (rest 46) (rest 46) (f (decide (i=1)))) ++ leftLink

theorem pick (b : Bool) (f : Bool → Tape) :
    Sends (mode b) (binaryMenu f) (mode b) (f b) := by
  obtain ⟨x,y⟩ := connect _ (admissible b)
  have a := choose (index b) (fun i =>
    convert (rest 46) (rest 46) (f (decide (i=1))))
  rw [show decide (index b=1)=b by cases b <;> decide] at a
  have g := a.thenRun (realizes _ _ _ rfl)
  have j := ((y.thenRun (Sends.empty _)).join g).join (x.thenRun (Sends.empty _))
  rw [List.nil_append,List.append_nil] at j
  exact j

def menu : Nat → (Word → Tape) → Tape
  | 0,f => f []
  | h+1,f => binaryMenu fun b => menu h (fun w => f (b::w))

theorem chooseWord (h : Nat) (f : Word → Tape) (w : Word) (l : w.length=h) :
    Sends (trace w) (menu h f) (trace w) (f w) := by
  subst h
  induction w generalizing f with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [List.length_cons,menu]
    exact (pick b _).thenRun (ih _)

def padRead (h : Nat) := idle (100*h+46) ++ grow
def inward (h : Nat) := entering 0 ++ padRead h
def middle (h : Nat) := leaving 0 ++ padRead h
def outward (h : Nat) := (entering 0).tail ++ padRead h ++ [0]

theorem times (h : Nat) : (inward h).length = 100*(h+1) ∧
    (middle h).length = 100*(h+1) ∧ (outward h).length = 100*(h+1) := by
  simp only [inward,middle,outward,padRead,idle,List.length_append,List.length_replicate,
    show (entering 0).length=36 from rfl,show (leaving 0).length=36 from rfl,
    show (entering 0).tail.length=35 from rfl,show grow.length=18 from rfl,
    List.length_cons,List.length_nil]
  omega

theorem remove (h x : Nat) :
    Sends (inward h) (rep unit (5*x+3)) (middle h) (rep unit x) := by
  have a := (head 0).thenRun (Sends.empty (padRead h))
  have z := (body 0).thenRun ((fixed (100*h+46)).thenRun Trio.transfer)
  rw [Nat.add_comm,rep.add,rep.mul]
  exact a.join (Scale.copies z x)

def bits (q : Word) := false::q

def guard (q : Word) : Pair :=
  ⟨convert (middle q.length) (trace (bits q)) [],
   convert (trace (bits q)) (outward q.length) []⟩

def state (q : Word) (u : Tape) (x : Nat) :=
  board ((guard q).load u) (5*x+3)

theorem reveal (q : Word) (x : Nat) {u v : Tape}
    (g : Sends (trace (bits q)) u (trace (bits q)) v) :
    turns (state q u x) (100*(q.length+1))=board v x := by
  have l : (trace (bits q)).length = 100*(q.length+1) := traceLen _
  obtain ⟨e,i,o⟩ := times q.length
  have a := realizes _ _ [] (i.trans l.symm)
  have b := realizes _ _ [] (l.trans o.symm)
  have t := (remove q.length x).join ((a.join g).join b)
  rw [List.nil_append,List.append_nil] at t
  have j : 0::outward q.length = inward q.length ++ [0] := rfl
  have p := Scale.closes (p:=0) (q:=0) (i:=inward q.length)
    (a:=(state q u x).ones) ((congrArg (List.cons 0) t.1).trans j)
  rw [e] at p
  exact p.trans (congrArg (fun z => (⟨0,z⟩ : State)) t.2)

/-- One common pair stores the choices for the whole state table. -/
def cabinet (h : Nat) (f : Word → Pair) : Pair :=
  ⟨menu (h+1) (fun w => (f w.tail).west),menu (h+1) (fun w => (f w.tail).east)⟩

theorem selectRow (h : Nat) (f : Word → Pair) (q : Word) (l : q.length=h)
    (x : Nat) {u v : Tape} (g : Sends (trace (bits q)) u (trace (bits q)) v) :
    turns (state q ((cabinet h f).load u) x) (100*(h+1)) = board ((f q).load v) x := by
  subst h
  have a := chooseWord (q.length+1) (fun w => (f w.tail).west) (bits q) rfl
  have z := chooseWord (q.length+1) (fun w => (f w.tail).east) (bits q) rfl
  exact reveal q x ((a.join g).join z)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
