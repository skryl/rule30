import Rule30.TwoMachine
import Rule30.DoubleRelayBobbinWeaveIndex

/-! A finite cell format for a simultaneous array of two position
counters. No cell contains a width, address or digit number. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter
set_option Elab.async false

inductive Phase where
  | start | check | split | feed | finish
  deriving DecidableEq, Repr

structure Cell (Q : Type) where
  pc : Q
  phase : Phase
  x : Bool
  y : Bool
  first : Bool
  middle : Bool
  active : Bool
  digit : Bool
  test : Index.DFA
  deriving DecidableEq, Repr

structure Order (Q : Type) where
  useX : Bool
  down : Bool
  next : Q
  zero : Q

abbrev Program (Q : Type) := Q → Two.Instr Q
variable {Q : Type}

def order (p : Program Q) (q : Q) : Order Q :=
  match p q with
  | .incX i => ⟨true,false,i,i⟩
  | .incY i => ⟨false,false,i,i⟩
  | .decX i z => ⟨true,true,i,z⟩
  | .decY i z => ⟨false,true,i,z⟩
  | .halt => ⟨false,false,q,q⟩

def stopping (p : Program Q) (q : Q) :=
  match p q with
  | .halt => true
  | _ => false

def chosen (o : Order Q) (s : Two.Config Q) := if o.useX then s.x else s.y
def target (o : Order Q) (s : Two.Config Q) :=
  if o.down then chosen o s-1 else chosen o s+1
def jump (o : Order Q) (s : Two.Config Q) := o.down && decide (chosen o s=0)

def changed (o : Order Q) (s : Two.Config Q) : Two.Config Q :=
  if o.useX then ⟨o.next,target o s,s.y⟩ else ⟨o.next,s.x,target o s⟩

def execute (o : Order Q) (s : Two.Config Q) : Two.Config Q :=
  if jump o s then {s with pc := o.zero} else changed o s

theorem halting (p : Program Q) (s : Two.Config Q) :
    stopping p s.pc=true ↔ Two.stopped p s := by
  unfold Two.stopped stopping
  cases p s.pc <;> simp

theorem execute_eq (p : Program Q) (s : Two.Config Q) (h : ¬Two.stopped p s) :
    execute (order p s.pc) s=Two.step p s := by
  unfold Two.stopped at h
  unfold Two.step order
  cases e : p s.pc <;> simp [execute,jump,chosen,changed,target] <;> contradiction

end Rule30.DoubleRelay.Bobbin.Weave.Counter
