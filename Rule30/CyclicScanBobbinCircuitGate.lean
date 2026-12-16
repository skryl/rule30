import Rule30.CyclicScanBobbinCircuitRun

/-! Three neutral sweeps implement AND and NOR, with the same single-residue carrier at entry and exit. The first sweep writes affine combinations, the second changes the length and content, and the third regenerates the signal. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def pulse (a : Bool) : Tape := if a then [3] else []

inductive Gate where
  | both
  | neither
  deriving DecidableEq, Repr

inductive Slot where
  | fixed (r : Digit)
  | first
  | second
  deriving DecidableEq, Repr

open Slot Gate

def Gate.result (g : Gate) (a b : Bool) :=
  match g with
  | both => a && b
  | neither => (!a) && (!b)

def Gate.plan : Gate → List Slot
  | both => [fixed 3,fixed 1,fixed 0,fixed 0,first,first,fixed 0,fixed 0,
      fixed 0,first,first,first,fixed 1,fixed 3,first,second,
      fixed 0,fixed 3,first,first,second,fixed 0,first,first,
      first,second,second,second,fixed 1,fixed 1,first,first,
      fixed 1,fixed 1,first,first,fixed 0,fixed 0,fixed 3,fixed 3]
  | neither => [fixed 3,fixed 1,fixed 0,fixed 0,first,first,first,fixed 1,
      fixed 1,fixed 1,first,first,fixed 1,fixed 3,first,first,
      first,first,second,second,second,second,fixed 1,fixed 3,
      first,first,first,second,second,second,second,fixed 0,
      fixed 3,fixed 3,fixed 3,first,first,second,second,fixed 0,
      fixed 0,fixed 3,fixed 3,first,first,first,fixed 0,fixed 0,
      first,first,first,fixed 0,fixed 0,fixed 3,fixed 3]

def Slot.emit (u v : Tape) : Slot → Tape
  | fixed r => [r]
  | first => u
  | second => v

def Gate.apply (g : Gate) (u v : Tape) := g.plan.flatMap (Slot.emit u v)

def pattern (a b : Bool) : Tape :=
  [3,1,1] ++ List.replicate 3 (if a then 3 else 1) ++
  [3,2+(if a then 1 else 0)+(if b then 1 else 0),
    3+(if a then 3 else 0)+(if b then 2 else 0),
    if a then 1 else 0,if a then 1 else 0,
    if a then 3 else 0,if a then 3 else 0,3,3]

def interim (a b : Bool) : Tape :=
  if a && b then [3,3,2,3,3,3] else List.replicate (if a then 5 else 10) 3

def invert (g : Gate) (x : Bool) := if g=neither then !x else x

set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

theorem Gate.starts (g : Gate) (a b : Bool) :
    send 0 (g.apply (pulse a) (pulse b))=⟨0,pattern (invert g a) (invert g b)⟩ := by
  cases g <;> cases a <;> cases b <;> decide +kernel

theorem blend (a b : Bool) : send 0 (pattern a b)=⟨0,interim a b⟩ := by
  cases a <;> cases b <;> decide +kernel

theorem readback (a b : Bool) : send 0 (interim a b)=⟨0,pulse (a && b)⟩ := by
  cases a <;> cases b <;> decide +kernel

theorem Gate.fires (g : Gate) (a b : Bool) :
    Runs 3 (g.apply (pulse a) (pulse b)) (pulse (g.result a b)) := by
  have f := Runs.step (g.starts a b)
  have h := Runs.step (blend (invert g a) (invert g b))
  have j := Runs.step (readback (invert g a) (invert g b))
  have e : (invert g a && invert g b) = g.result a b := by cases g <;> rfl
  rw [e] at j
  exact (f.chain h).chain j

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
