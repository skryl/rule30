import Rule30.BobbinLogicReturnCallsHalt

/-! One stored high at residue two controls a branch and returns
as exactly that same high. This works for arbitrary successors
without a copy of the bit in the reader program. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cell
open Drift (Sends)
open Exact (branch phaseOf passes)
set_option Elab.async false

def bit (b : Bool) : Tape := if b then [2] else []
def lead : Tape := [0,2,3,4,4,4,4,3,3]
def exit : Tape := [2,3,4,4,4,4,3,3,0]
def mode (b : Bool) : Digit := if b then 1 else 3
def pulse (b : Bool) : Digit := if b then 3 else 0
def last (b : Bool) := List.replicate 4 (mode b)
def enter (b : Bool) := lead++[0]++last b
def out (b : Bool) := lead++[pulse b]++last b

theorem stays (b : Bool) : Sends (enter b) (bit b) (out b) (bit b) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem constant {p : Digit} {w v : Tape} {n : Nat}
    (g : passes p n w v=true) : Sends (List.replicate n p) w (List.replicate n p) v := by
  induction n generalizing w with
  | zero =>
    rw [passes,beq_iff_eq] at g
    subst w
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,h⟩ := (Exact.passes.cons ..).mp g
    obtain ⟨y,z⟩ := ih h
    rw [List.replicate_succ,Sends,Action.act,Action.below,a,y,z]
    exact ⟨rfl,rfl⟩

def select (f : Bool → State) := branch 1 3 (f true) (f false)
def program (f : Bool → State) := Drift.convert lead exit ([3,3,3]++select f)

theorem gate (b : Bool) (f : Bool → State) :
    Sends ([mode b]++last b) (select f) (last b++[(f b).write]) (f b).ones := by
  have e : Exact.Emit (!b) (mode b) (select f) (f b) := by
    cases b <;> exact Exact.branch.ok 1 3 (f true) (f false) _
  obtain ⟨x,g,h⟩ := e
  rw [show phaseOf (!b)=mode b by cases b <;> rfl] at g
  have r := (constant g).thenRun (Sends.row (p:=mode b) (q:=(f b).write)
    (v:=(f b).ones) h)
  rw [show [mode b]++last b=last b++[mode b] by rfl]
  exact r

theorem reader (b : Bool) (f : Bool → State) :
    Sends (out b) (program f) (exit++last b++[(f b).write]) (f b).ones := by
  have a : Sends ([pulse b]++last b) [3,3,3] ([mode b]++last b) [] := by
    cases b <;> exact ⟨rfl,rfl⟩
  have h := a.join (gate b f)
  rw [List.nil_append] at h
  rw [out,List.append_assoc,List.append_assoc exit]
  exact (Drift.realizes lead exit _ rfl).thenRun h

def load (b : Bool) (u : Tape) : State := ⟨0,bit b++u⟩

theorem query (b : Bool) (f : Bool → State) :
    turns (load b (program f)) 14=pre (bit b) (f b) := by
  have g := (stays b).join (reader b f)
  have h := Scale.closes (p:=0) (q:=(f b).write) (a:=bit b++program f) (i:=enter b)
    (by rw [g.1];rfl)
  rw [g.2] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cell
