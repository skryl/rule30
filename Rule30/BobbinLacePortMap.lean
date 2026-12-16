import Rule30.BobbinLaceWrite
import Rule30.DuetAutomaton

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
open HiddenTile.Ivy.Fifo (Word line)
open Watched (alarm)
open Watched.Control Watched.Control.Motion
open Duet (Map first second compute select)
open Duet.Sync (ticks pad machine)
open Twelve.Guard (deadline)
set_option maxRecDepth 5200
set_option maxHeartbeats 1300000
set_option Elab.async false

/-! A physical two-register projection. Every input action
uses at most one operand. No comparison is done by the encoder. -/
abbrev Reg := Duet.State
abbrev Script := List Map

def pack (q r : Bool) : Reg :=
  if r then (if q then 3 else 2) else (if q then 1 else 0)

def loadQ (x : Bool) : Map := fun i => pack x (second i)
def compareQ (y : Bool) : Map := fun i => pack ((!first i) && y) (second i || (first i ^^ y))

def emit : Script → Reg → Word
  | [],_ => []
  | f::g,i => first (f i)::emit g (f i)

def duration (x : Letter) := (printed (block x)).length

def actions (x : Letter) : Script :=
  [loadQ false,loadQ false,loadQ x.1,compareQ x.2]

def tail (x : Letter) := (printed (block x)).drop 4
def sequence (x : Letter) := actions x ++ (tail x).map loadQ

def sweep (u : Pairs) := u.flatMap sequence
def bad (u : Pairs) := decide (u.map Prod.fst ≠ u.map Prod.snd)

theorem parts (q r : Bool) : first (pack q r)=q ∧ second (pack q r)=r := by
  cases q <;> cases r <;> exact ⟨rfl,rfl⟩

theorem add (f g : Script) (i : Reg) : compute (f++g) i=compute g (compute f i) := by
  induction f generalizing i with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,compute,compute,ih]

theorem merge (f g : Script) (i : Reg) :
    emit (f++g) i=emit f i ++ emit g (compute f i) := by
  induction f generalizing i with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,emit,emit,compute,ih,List.cons_append]

theorem length (x : Letter) : (sequence x).length=duration x := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> rfl

theorem pulse (a b : Bool) (i : Reg) :
    compute (actions (a,b)) i=pack ((!a) && b) (second i || (a ^^ b)) := by
  simp only [actions,compute,loadQ,compareQ,(parts _ _).1,(parts _ _).2]

theorem mismatch (a b : Bool) (u : Pairs) :
    bad ((a,b)::u)=((a ^^ b) || bad u) := by
  simp only [bad,List.map_cons,ne_eq,List.cons.injEq]
  cases a <;> cases b <;> simp

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
