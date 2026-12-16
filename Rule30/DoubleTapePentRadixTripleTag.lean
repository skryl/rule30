import Rule30.DoubleTapePentRadixTripleInput
import Rule30.DoubleTapePentRadixSevenSix

/-! One ordinary cyclic tag program with a productive phase and two
pure deletions. The four starting tapes use both possible head values
and include a nonhalting orbit and a delayed halt. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
open Queue (tape)
open Ivy.Fifo (line takeOne)

def program : CTS.Program :=
  ⟨3,by decide,fun j => if j.val=0 then [true,false,true] else []⟩

def issue : Op := {mix := true, gate := 4}
def pop : Op := {mix := false, gate := 0}
def rules (k : Nat) := if k%3=0 then issue else pop

abbrev Start := Fin 4
abbrev Slot := Fin 6

def initial (s : Start) : Value := [0,5,7,4][s.val]!
def slot (k : Nat) : Slot := ⟨if k<3 then k else 3+k%3, by split <;> omega⟩
def next (j : Slot) : Slot := ⟨if j.val=5 then 3 else j.val+1, by split <;> omega⟩
def table (s : Start) (j : Slot) : Value :=
  [[0,1,6,0,1,6],[5,6,0,4,4,4],[7,2,0,4,4,4],[4,4,4,4,4,4]][s.val]![j.val]!
def word (s : Start) := tape (initial s)
def Loaded (x : Row) (s : Start) := Ready x rules 0 (initial s)

theorem periodic (k : Nat) : rules (k+3)=rules k := by
  unfold rules
  rw [Nat.add_mod_right]

theorem installation : ∃e : Encoding,∀s,Loaded (e.row (word s)) s := by
  obtain ⟨e,g⟩ := Triple.installation (p:=rules) (a:=0) (d:=3) (by decide) (fun k _ => periodic k)
  refine ⟨e,fun s => ?_⟩
  have h := g (word s)
  rwa [word,tape.round] at h

theorem slot.succ (k : Nat) : slot (k+1)=next (slot k) := by
  apply Fin.ext
  simp only [slot,next]
  split <;> split <;> split <;> omega

theorem slot.mod (k : Nat) : k%3=(slot k).val%3 := by
  simp only [slot]
  split <;> omega

theorem rule (k : Nat) : rules k=rules (slot k).val := by
  unfold rules
  rw [slot.mod]

theorem app (k : Nat) :
    Ivy.Fifo.table program k=Ivy.Fifo.table program (slot k).val := by
  apply congrArg program.rules
  exact Fin.ext (slot.mod k)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem starts : ∀s : Start,table s (slot 0)=initial s := by decide +kernel

theorem valid : ∀s : Start,∀j : Slot,
    takeOne (Ivy.Fifo.table program j.val) (tape (table s j))=tape (table s (next j)) := by
  decide +kernel

theorem acts : ∀s : Start,∀j : Slot,
    advance (rules j.val) (table s j)=table s (next j) := by decide +kernel

theorem follows (s : Start) (k : Nat) :
    line program (word s) k=tape (table s (slot k)) := by
  induction k with
  | zero => rw [starts];rfl
  | succ k ih => rw [Ivy.Fifo.tick,ih,app,slot.succ,valid]

theorem physical (s : Start) (k : Nat) :
    value rules 0 (initial s) k=table s (slot k) := by
  induction k with
  | zero => rw [starts];rfl
  | succ k ih => rw [value_succ,Nat.zero_add,ih,rule,slot.succ,acts]

theorem fitsAll (s : Start) : Queue.Fits program (word s) := by
  intro k
  rw [Queue.fits,follows,tape.round]

theorem correct (s : Start) (k : Nat) :
    value rules 0 (initial s) k=Queue.input (line program (word s) k) := by
  rw [physical,follows,tape.round]

theorem empty (s : Start) (k : Nat) :
    line program (word s) k=[] ↔ s=3 ∨ (s≠0 ∧ 3≤k) := by
  have h : ∀u : Start,∀j : Slot,tape (table u j)=[] ↔ u=3 ∨ (u≠0 ∧ 3≤j.val) :=
    by decide +kernel
  have u : 3≤(slot k).val ↔ 3≤k := by
    simp only [slot]
    split <;> omega
  rw [follows,h,u]

variable {x : Row} {s : Start}

theorem Loaded.after (g : Loaded x s) (k : Nat) :
    Ready (orbit x k) rules k (Queue.input (line program (word s) k)) := by
  have h := Ready.after g k
  rwa [Nat.zero_add,correct] at h

theorem Loaded.report (g : Loaded x s) (t : Nat) :
    (found x t ↔ ∃k,t=anchor k ∧ line program (word s) k=[]) ∧
    (detector.fires (run x t) ↔ ∃k,t=anchor k ∧ line program (word s) k=[]) := by
  have h := Ready.report g t
  simp only [correct,(fitsAll _ _).empty] at h
  exact h

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
