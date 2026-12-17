import Rule30.ForwardLoomBobbinScaleFlow
import Rule30.BobbinPopsCycle

/-! Two generated halves transfer the write phase and exchange lengths. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

variable {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def u : Tape := [0,1]
def v : Tape := [0,1,0]
def left := u++v
def right := v++u

def history (p : Digit) : Tape := [0,1,4,4,4,1,p,3,4,3]
def endAt (p : Digit) : Tape := [1,4,4,4,1,p,3,4,3,0]

theorem change :
    act u (history 1)=history 3 ∧ below u (history 1)=v ∧
    act v (history 3)=history 1 ∧ below v (history 3)=u := by
  decide +kernel

theorem pair :
    (act left (history 1)=history 1 ∧ below left (history 1)=right) ∧
    (act right (history 3)=history 3 ∧ below right (history 3)=left) := by
  obtain ⟨a,b,c,d⟩ := change
  simp [left,right,Action.append,below.product,a,b,c,d]

theorem bank (n : Nat) :
    (act (rep left n) (history 1)=history 1 ∧
      below (rep left n) (history 1)=rep right n) ∧
    (act (rep right n) (history 3)=history 3 ∧
      below (rep right n) (history 3)=rep left n) :=
  ⟨Scale.copies pair.1 n,Scale.copies pair.2 n⟩

theorem handoff (n : Nat) :
    act (rep left n++u) (history 1)=history 3 ∧
    below (rep left n++u) (history 1)=rep right n++v ∧
    act (rep right n++v) (history 3)=history 1 ∧
    below (rep right n++v) (history 3)=rep left n++u := by
  obtain ⟨⟨a,b⟩,c,d⟩ := bank n
  obtain ⟨e,f,g,h⟩ := change
  simp [Action.append,below.product,a,b,c,d,e,f,g,h]

theorem repLength (x : Tape) (n : Nat) : (rep x n).length=x.length*n := by
  induction n with
  | zero => rw [Nat.mul_zero,rep];rfl
  | succ n ih =>
    rw [rep,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem rotate (x y : Tape) (n : Nat) :
    rep (x++y) n++x=x++rep (y++x) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,rep,List.append_assoc,ih]
    simp only [List.append_assoc]

def Supplies (p : Digit) (C : Tape) := act C (history p)=endAt p

theorem advanceLeft (a : Supplies 1 C) (n : Nat) :
    turns ⟨0,rep left n++C⟩ 10=⟨0,rep right n++below C (history 1)⟩ := by
  have h := Scale.joined (p:=0) (q:=0) (u:=C) (bank n).1.1
    (show 0::act C (history 1)=history 1++[0] by rw [a];rfl)
  rw [(bank n).1.2] at h
  exact h

theorem advanceRight (a : Supplies 3 C) (n : Nat) :
    turns ⟨0,rep right n++C⟩ 10=⟨0,rep left n++below C (history 3)⟩ := by
  have h := Scale.joined (p:=0) (q:=0) (u:=C) (bank n).2.1
    (show 0::act C (history 3)=history 3++[0] by rw [a];rfl)
  rw [(bank n).2.2] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
