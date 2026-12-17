import Rule30.BobbinSeamTurn

/-! Restore the left bank orientation by consuming three highs modulo five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

variable {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def shift (k : Nat) := v++rep left k
def tile : Tape := [0,2,0,2,0]
def stub : Tape := [0,2,0]
def emitted (k : Nat) := stub++rep tile k

theorem consumed (x y : Tape) (p : Digit) :
    steps ⟨p,x++y⟩ x.length=pre y (send p x) := by
  induction x generalizing y p with
  | nil => simp [steps,send.nil,pre]
  | cons r x ih =>
    rw [List.length_cons,Nat.add_comm,Pops.steps.add,List.cons_append]
    change steps ⟨next p r,(x++y)++put p r⟩ x.length=_
    rw [List.append_assoc,ih,send.cons,pre.assoc]

theorem rotation (n k : Nat) :
    rep right (k+n+1)=shift k++(rep left n++u) := by
  rw [right,rep.back,←List.append_assoc,rotate,shift,left,rep.add]
  simp only [List.append_assoc]

theorem copies (x y : Tape) (h : send 0 x=⟨0,y⟩) (n : Nat) :
    send 0 (rep x n)=⟨0,rep y n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,rep,send.append,h]
    change pre y (send 0 (rep x n))=_
    rw [ih]
    rfl

theorem print (k : Nat) : send 0 (shift k)=⟨0,emitted k⟩ := by
  rw [shift,send.append]
  change pre stub (send 0 (rep left k))=_
  rw [copies left tile (by decide +kernel)]
  rfl

theorem cut (a : Supplies 1 C) (n k : Nat) :
    steps (turns ⟨0,rep left (k+n+1)++C⟩ 10) (5*k+3)=
      ⟨0,(rep left n++u)++below C (history 1)++emitted k⟩ := by
  have l : 5*k+3=(shift k).length := by
    rw [shift,List.length_append,repLength]
    change 5*k+3=3+5*k
    omega
  rw [advanceLeft a,rotation,List.append_assoc,l,consumed,print]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
