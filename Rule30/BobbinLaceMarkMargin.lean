import Rule30.BobbinLaceMarkCell

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! A fixed comparison symbol and a zero margin long enough for
all accumulated length differences. -/

def left : Word := [false,true,true,true,false,false,false,false,true,
  false,true,true,true,true,true]
def right : Word := [false,false,false,false,true,true,true,true,
  false,true,true,false,false,false,false,false,false,false]
def tailCode (n : Nat) := left ++ (List.replicate (20*n) true ++ right)
def lft : Tape := [3,3,3,2,3,3,3,3,3]
def rgt : Tape := [2,2,2,2,3,3]
def pad3 (n : Nat) : Tape := List.replicate (20*n) 3
def tail2 (n : Nat) := lft++(pad3 n++rgt)
def tail3 : Tape := [3,3,3,3,3]

variable (n : Nat)

theorem printGap (k : Nat) : count 2 (List.replicate k true)=⟨2,List.replicate k 3⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.replicate_succ,count,ih];rfl

theorem prepare : count 1 (tailCode n)=⟨4,tail2 n⟩ := by
  rw [tailCode,count.append,show count 1 left=⟨2,lft⟩ from rfl]
  change pre lft (count 2 (List.replicate (20*n) true++right))=_
  rw [count.append,printGap]
  rfl

theorem sendGap : send 2 (pad3 n)=⟨2,[]⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : pad3 (n+1)=List.replicate 20 3 ++ pad3 n := by
      rw [pad3,Nat.mul_succ]
      rfl
    rw [h,send.append,show send 2 (List.replicate 20 3)=⟨2,[]⟩ from rfl]
    exact ih

theorem marginLength : (tailCode n).length=33+20*n ∧
    (tailCode n).count true=15+20*n := by
  have h : left.length=15 ∧ right.length=18 ∧ left.count true=9 ∧ right.count true=6 :=
    ⟨rfl,rfl,rfl,rfl⟩
  simp only [tailCode,List.length_append,List.count_append,List.length_replicate,h.1,
    h.2.1,h.2.2.1,h.2.2.2]
  simp <;> omega

theorem emitTail : send 4 (tail2 n)=⟨4,tail3⟩ := by
  rw [tail2,send.append,show send 4 lft=⟨2,[3]⟩ from rfl]
  change pre [3] (send 2 (pad3 n++rgt))=_
  rw [send.append,sendGap]
  rfl

theorem clear : send 4 tail3=⟨4,[]⟩ := rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
