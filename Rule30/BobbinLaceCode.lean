import Rule30.ForwardLoomBobbinCompare

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option Elab.async false

/-! Independent choices occupy disjoint positions in a fixed record code. -/
abbrev Letter := Bool × Bool
abbrev Pairs := List Letter

def block (x : Letter) : Word :=
  let a := x.1
  let b := x.2
  [false,a,b,b,b,b,a,a,a,a,a,b,a,a,a,a,false,false,false,false]

def code (u : Pairs) := u.flatMap block ++ [false,false,false]
def start (u : Pairs) := load (code u)
def same (u : Pairs) := u.map Prod.fst=u.map Prod.snd

def original : Letter → Tape
  | (false,false) => []
  | (true,false) => [3,2,2,2,2,2,3,3,3,3]
  | (false,true) => [4,4,4,4,4]
  | (true,true) => List.replicate 15 3

def later : Letter → Tape
  | (true,false) => [1,1,1,1,1]
  | (false,true) => [1,2,1,2,1,2,1,2,1,2]
  | _ => []

theorem shape (u : Pairs) : (code u).length=20*u.length+3 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    rw [code,List.flatMap_cons,List.append_assoc,←code,List.length_append,ih,
      show (block x).length=20 by rfl,List.length_cons]
    omega

theorem size (u : Pairs) : (start u).length=100*u.length+16 := by
  rw [start,load.length,shape]; omega

theorem distinct (x : Letter) :
    (block x)[1]?=some x.1 ∧ (block x)[2]?=some x.2 := ⟨rfl,rfl⟩

theorem raw (x : Letter) : count 1 (block x)=⟨1,original x⟩ := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> rfl

theorem nextBlock (x : Letter) : send 4 (original x)=⟨4,later x⟩ := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> rfl

theorem firstPasses (u : Pairs) :
    count 1 (code u)=⟨4,u.flatMap original⟩ := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    rw [code,List.flatMap_cons,List.append_assoc,←code,count.append,raw]
    simp only [ih,List.flatMap_cons,pre]

theorem third (u : Pairs) :
    send 4 (u.flatMap original)=⟨4,u.flatMap later⟩ := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,send.append,nextBlock]
    simp only [ih,List.flatMap_cons,pre]

end Rule30.ForwardLoom.Bobbin.Fifo.Lace
