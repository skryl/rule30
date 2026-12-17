import Rule30.BobbinSeamCut

/-! Each optional high grows into a new five-high word, added to the older bank. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

variable {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def starter : Tape := [0,2,2,0,4,2,1,4,4,2,2,1,1,1,1]
def terminal : Tape := [1,4,2,3,1,4,4,4,0,1,4,2,4,4,1]
def arm (m : Nat) := starter++rep [0] m++terminal
def gate : Tape := [0,4,3,0,1,4,4,3,4,3]
def rest : Tape := [3,4,0,1,1,0,0,2,3,0,2]
def endWord := rest++stub
def seed (n m : Nat) := State.mk 0 (rep left n++arm m)
def verdict (n : Nat) := State.mk 0 (rep left n++endWord)

theorem beforeGate : act starter (history 1)=gate ∧ below starter (history 1)=v := by
  decide +kernel

theorem generated (m : Nat) :
    act (rep [0] m) gate=gate ∧ below (rep [0] m) gate=rep left m :=
  Scale.copies (by decide +kernel) m

theorem afterGate : act terminal gate=endAt 1 ∧ below terminal gate=rest := by
  decide +kernel

theorem installed (m : Nat) : Supplies 1 (arm m) ∧
    below (arm m) (history 1)=v++rep left m++rest := by
  obtain ⟨a,c⟩ := beforeGate
  obtain ⟨d,e⟩ := generated m
  obtain ⟨f,g⟩ := afterGate
  simp only [Supplies,arm,Action.append,below.product,a,c,d,e,f,g,and_self]

theorem increase (n m : Nat) :
    steps (turns (seed n m) 10) 3=verdict (n+m) := by
  rw [seed,advanceLeft (installed m).1,(installed m).2,←List.append_assoc,
    ←List.append_assoc,right,rotate v u,List.append_assoc]
  simp only [List.append_assoc]
  change steps ⟨0,v++((rep left n)++(rep left m++rest))⟩ v.length=_
  rw [consumed,verdict,Action.rep.add]
  change pre _ ⟨0,stub⟩=_
  simp [pre,endWord,List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
