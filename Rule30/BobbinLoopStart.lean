import Rule30.BobbinOrbitTape

/-!
An extra singleton is a branch on the last low of the most recent
Y at a P turn. The older prefix has arbitrary length. The controlled
appendant really enters the line before the five cells of P return.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
open Orbit (At Sends bank steady)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def tag (b : Bool) : Word := [false,false,true,false,b]
def extra (b : Bool) : Word := if b then [false] else []
def test (r : Nat) (b : Bool) := bank r (tag b++P)
def next (r : Nat) (b : Bool) := bank (r+1) (extra b++Z)
def input (r : Nat) (b : Bool) := zeros 4++test r b
def first (r : Nat) := 5*(r+2)
def cost (r : Nat) := 31*(r+1)+23

variable (r : Nat) (b : Bool) {x : Word} {t : Nat}

theorem begin : At (input r b) 4 4 (test r b) := by
  refine ⟨rfl,?_⟩
  rw [show 4=0+(zeros 4).length by rfl,Fifo.sweep (x:=zeros 4)
    (y:=test r b) (by rfl)]
  change _++[]=_
  exact List.append_nil _

theorem before (h : At x t 4 (test r b)) :
    At x (t+5*r+4) 3 (b::(P++copies Y (r+1))) := by
  have a := Orbit.turn r h
  have c := a.2
  rw [List.append_assoc,show tag b=[false,false,true,false]++[b] by rfl,
    List.append_assoc] at c
  have d := Fifo.sweep (x:=[false,false,true,false]) c
  rw [a.1] at d
  have l : phase (t+5*r+4)=3 := by
    have f : t%5=4 := congrArg Fin.val h.1
    apply Fin.ext
    change (t+5*r+4)%5=3
    omega
  rw [copies.back,←List.append_assoc]
  exact ⟨l,d⟩

theorem after (h : At x t 4 (test r b)) :
    At x (t+5*r+5) 4 (P++(copies Y (r+1)++extra b)) := by
  have a := before r b h
  have d := Fifo.sweep (x:=[b]) (y:=P++copies Y (r+1)) a.2
  rw [a.1,show t+5*r+4+[b].length=t+5*r+5 by rfl,List.append_assoc] at d
  have l : phase (t+5*r+5)=4 := by
    have f : t%5=4 := congrArg Fin.val h.1
    apply Fin.ext
    change (t+5*r+5)%5=4
    omega
  exact ⟨l,by cases b <;> exact d⟩

theorem read (h : At x t 4 (test r b)) :
    At x (t+first r) 4 (next r b) := by
  have a := after r b h
  have d := Fifo.sweep (x:=P) a.2
  rw [a.1,show t+5*r+5+P.length=t+first r by unfold P first;simp;omega,
    List.append_assoc] at d
  have l : phase (t+first r)=4 := by
    have f : t%5=4 := congrArg Fin.val h.1
    apply Fin.ext
    change (t+first r)%5=4
    unfold first;omega
  exact ⟨l,d⟩

end Rule30.ForwardLoom.Bobbin.Loop
