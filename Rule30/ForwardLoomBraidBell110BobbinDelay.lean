import Rule30.ForwardLoomBraidBell110BobbinReader

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

open Fifo (scan load compiled)
def younger (m : Nat) := List.replicate (5*m) false
def dead (m : Nat) := younger m ++ [false,false,false,true]
def liveTape (m : Nat) := younger m ++ [true,false,false,false]
def extent (m : Nat) : Int := 25*↑m+16

theorem skipped (m : Nat) : scan 0 (younger m)=⟨0,[]⟩ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [younger,Nat.mul_succ];exact ih

theorem status (m : Nat) : drains (dead m) ∧ ¬drains (liveTape m) := by
  rw [drains,drains,Fifo.halt,Fifo.halt,dead,liveTape,Fifo.scan.append,Fifo.scan.append,skipped]
  have good : Fifo.Depth.Open [0] := by
    refine ⟨List.cons_ne_nil _ _,?_⟩
    intro r g
    rw [List.mem_singleton] at g
    rw [g];decide
  exact ⟨⟨1,rfl⟩,fun ⟨k,h⟩ => Fifo.Depth.survives _ good k h⟩

theorem size (m : Nat) :
    (dead m).length=(liveTape m).length ∧
    (compiled (dead m)).length=(compiled (liveTape m)).length := by
  rw [compiled,compiled,Fifo.load.length,Fifo.load.length,Fifo.codeLength,Fifo.codeLength]
  simp [dead,liveTape]

theorem commonRecords (u v z : Word) (i : Nat) (l : i<5*u.length) :
    field (load (u++v)) ↑i=field (load (u++z)) ↑i := by
  induction u generalizing i with
  | nil => simp at l
  | cons b u ih =>
    rw [List.cons_append,List.cons_append]
    by_cases a : i<5
    · rw [read,read,load,load,List.flatMap_cons,List.flatMap_cons,
        List.append_assoc,List.append_assoc]
      have h : i<(Logic.bit b).length := by cases b <;> exact a
      simp only [List.append_assoc,List.getElem?_append_left h]
    rw [show i=5+(i-5) by omega,peel,peel]
    exact ih _ (by rw [List.length_cons] at l;omega)

theorem bodyWidth (m : Nat) : ((younger m).flatMap Fifo.chunk).length=5*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold younger at *
    rw [Nat.mul_succ]
    change (List.replicate (5*m) false |>.flatMap Fifo.chunk).length+5=_
    omega

theorem common (m : Nat) (i : Nat) (l : ↑i<extent m) :
    encoded (dead m) ↑i=encoded (liveTape m) ↑i := by
  let u := [false,false,false] ++ (younger m).flatMap Fifo.chunk
  let a := [false,false,false,true].flatMap Fifo.chunk ++ [false]
  let b := [true,false,false,false].flatMap Fifo.chunk ++ [false]
  have e : Fifo.code (dead m)=u++a := by
    simp [dead,Fifo.code,u,a,List.flatMap_append]
  have f : Fifo.code (liveTape m)=u++b := by
    simp [liveTape,Fifo.code,u,b,List.flatMap_append]
  have z : u.length=3+5*m := by unfold u;rw [List.length_append,bodyWidth];rfl
  rw [encoded,encoded,compiled,compiled,e,f]
  by_cases v : i<5*u.length
  · exact commonRecords u a b _ v
  have q : i=5*u.length := by unfold extent at l;omega
  rw [q]
  clear q v z l e f
  generalize u=w
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons,show 5*(w.length+1)=5+5*w.length by omega,
      List.cons_append,List.cons_append,peel,peel]
    exact ih

end Rule30.ForwardLoom.Bobbin.Port
