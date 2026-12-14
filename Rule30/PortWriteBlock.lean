import Rule30.PortWrite

/-!
Each instruction has an arbitrary size, wait, and last tick gate.
The left input depends on the instructions alone. The entire old
memory goes to a suffix transformed independently of the new word.
-/
namespace Rule30.PortWrite
open Carrier
open Commands (Op act)

def move (x : Row) (t s : Nat) : Row := fun i => run x t (i-s)

structure Card where
  word : List Bool
  wait : Nat
  gate : Op
deriving Repr

namespace Card

variable (c : Card)

def width := c.word.length+1
def duration := c.wait+1

def target (z : Row) : Row := fun i =>
  if i ≤ -(c.width:Int) then z (i+c.width)
  else c.word[(i+c.word.length).toNat]?.getD false

def setup (z : Row) : Row := prepare (past c.gate (c.target z)) c.wait

def sample (v : Bits) := advanceBy v c.wait
def bit (v : Bits) := act c.gate (c.sample v 0)
def store (v : Bits) := after c.gate.2 (c.sample v)
def update (v : Bits) : Bits := fun i =>
  if i<c.word.length then c.word[i]?.getD false
  else if i=c.word.length then c.bit v
  else c.store v (i-c.width)

variable {c} {x z : Row}

theorem launches (h : Agree 0 x (c.setup z)) :
    Agree 0 (run x c.wait) (past c.gate (c.target z)) ∧
    read (run x c.wait)=c.sample (read x) :=
  stages c.wait h

theorem fire (h : Agree 0 x (c.setup z)) :
    run x c.wait (-1)=c.gate.1 ∧ run x c.wait 0=c.gate.2 ∧
    run x c.wait 1=c.sample (read x) 0 ∧ run x c.duration 0=c.bit (read x) := by
  obtain ⟨l,r⟩ := launches h
  obtain ⟨a,b⟩ := base l
  exact ⟨a,b, congrFun r 0, (centre l).trans (congrArg (fun f => act c.gate (f 0)) r)⟩


theorem rest (h : Agree 0 x (c.setup z)) :
    Agree 0 (move x c.duration c.width) z := by
  intro i hi
  have hw : 0<c.width := Nat.succ_pos _
  have a := below (launches h).1 (i-c.width) (by omega)
  rw [target,if_pos (by omega),Int.sub_add_cancel] at a
  exact a

theorem fresh (h : Agree 0 x (c.setup z)) (i : Nat) (hi : i<c.word.length) :
    read (move x c.duration c.width) i=c.word[i] := by
  have hw : c.width = c.word.length+1 := rfl
  have a := below (launches h).1 (i+1-(c.width:Int)) (by omega)
  rw [target,if_neg (by omega),
    show ((i:Int)+1-c.width+c.word.length).toNat=i by omega,
    List.getElem?_eq_getElem hi] at a
  exact a

theorem high (h : Agree 0 x (c.setup z)) :
    read (run x c.duration)=c.store (read x) := by
  obtain ⟨a,b⟩ := launches h
  rw [duration,run,next_read a,b,store]

theorem record (h : Agree 0 x (c.setup z)) :
    read (move x c.duration c.width)=c.update (read x) := by
  have hw : c.width = c.word.length+1 := rfl
  funext i
  rw [update]
  by_cases l : i<c.word.length
  · rw [if_pos l,List.getElem?_eq_getElem l,fresh h i l]
    rfl
  rw [if_neg l]
  by_cases e : i=c.word.length
  · rw [if_pos e,read,move,show (i:Int)+1-c.width=0 by omega]
    exact (fire h).2.2.2
  rw [if_neg e,← high h,read,move,read,show (i:Int)+1-c.width=↑(i-c.width:Nat)+1 by omega]

theorem suffix_eq (v : Bits) (c : Card) :
    suffix (c.update v) c.width=c.store v := by
  have hw : c.width = c.word.length+1 := rfl
  funext i
  rw [suffix,update,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

end Card
end Rule30.PortWrite
