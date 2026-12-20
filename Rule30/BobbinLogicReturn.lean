import Rule30.BobbinLogicMemoryExamples

/-! An alternating program store for the original five-rule source.
At cursor zero the two banks exchange roles on every sweep. At cursor
one the currently active bank compiles to an arbitrary next FIFO,
including its cursor. No release time occurs in either bank. -/

namespace Rule30.ForwardLoom.Bobbin.Fifo.Return
open HiddenTile.Ivy.Fifo (Word)
open Exact (passes)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

def cell (b : Bool) : Tape := if b then
  [0,0,0,0,1,1,2,1,1,1,1,2,2,2,1,1,2,0,1,1,0,2,2,2,1,2,2,2,1,1,1,1,2,2,2,0,0,0,2,0]
  else
  [0,0,0,0,1,2,1,1,1,2,0,2,1,0,0,0,2,2,2,2,0,0,0,2,2,2,0,0,1,0,2,1,1,1,1,2,2,2,2,0]

def swap (u : Tape) := u.map (fun i => if i=1 then 2 else if i=2 then 1 else i)

def cue (b : Bool) : Digit := if b then 2 else 3

def Pair (a b u v : Tape) : Prop :=
  send 0 a=⟨0,b⟩ ∧ send 0 b=⟨0,a⟩ ∧
  passes 1 5 a u=true ∧ passes 1 5 b v=true

theorem short (b : Bool) : Pair (cell b) (swap (cell b)) [cue b] [] := by
  unfold Pair
  cases b <;> decide +kernel

theorem Pair.join {a b u v c d x y : Tape} (h : Pair a b u v) (g : Pair c d x y) :
    Pair (a++c) (b++d) (u++x) (v++y) := by
  refine ⟨?_,?_,Exact.passes.join h.2.2.1 g.2.2.1,Exact.passes.join h.2.2.2 g.2.2.2⟩
  · rw [send.append,h.1,show (⟨0,b⟩ : State).write=0 by rfl,g.1];rfl
  rw [send.append,h.2.1,show (⟨0,a⟩ : State).write=0 by rfl,g.2.1];rfl

theorem Pair.reverse {a b u v : Tape} (h : Pair a b u v) : Pair b a v u :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

def bank (b : Bool) (u : Word) := u.flatMap fun x => if b then swap (cell x) else cell x

theorem paired (u : Word) : Pair (bank false u) (bank true u) (middle u) [] := by
  induction u with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x u h => exact (short x).join h

def key (s : State) := steer 1 s.write s.ones
def header : Tape := [0,0,0,0,0]
def page (x y : State) (b : Bool) := header ++ bank b (key x) ++ bank (!b) (key y)

theorem pages (x y : State) :
    Pair (page x y false) (page x y true) (Exact.key 1 x) (Exact.key 1 y) := by
  have h : Pair header header [] [] := by unfold Pair;decide +kernel
  have a := (h.join (paired (key x))).join (paired (key y)).reverse
  rw [List.nil_append,List.append_nil,List.nil_append,List.nil_append] at a
  exact a

theorem hold (x y : State) (b : Bool) :
    send 0 (page x y b)=⟨0,page x y (!b)⟩ := by
  cases b
  · exact (pages x y).1
  exact (pages x y).2.1

theorem fire (x y : State) (b : Bool) :
    turns ⟨1,page x y b⟩ 6=if b then y else x := by
  have h : passes 1 5 (page x y b) (Exact.key 1 (if b then y else x))=true := by
    cases b
    · exact (pages x y).2.2.1
    exact (pages x y).2.2.2
  rw [turns,Exact.passes.turn h]
  exact Exact.unlock _ _

theorem round (x y : State) (b : Bool) (k : Nat) :
    turns ⟨0,page x y b⟩ (2*k)=⟨0,page x y b⟩ := by
  induction k with
  | zero => rfl
  | succ k h =>
    rw [Nat.mul_succ,turns.add,h,turns,turns,turns,turn,turn,hold]
    change send 0 (page x y (!b))=_
    rw [hold,Bool.not_not]

theorem waiting (x y : State) (b : Bool) (n : Nat) :
    turns ⟨0,page x y b⟩ n=⟨0,page x y (if n%2=0 then b else !b)⟩ := by
  rcases show n=2*(n/2) ∨ n=2*(n/2)+1 by omega with e|e
  · rw [if_pos (show n%2=0 by omega),e,round]
  rw [if_neg (show n%2≠0 by omega),e,turns,round]
  exact hold _ _ _

theorem live (x y : State) (b : Bool) : ¬drains ⟨0,page x y b⟩ := by
  rintro ⟨n,h⟩
  rw [waiting] at h
  contradiction

theorem length (x y : State) (b : Bool) :
    (page x y b).length=5+40*((key x).length+(key y).length) := by
  have l (q : Bool) (u : Word) : (bank q u).length=40*u.length := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      rw [bank,List.flatMap_cons,List.length_append,←bank,ih,List.length_cons]
      rw [show (if q then swap (cell a) else cell a).length=40 by cases a <;> cases q <;> rfl]
      omega
  rw [page,List.length_append,List.length_append,l,l,show header.length=5 by rfl]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return
