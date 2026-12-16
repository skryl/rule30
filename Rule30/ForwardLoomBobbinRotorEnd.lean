import Rule30.ForwardLoomBobbinRotorSlots
import Rule30.ForwardLoomBobbinChainEnd

/-! Switching either X alone leaves an immortal queue. Switching
both gives the exact first exhaustion time. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Rotor
open HiddenTile.Ivy.Fifo (Word line tick)

def init (x y : Bool) := State.mk 0 (front++payload x y)

theorem init.eq (x y : Bool) : scan 0 (input x y)=init x y := (layout x y).2.2.1

theorem stable {s : State} (h : turns s 2=s) (a : s.ones≠[]) : ¬drains s := by
  have c (k : Nat) : turns s (2*k)=s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,turns.add,ih,h]
  have d (u : State) (e : u.ones=[]) (k : Nat) : (turns u k).ones=[] := by
    induction k with
    | zero => exact e
    | succ k ih => rw [turns,turn,ih,send.nil]
  rintro ⟨k,e⟩
  apply a
  rw [←c k,show 2*k=k+k by omega,turns.add]
  exact d _ e k

theorem left : ¬drains (init true false) := by
  rw [Depth.drop _ 22,←Chain.advance.eq]
  apply stable <;> decide +kernel

theorem right : ¬drains (init false true) :=
  Chain.eternal (n:=28) (by decide +kernel)

abbrev Snapshot := Nat × State

def width : Tape → Nat
  | [] => 0
  | d::ds => (if d=3 then 1 else 5)+width ds

theorem width.eq (ds : Tape) : width ds=(children ds).length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have a : (birth d).length=if d=3 then 1 else 5 := by decide +revert
    rw [width,ih,children,children,List.flatMap_cons,List.length_append,a]

def next (u : Snapshot) :=
  (u.1+width u.2.ones,Chain.fast u.2.write u.2.ones)

def run (u : Snapshot) : Nat → Snapshot
  | 0 => u
  | n+1 => run (next u) n

def Valid (u : Snapshot) :=
  phase u.1=u.2.write ∧ line source (input true true) u.1=children u.2.ones

theorem Valid.step {u : Snapshot} (h : Valid u) : Valid (next u) := by
  unfold Valid next
  dsimp only
  rw [width.eq,←h.2,Chain.fast.eq,send,←h.1,scan.write,produced,read,h.2]
  exact ⟨rfl,rfl⟩

theorem Valid.iterate {u : Snapshot} (h : Valid u) (n : Nat) : Valid (run u n) := by
  induction n generalizing u with
  | zero => exact h
  | succ n ih => exact ih h.step

def initial : Snapshot := (125,init true true)

theorem ready : Valid initial := by
  have a := sweep (x:=input true true) (y:=[]) (w:=input true true) (t:=0)
    (List.append_nil _).symm
  rw [Nat.zero_add,(layout true true).1,show phase 0=0 from rfl,init.eq,List.nil_append] at a
  exact ⟨rfl,a⟩

theorem finalState : run initial 93=(15193,⟨3,[3,3]⟩) := by
  decide +kernel

theorem last : line source (input true true) 15193=[false,false] := by
  have f := (ready.iterate 93).2
  rw [finalState] at f
  exact f

theorem exhaust (x y : Bool) (k : Nat) :
    line source (input x y) k=[] ↔ (x && y)=true ∧ 15195≤k := by
  cases x <;> cases y
  · rw [regular.1]
    exact iff_of_false (survives 0 _) (by simp)
  · refine iff_of_false (fun h=>right ?_) (by simp)
    rw [←init.eq,←halt];exact ⟨k,h⟩
  · refine iff_of_false (fun h=>left ?_) (by simp)
    rw [←init.eq,←halt];exact ⟨k,h⟩
  have f := last
  have a : line source (input true true) 15194=[false] := by rw [tick,f];rfl
  have b : line source (input true true) 15195=[] := by rw [tick,a];rfl
  simpa using Logic.first (input true true) (n:=15194) (by rw [a];simp) b k

end Rule30.ForwardLoom.Bobbin.Fifo.Rotor
