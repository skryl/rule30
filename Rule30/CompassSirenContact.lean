import Rule30.CompassSirenVisit

/-!
At the first marked read, the actual program entry on Queue
selects the flag appendant. Following the pop and extension
changes a specific lower tap and preserves every ray above it.
Both ones of the new delimiter are already readable on this row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Plan (Target)
open CTS (Program initial)
open Ruler (frame)

def Record (q : Queue.Panel) (j : Nat) (u : Word) (x y : Row) :=
  let r := q.tap (Queue.limit j u+2)
  y r=(!x r) ∧ (∀ i>r, y i=x i) ∧
    changed q y j (u++[false]) 1=true ∧
    changed q y j (u++[false,true]) 1=true

def Write (a : Program) (x : Row) (j : Nat) (u : Word) (n : Nat) :=
  let d := (Queue.data a).length
  let q := Queue.panel a
  let y := q.after x (Queue.skip j true)
  let z := q.after x n
  x=Queue.install a j (true::u) ∧
    Queue.read a.size d x j=Queue.signals flag ∧
    Queue.Event a.size d x false n ∧
    q.Pop x j (some true) (Queue.skip j true) ∧
    y=q.deck (j+3) u ∧
    z=q.deck (j+3) (u++flag) ∧
    Record q (j+3) u y z ∧
    Stored q z

theorem append (a : Program) (j : Nat) (u : Word)
    (g : a.rules (Queue.phase a j)=flag) :
    Write a (Queue.install a j (true::u)) j u (Queue.cost a j true u) := by
  let q := Queue.panel a
  have out : Queue.production a j true=flag := g
  refine ⟨rfl,by rw [(Queue.hardware ..).2,g],(Queue.step ..).mpr ⟨rfl,rfl⟩,
    q.one j u,q.advance j true u,?_,?_,?_⟩
  · rw [Queue.result,out];rfl
  · rw [Queue.result,out]
    change Record q _ _ (q.after (q.deck _ _) _) _
    rw [q.advance]
    exact flagTap ..
  rw [Queue.result,out,Queue.install,content]
  simpa using beacon u []

variable (p : Target) (w : Word)

theorem actual (i : Nat) (h : First p (initial p.prog w) i) :
    let a := (target p).prog
    ∃ t j v n, Visit a (input p w) (4*i) t ∧
      Write a (frame (input p w) t) j (false::false::false::encode v) n ∧
      Visit a (input p w) (4*i+1) (t+(Queue.panel a).P*n) := by
  obtain ⟨v,_,e,f,_,_⟩ := generated p w i h
  have live : (after (start p w) (4*i)).tape≠[] := by
    rw [e];exact List.cons_ne_nil _ _
  obtain ⟨t,g⟩ := complete (ready p w) live
  obtain ⟨j,b,z⟩ := (sound (ready p w) g).2
  rw [e] at b z
  let a := (target p).prog
  let u := false::false::false::encode v
  have entry : a.rules (Queue.phase a j)=flag := by
    rw [←b]
    exact f
  have row : frame (input p w) t=Queue.install a j (true::u) := z
  have r := append a j u entry
  rw [←row] at r
  have y := lastStep (ready p w) g r.2.2.1
  rw [Queue.ticks,row,(Queue.hardware ..).1] at y
  exact ⟨t,j,v,_,g,r,y⟩

theorem recordRetained (j : Nat) (u : Word) (k : Nat) (a : j+3≤k)
    (b : k<Queue.limit j (true::u)) :
    (Gray.state (Queue.rank (j+3) (u++flag))).record k=
      (Gray.state (Queue.rank j (true::u))).record k :=
  Queue.survives _ _ _ _ _ a b

end Rule30.Rotor.Front.Pair.Compass.Siren
