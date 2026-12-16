import Rule30.ForwardLoomBobbinCircuit
import Rule30.ForwardLoomBobbinLogicResult

namespace Rule30.ForwardLoom.Bobbin.Fifo.Action

open HiddenTile.Ivy.Fifo (Word line tick table takeOne)
open Rotor.Front.Pair.Compass
open Logic (Visit q)
variable {w : Word} {k s t : Nat}

/-- Sample the moving ray one short pop delay after a genuine opening. -/
def sampleTime (k s : Nat) := s+q.P*2^(3*k)
def rawSample (x : Row) (k s : Nat) :=
  run x (sampleTime k s) (q.tap (3*k+1)+↑(sampleTime k s))

theorem sense (j : Nat) (b : Bool) (u : Word) :
    q.after (q.deck j (b::u)) (2^j) (q.tap (j+1))=(!b) := by
  rw [Queue.Panel.deck,q.clock]
  cases b
  · rw [Queue.pause,q.active]
    simp
  rw [show Queue.launch j (true::u)+2^j=2^(j+1)*(2*(2+2*Queue.body u)) by
        rw [Queue.formula,Queue.body,←Nat.mul_succ,Nat.pow_succ,Nat.mul_assoc]
        congr 1
        simp [Bool.toNat];omega,q.active]
  simp

theorem rawHead {b : Bool} {v : Word} (h : Visit w k s)
    (g : line source w k=b::v) : rawSample (Logic.seed w) k s=(!b) := by
  change Ruler.frame (Logic.seed w) (s+q.P*2^(3*k)) (q.tap (3*k+1))=_
  rw [Ruler.add,Logic.row h,g]
  exact sense _ b v

/-- The generated P or Y survives the entire older part of the queue.
Its first bit is the complement of the result. -/
def returnAt (u : Word) (gs : List Gate) (i : Nat) := stamp (board u gs) (slot i+2)

theorem nextHead (u : Word) (gs : List Gate) (i : Nat) (l : i<(result u gs).length) :
    ∃v,line source (board u gs) (returnAt u gs i)=write (result u gs)[i]++v := by
  obtain ⟨ys,h,g⟩ := (sourceCommand u gs i l).2
  have e : returnAt u gs i=reportTime u gs i+1+ys.length := by
    rw [returnAt,stamp]
    change reportTime u gs i+(line source (board u gs) (reportTime u gs i)).length=_
    rw [h,List.length_cons];omega
  rw [e]
  exact ⟨_,sweep g⟩

theorem returns (u : Word) (gs : List Gate) (i : Nat) (l : i<(result u gs).length) :
    let w := board u gs
    let k := returnAt u gs i
    (∃ s≥k,Visit w k s) ∧
      ∀ s,Visit w k s → rawSample (Logic.seed w) k s=(result u gs)[i] := by
  obtain ⟨v,h⟩ := nextHead u gs i l
  dsimp only
  refine ⟨Logic.real (by rw [h];cases (result u gs)[i] <;> exact List.cons_ne_nil _ _),?_⟩
  intro s a
  cases e : (result u gs)[i] <;> rw [e] at h
  · exact rawHead (b:=true) (v:=false::false::false::false::v) a h
  exact rawHead (b:=false) (v:=false::true::false::false::v) a h

end Rule30.ForwardLoom.Bobbin.Fifo.Action
