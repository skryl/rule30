import Rule30.ForwardLoomBobbinReturn
import Rule30.CompassQueueLampMark

/-! On the standard moving Queue, a single physical bit of each generated record determines the next real write. The observer still authenticates command openings. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
open Depth (lift liftOne digits blocks)
set_option maxHeartbeats 1400000

open Rotor.Front.Pair.Compass
open Ruler (frame)

/-- The command number and the moving reader's opening date determine
one physical sample. No tape or candidate answer enters either offset. -/
def moment (k s : Nat) := s+Logic.q.P*Queue.skip (3*k) false
def sample (w : Word) (k s : Nat) :=
  run (Logic.seed w) (moment k s) (Logic.q.tap (3*k+1)+↑(moment k s))

theorem sampled {w : Word} {k s : Nat} (h : Logic.Visit w k s) :
    sample w k s=true ↔ (line source w k).head?=some true := by
  change frame (Logic.seed w) (s+Logic.q.P*Queue.skip (3*k) false) (Logic.q.tap (3*k+1))=true ↔ _
  rw [Ruler.add,Logic.row h,Queue.Panel.deck,←Queue.Panel.after,
    Queue.Panel.clock,Queue.Lamp.head]

theorem bit {w tail : Word} {k s : Nat} {b : Bool} (h : Logic.Visit w k s)
    (e : line source w k=b::tail) : sample w k s=b := by
  rw [Bool.eq_iff_iff,sampled h,e]
  simp

theorem writtenBy {w tail : Word} {k : Nat} {b : Bool} (e : line source w k=b::tail) :
    ∃s≥k,Logic.Visit w k s ∧ sample w k s=b ∧
      line source w (k+1)=tail++(if sample w k s then table source k else []) := by
  obtain ⟨s,l,h⟩ := Logic.real (w:=w) (k:=k) (by rw [e];simp)
  refine ⟨s,l,h,bit h e,?_⟩
  rw [bit h e,tick,e]
  cases b <;> simp [takeOne]

def out (a : Word) := children (digits a)
def date (u : Word) (d : Nat) := stamp (input u (d+1)) (d+1)

theorem starts (u : Word) (d : Nat) : phase (date u d)=0 := by
  have e := phaseZero u 0 (d+1)
  rw [Nat.zero_add] at e
  exact e

theorem atRecord (a v : Word) (d : Nat) :
    let w := input (a++v) (d+1)
    let k := date (a++v) d+(tape a).length
    line source w k=tape v++out a ∧ phase k=0 := by
  dsimp only
  have t := terminal (a++v) d
  change line source _ (date (a++v) d)=tape (a++v) at t
  rw [tape_append] at t
  constructor
  · rw [sweep t,starts,tape_read,out]
  rw [←scan.write,starts,tape_read]

theorem data (a v : Word) (d : Nat) (b : Bool) :
    let w := input (a++b::v) (d+1)
    let k := date (a++b::v) d+(tape a).length
    let tail := (token b).tail++tape v++out a
    ∃s≥k,Logic.Visit w k s ∧ sample w k s=(!b) ∧
      line source w (k+1)=tail++(if sample w k s then P else []) := by
  dsimp only
  have e := (atRecord a (b::v) d).1
  have p := (atRecord a (b::v) d).2
  have h (q : Word) : tape (b::v)++q=(!b)::((token b).tail++tape v++q) := by
    rw [tape,List.flatMap_cons]
    cases b <;> rfl
  rw [h] at e
  obtain ⟨s,l,j,u,r⟩ := writtenBy e
  have z (k : Nat) (v : phase k=0) : table source k=P := by
    change birth (phase k)=P
    rw [v];rfl
  rw [z _ p] at r
  exact ⟨s,l,j,u,r⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return
