import Rule30.ForwardLoomBobbinDispatchDelivery
import Rule30.ForwardLoomBobbinExactResult

namespace Rule30.ForwardLoom.Bobbin.Dispatch
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Quad.Glider.Courier
open Cable
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue

/-! Every carried bit occurs as the phase of a real high command
in the unmodified Bobbin queue. Successive commands in this selected
subsequence are separated by five sweeps. -/
open Rule30.HiddenTile.Ivy.Fifo (table)

def control (g : Op) : Fifo.Action.Gate := fun w => g.eval (w.getLast?.getD false)
def tape (q : Bool) (ops : List Op) := Fifo.Exact.install Fifo.Exact.verdict [q] (ops.map control)
def state (q : Bool) (ops : List Op) := Fifo.Action.result [q] (ops.map control)
def date (q : Bool) (ops : List Op) :=
  Fifo.Exact.date Fifo.Exact.verdict [q] (ops.map control)

theorem length (q : Bool) (ops : List Op) : (state q ops).length=ops.length+1 := by
  simp [state,Fifo.Action.result,Fifo.Action.answers.length,Nat.add_comm]

theorem size (q r : Bool) (ops more : List Op) (h : ops.length=more.length) :
    (tape q ops).length=(tape r more).length :=
  Fifo.Exact.sameWidth _ _ _ _ _ rfl (by simp [h])

theorem shift (q : Bool) (g : Op) (gs : List Op) :
    state q (g::gs)=q::state (g.eval q) gs := by
  have h (v : Word) (p : Bool) (ops : List Op) :
      Fifo.Action.answers (v++[p]) (ops.map control)=Fifo.Action.answers [p] (ops.map control) := by
    induction ops generalizing v p with
    | nil => rfl
    | cons op more ih =>
      rw [List.map_cons,Fifo.Action.answers,Fifo.Action.answers]
      have a : control op (v++[p])=op.eval p := by simp [control]
      rw [a,show control op [p]=op.eval p from rfl,ih,ih [p]]
  rw [state,state,Fifo.Action.result,Fifo.Action.result,List.map_cons,Fifo.Action.answers,
    show control g [q]=g.eval q from rfl,h]
  rfl

theorem current (q : Bool) (pre ops : List Op) :
    (state q (pre++ops))[pre.length]'(by rw [length,List.length_append];omega)=result q pre := by
  induction pre generalizing q with
  | nil => rfl
  | cons g pre ih => simpa only [List.cons_append,shift,List.length_cons,List.getElem_cons_succ,
      Quad.Glider.Courier.result] using ih (g.eval q)

theorem endBit (q : Bool) (ops : List Op) :
    Fifo.Exact.outcome [q] (ops.map control)=result q ops := by
  have h : ∀v : Word,(v++state q ops).getLast?.getD false=result q ops := by
    induction ops generalizing q with
    | nil => intro v;change (v++[q]).getLast?.getD false=q;simp
    | cons g gs ih =>
      intro v
      rw [shift,show v++q::state (g.eval q) gs=v++[q]++state (g.eval q) gs by simp]
      exact ih (g.eval q) _
  exact h [false]

theorem drains (q : Bool) (ops : List Op) :
    (∃t,line source (tape q ops) t=[]) ↔ result q ops=true := by
  rw [tape,Fifo.Exact.decision,endBit]

theorem generated (q : Bool) (pre ops : List Op) :
    let w := tape q (pre++ops)
    let t := date q (pre++ops) pre.length
    Fifo.phase t=Fifo.Exact.phaseOf (result q pre) ∧
      ∃ys,line source w t=true::ys ∧
        line source w (t+1)=ys++Fifo.Exact.mark (result q pre) := by
  have h : pre.length<(state q (pre++ops)).length := by rw [length,List.length_append];omega
  have e := Fifo.Exact.generated Fifo.Exact.verdict [q] ((pre++ops).map control) _ h
  rw [←current q pre ops]
  exact e

theorem ordered (q : Bool) (ops : List Op) (i j : Nat) (a : i<j) (b : j≤ops.length) :
    date q ops i<date q ops j :=
  Fifo.Exact.increasing _ _ _ _ _ a
    (show j<(state q ops).length by rw [length];omega)

end Rule30.ForwardLoom.Bobbin.Dispatch
