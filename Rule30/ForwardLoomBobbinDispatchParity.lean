import Rule30.ForwardLoomBobbinDispatchEdit

namespace Rule30.ForwardLoom.Bobbin.Dispatch
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Quad.Glider.Courier
open Cable
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue

/-! Every generated write in a parity stream is indispensable.
An edit of just that write reverses the final detector on the same
installation for every later instruction count. -/

def xorWith (v : Bool) : Op := ⟨false,false,v⟩
def parity : Word → Bool
  | [] => false
  | b::w => b ^^ parity w

theorem evaluate (q : Bool) (w : Word) : result q (w.map xorWith)=(q ^^ parity w) := by
  induction w generalizing q with
  | nil => rw [List.map_nil,Quad.Glider.Courier.result,parity,Bool.xor_false]
  | cons a w ih =>
    rw [List.map_cons,Quad.Glider.Courier.result,ih,parity]
    unfold Op.eval xorWith
    cases q <;> cases a <;> cases parity w <;> rfl

theorem answers (w : Word) :
    let ops := w.map xorWith
    let x := board false ops
    (reports x ↔ parity w=true) ∧ (reports x ↔ ∃t,line source (tape false ops) t=[]) := by
  dsimp only
  exact ⟨by rw [decision,drains,evaluate,Bool.false_xor],decision _ _⟩

def flip (q : Bool) (pre : List Op) (g : Op) (gs : List Op) :=
  let u := pre++g::gs
  let x := board q u
  let i := 33*pre.length
  let j := endpoint (start u.length) pre.length
  splice x i j (!(run x (i+32) (writing u.length pre.length)))

theorem changed (q : Bool) (pre : List Op) (d : Bool) (w : Word) :
    let gs := w.map xorWith
    let u := pre++xorWith d::gs
    (∃s,Flare.lit (flip q pre (xorWith d) gs s)) ↔ ¬reports (board q u) := by
  let g := xorWith d
  let gs := w.map xorWith
  let u := pre++g::gs
  let x := board q u
  have a := atPrefix q pre (g::gs)
  have e := (gates q pre g gs).2.2.2.1
  have h := a.edit (!(run x (33*pre.length+32) (writing u.length pre.length)))
  have f : reports x ↔ result q u=true := (decision q u).trans (drains q u)
  have r : result q u=result (g.eval (result q pre)) gs := by
    have k := a.correct
    exact (timed q u).correct.2.symm.trans k.2
  change _ ↔ ¬reports x
  refine Iff.trans h ?_
  rw [f,r]
  change run x (33*pre.length+32) (writing u.length pre.length)=
    (g.data ^^ read x u.length pre.length) at e
  rw [e]
  have c : read x u.length pre.length=result q pre := carried q pre _
  rw [c]
  unfold gs
  rw [evaluate,evaluate]
  unfold g xorWith Op.eval
  cases d <;> cases parity w <;> cases result q pre <;> decide

end Rule30.ForwardLoom.Bobbin.Dispatch
