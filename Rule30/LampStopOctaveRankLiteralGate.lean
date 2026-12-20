import Rule30.LampStopOctaveRankClock

/-!
A local gate with literal operands. The fourth cell is one.
It shields the two right operands through one tick, so the same
gate can consume the first result immediately. No continuation
on either side has been specified.
-/
namespace Rule30.LampStop.Octave.Rank.Literal
open Ruler (frame)
open HiddenTile.Relay (put)

def op (w d f : Bool) := w ^^ (d || f)
def Triple (x : Row) (j : Int) (w d f : Bool) :=
  x j=w ∧ x (j+1)=d ∧ x (j+2)=f
def Gate (x : Row) (j : Int) (w d f : Bool) :=
  Triple x j w d f ∧ x (j+3)=true
def load (x : Row) (j : Int) (w d f : Bool) :=
  put (put (put x j w) (j+1) d) (j+2) f

variable {x : Row} {j : Int} {w d f : Bool}

theorem Triple.step (h : Triple x j w d f) : frame x 1 j=op w d f := by
  rw [show 1=0+1 from rfl,HiddenTile.advance,Ruler.origin,h.1,h.2.1,h.2.2]
  rfl

theorem Gate.next (h : Gate x j w d f) :
    Triple (frame x 1) j (op w d f) (!d) (!f) := by
  refine ⟨h.1.step,?_,?_⟩
  · rw [show 1=0+1 from rfl,HiddenTile.advance,Ruler.origin,
      show j+1+1=j+2 by omega,show j+1+2=j+3 by omega,h.1.2.1,h.1.2.2,h.2]
    simp [localRule]
  rw [show 1=0+1 from rfl,HiddenTile.advance,Ruler.origin,show j+2+1=j+3 by omega,
    h.1.2.2,h.2]
  simp [localRule]

theorem Gate.twice (h : Gate x j w d f) :
    frame x 2 j=(!(w ^^ d ^^ f)) := by
  rw [show 2=1+1 from rfl,Ruler.add,h.next.step]
  cases w <;> cases d <;> cases f <;> rfl

theorem Gate.replace (h : Gate x j w d f) (r s t : Bool) :
    Gate (load x j r s t) j r s t := by
  unfold Gate Triple load
  simp only [put,h.2,if_true,if_neg (by omega : j≠j+1),if_neg (by omega : j≠j+2),
    if_neg (by omega : j+1≠j+2),if_neg (by omega : j+3≠j),if_neg (by omega : j+3≠j+1),
    if_neg (by omega : j+3≠j+2),and_self]

theorem Gate.edits (h : Gate x j w d f) (r s t : Bool) :
    let y := load x j r s t
    Triple (frame y 1) j (op r s t) (!s) (!t) ∧ frame y 2 j=(!(r ^^ s ^^ t)) :=
  ⟨(h.replace r s t).next,(h.replace r s t).twice⟩

end Rule30.LampStop.Octave.Rank.Literal
