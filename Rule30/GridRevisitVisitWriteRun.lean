import Rule30.GridRevisitVisitWriteCell

/-!
One forward Rule 30 evolution. The start is after exactly i clock
periods. The end is 324 ticks later, independently of the opcode.
The physical result is specified relative to the actual six cells at
the start, with no restriction on the data behind them.
-/
namespace Rule30.Grid.Revisit.Visit.Write
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
open Command (Opcode)
variable {s : Tape} {u : Opcode}

def start (i : Nat) := 12*i
def finish (i : Nat) := 12*i+324

theorem views (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape (plate u) s) :
    drop (steps x (start i)) (n+428)=fillTrace (stack i) s ∧
    drop (steps x (finish i)) (n+428)=applyTo u (fillTrace (stack i) s) := by
  have t : drop (steps x (12*i)) n=
      prefixTape (plate u) (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,d]
    exact shiftStock _ _ _
  have e := endStock (w:=plate u) t
  obtain ⟨g,p⟩ := packet (route u) hn h.mark t
  have a := (constants u).1
  rw [a] at g p e
  have v := p.future
  refine ⟨e,?_⟩
  rw [finish,steps_add,←(constants u).2,steps_add,Repeat.before,v,
    Repeat.before,show trace _ _ _=stack (count u) from g,e]
  rfl

theorem operation (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape (plate u) s) (p : Stores s (phase 0 a) false) :
    let y := steps x (start i)
    let z := steps x (finish i)
    (∀k<5,z (n+428+k)=y (n+428+k)) ∧
      z (n+433)= (y (n+433) ^^ u.val.testBit ((a+i)%4)) := by
  obtain ⟨g,v⟩ := views hn h d
  have w := effect (transfer p i) u
  rw [←v,←g] at w
  exact w

theorem write (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape (plate u) s) (p : Stores s (phase 0 a) false) :
    let v := steps x (start i) (n+433)
    Data (drop (steps x (finish i)) (n+428)) (a+i) (evaluate u (a+i) v) := by
  obtain ⟨g,v⟩ := views hn h d
  rw [v]
  exact cell ⟨transfer p i,(congrFun g 5).symm⟩ _

end Rule30.Grid.Revisit.Visit.Write
