import Rule30.BobbinLogicReturnChannelFive

/-! Exact synthesis on the first two coordinates. A single fixed
word performs an arbitrary conditional second-coordinate translation
and an independent first-coordinate translation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
open Action (act rep)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def card (d : Digit) := rep [0] d.val++[3]
def select (f : Digit → Digit) :=
  card (f 3)++card (f 2)++card (f 1)++card (f 0)++card (f 4)
def program (d : Digit) (f : Digit → Digit) := select f++rep [3] d.val

theorem advanceCard (p q d : Digit) :
    act (card d) [p,q]=[p+1,if p=3 then q+d else q] := by
  decide +revert +kernel

theorem selectOK (f : Digit → Digit) (p q : Digit) :
    act (select f) [p,q]=[p,q+f p] := by
  simp only [select,Action.append,advanceCard]
  rcases (show ∀i : Digit,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by decide) p with
    rfl|rfl|rfl|rfl|rfl <;> rfl

theorem shiftOK (p q d : Digit) :
    act (rep [3] d.val) [p,q]=[p+d,q] := by decide +revert +kernel

theorem realized (d : Digit) (f : Digit → Digit) (p q : Digit) :
    act (program d f) [p,q]=[p+d,q+f p] := by
  rw [program,Action.append,selectOK,shiftOK]

theorem complete (w : Tape) :
    ∃d f,∀p q,act w [p,q]=act (program d f) [p,q] := by
  refine ⟨shift w,fun p => shift (send p w).ones,fun p q => ?_⟩
  rw [realized,head,head]
  rfl

theorem size (d : Digit) (f : Digit → Digit) : (program d f).length≤29 := by
  have c : ∀i,(card i).length≤5 := by decide
  have t : (rep [3] d.val).length≤4 := by decide +revert
  simp only [program,select,List.length_append]
  have := c (f 0)
  have := c (f 1)
  have := c (f 2)
  have := c (f 3)
  have := c (f 4)
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
