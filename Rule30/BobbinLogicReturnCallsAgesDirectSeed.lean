import Rule30.BobbinLogicReturnCallsAgesDirectMiddle
import Rule30.BobbinLogicReturnCallsAgesDirectResult

/-! Search the unframed normalized controller table via one finite
list of digits. Arbitrarily many redundant literal encodings can
correspond to the same seed. Every accepted seed is sound for
all binary source inputs, with no verification horizon. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 12000

def rebuild (p : CTS.Program) (j : Fin p.size) (z : Tape) : Tail.Direct.Plan p where
  active i e := encode ⟨middleAt (p:=p) j z i e,lastAt (p:=p) j z i e⟩
  moving i := encode (moving (p:=p) j z i)

def candidate (p : CTS.Program) (j : Fin p.size) (z : Tape) :=
  let d := rebuild p j z
  seed d j == z && check d

variable {p : CTS.Program} {d : Tail.Direct.Plan p} {j : Fin p.size} {z : Tape}

theorem rebuilt (h : Closed d) (ne : p.rules j≠[]) :
    Closed (rebuild p j (seed d j)) := by
  apply transport h
  · intro i e
    simp only [rebuild,middle_eq h ne,last_eq h ne]
    exact encodes (format ((h i).2 e))
  intro i
  simp only [rebuild,moving_eq h ne]
  exact encodes (format (h i).1)

theorem complete (h : Closed d) (ne : p.rules j≠[]) :
    candidate p j (seed d j)=true := by
  have t : seed (rebuild p j (seed d j)) j=seed d j := by
    change image (spell 3 (lastAt (p:=p) j (seed d j) j true))=_
    rw [image,spells,last_eq h ne]
    rfl
  rw [candidate,t,beq_self_eq_true,check,decide_eq_true (rebuilt h ne)]
  rfl

theorem sound (a : candidate p j z=true) : Closed (rebuild p j z) := by
  rw [candidate,Bool.and_eq_true] at a
  exact of_decide_eq_true a.2

theorem search (ne : p.rules j≠[]) :
    (∃d : Tail.Direct.Plan p,Closed d) ↔ ∃z,candidate p j z=true := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨_,complete h ne⟩
  rintro ⟨z,a⟩
  exact ⟨_,sound a⟩

theorem simulates (a : candidate p j z=true) (x : Word) :
    (∃t,line Bobbin.source (Tail.Direct.tape (rebuild p j z) x) t=[]) ↔ ∃t,line p x t=[] :=
  exhaustion _ (sound a) x

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
