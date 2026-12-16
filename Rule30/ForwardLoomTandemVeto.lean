import Rule30.ForwardLoomTandemReport

/-! Two independent one-cell vetoes just before the conjunction,
and an earlier one-cell change to the generated write. No edit is
used in the ordinary run. -/
namespace Rule30.ForwardLoom.Tandem
open Seam

def atWrite (b : Bool) (w : Word) := Recall.reverseAt (run (input b true w) 405) 1
def atLeft (w : Word) := Recall.reverseAt (run (input true true w) 525) 0
def atRight (w : Word) := Recall.reverseAt (run (input true true w) 525) 1

theorem earlier (b : Bool) (w : Word) :
    Recall.Travel (atWrite b w) 121 (result (revised b) w) := by
  rw [atWrite,edit]
  exact (triggered b w).join (respond _ _)

theorem leftControl (w : Word) : atLeft w=rowB .cutLeft w := by
  rw [atLeft,(incomingB _ _ _).eq,rowB,Recall.change,rowB,
    show trial true true=Trial.both from rfl,inputs,inputs]
  simp only [reduceCtorEq,if_false,if_true]
  have h : join .both=join .cutLeft := by
    unfold join arrive away written older
    simp only [Trial.early,Trial.leftIn,Trial.rightIn]
  rw [h]

theorem rightControl (w : Word) : atRight w=rowB .cutRight w := by
  rw [atRight,(incomingB _ _ _).eq,rowB,Recall.change,rowB,
    show trial true true=Trial.both from rfl,inputs,inputs]
  simp only [reduceCtorEq,if_false,if_true]
  have h : join .both=join .cutRight := by
    unfold join arrive away written older
    simp only [Trial.early,Trial.leftIn,Trial.rightIn]
  rw [h]

theorem both (w : Word) :
    (doubleLow (atLeft w) ↔ Halts CTS.next marked (source false true w)) ∧
    (doubleLow (atRight w) ↔ Halts CTS.next marked (source true false w)) := by
  rw [leftControl,rightControl,runIff (respond .cutLeft w),runIff (respond .cutRight w)]
  exact ⟨(conditional .cutLeft w).symm,(conditional .cutRight w).symm⟩

theorem reversed (b : Bool) (w : Word) :
    doubleLow (atWrite b w) ↔ Halts CTS.next marked (source (!b) true w) := by
  rw [runIff (earlier b w),←conditional]
  cases b <;> rfl

end Rule30.ForwardLoom.Tandem
