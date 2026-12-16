import Rule30.ForwardLoomRejoinIssue

/-! One cell of the distant archive controls the resumed writer
for every continuation. The two interventions exchange which tag
source is reported, including the date of its first mark. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam

def edited (b : Bool) (w : Word) := Recall.reverseAt (run (input b w) 1468) 84

variable {b : Bool} {w : Word} {i : Nat}

theorem swapYes (h : verdict (!b) w=some i) :
    firstGap (edited b w) (290+date i) ∧ flag (run (edited b w) (290+date i))=[true,true] := by
  have p := later (b:=b) (flip:=true) (by simpa using h : verdict (b ^^ true) w=some i)
  rw [edited,reverse]
  refine ⟨(arrive _ _ _).loud p.2.1,?_⟩
  rw [run_add,(arrive _ _ _).eq]
  exact p.1.2

theorem swapNo (h : verdict (!b) w=none) : ¬doubleLow (edited b w) := by
  have p := never (b:=b) (flip:=true) (by simpa using h : verdict (b ^^ true) w=none)
  rw [edited,reverse]
  exact (arrive _ _ _).quiet p.1

theorem opposite (b : Bool) (w : Word) :
    Halts CTS.next marked (source (!b) w) ↔ doubleLow (edited b w) := by
  rw [mark]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨_,(swapYes e).1.1⟩
  intro g
  cases e : verdict (!b) w with
  | none => exact False.elim (swapNo e g)
  | some i => exact ⟨i,rfl⟩

end Rule30.ForwardLoom.Rejoin
