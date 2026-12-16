import Rule30.PentaPrintRibbon

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

def mark (b : Bool) : Word := if b then [true,true,false] else [false,true,true]
def tags (r : Digit) := (Binary.block r).flatMap mark
def tagLine (x : Row) (j : Nat) := stepBy x (3*j) (-1)

theorem markLength (b : Bool) : (mark b).length=3 := by cases b <;> rfl
theorem markValue (b : Bool) (s : Digit) : eval (mark b) s=s+3 := by decide +revert +kernel

theorem tagLength (r : Digit) : (tags r).length=15 := by
  simp [tags,Binary.block,markLength]

theorem tagValue (r s : Digit) : eval (tags r) s=s := by
  simp only [tags,Binary.block,List.flatMap_cons,List.flatMap_nil,compose,eval,markValue]
  exact (show ∀q : Digit,q+3+3+3+3+3=q by decide) s

theorem markOut (h : Live x (mark b ++ v) y s) : x (-1)=b := by
  cases b
  · exact Rule30.Two.Feedback.Five.Live.command (b:=false) (w:=[true,true]++v) h
  exact Rule30.Two.Feedback.Five.Live.command (b:=true) (w:=[true,false]++v) h

theorem index (h : Live x (w.flatMap mark ++ v) y s) (j : Nat) (l : j<w.length) :
    tagLine x j=w[j] := by
  induction w generalizing x s j with
  | nil => simp at l
  | cons b w ih =>
    rw [List.flatMap_cons,List.append_assoc] at h
    cases j with
    | zero =>
      rw [tagLine,Nat.mul_zero,initial,markOut h,List.getElem_cons_zero]
    | succ j =>
      have e := h.execute
      rw [markLength] at e
      rw [tagLine,Nat.mul_succ,Nat.add_comm,split,List.getElem_cons_succ]
      exact ih e j (by simpa using l)


end Rule30.Penta.Print
