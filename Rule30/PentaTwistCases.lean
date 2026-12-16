import Rule30.PentaLeverSource

/-! Four possible phase lists, according to the two raw inputs and
a freely set digit in the generated tape. The distinction reduces
to a comparison in two cases and a residue in the other two. -/
namespace Rule30.Penta.Slant.Twist
open HiddenTile.Ivy.Fifo (Word)
open Lever (thirds turned Odd reverseFirst third)
set_option Elab.async false

theorem evenMove (x : Bool) (a b : Nat) :
    Flow false (runs x (2*a) (2*b)) (phase (a+b)) (runs x a b) := by
  have h := move x (2*a) (2*b)
  rw [show phase (2*a+2*b)=false by simp [phase],
    show first x (2*a) (2*b)=x by simp [first,phase],
    show left x (2*a)=a by cases x <;> simp [left,kept] <;> omega,
    show right x (2*a) (2*b)=b by cases x <;> simp [right,kept,opposite,phase] <;> omega] at h
  exact h

theorem oddMove (x : Bool) (a b : Nat) :
    Flow true (runs x (2*a) (2*b)) (!phase (a+b)) (runs (!x) a b) := by
  have h := turned x (2*a) (2*b)
  rw [show (!phase (2*a+2*b))=true by simp [phase],
    show reverseFirst x (2*a) (2*b)=(!x) by simp [reverseFirst,phase],
    show left x (2*a)=a by cases x <;> simp [left,kept] <;> omega,
    show right x (2*a) (2*b)=b by cases x <;> simp [right,kept,opposite,phase] <;> omega] at h
  exact h

variable {w : Word} {k a b : Nat}

theorem enabled (h : Present w k true
    ([false,true,true]++runs true (2*a) (2*b))) :
    drains w ↔ ¬band true (a+1) b := by
  have p : Flow true [false,true,true] true [true] :=
    (Flow.low true).join ((Flow.high true).join (Flow.high false))
  have z := h.next (p.join (oddMove true a b))
  rw [show (!phase (a+b))=phase (a+1+b) by rw [show a+1+b=a+b+1 by omega,later],
    show [true]++runs (!true) a b=runs true (a+1) b by simp [runs,alt,opposite,later]] at z
  exact criterion (show Seen w true (a+1) b from ⟨_,z⟩)

theorem blocked (h : Present w k false
    ([true,false,false]++runs false (2*a) (2*b))) :
    drains w ↔ ¬third true a b := by
  have p : Flow false [true,false,false] true [true,true] :=
    (Flow.high false).join ((Flow.low true).join (Flow.low true))
  have z := h.next (p.join (oddMove false a b))
  have f : Flow (!phase (a+b)) [true,true] (!phase (a+b)) [] := by
    cases phase (a+b) <;> exact (Flow.high _).join (Flow.high _)
  have r := z.next (f.join (turned true a b))
  rw [←Lever.preserved]
  exact thirds _ _ _ _ ⟨_,r⟩

theorem deleted (h : Present w k true
    ([false,true]++runs true (2*a) (2*b))) :
    drains w ↔ ¬third true a b := by
  have p : Flow true [false,true] false [true] := (Flow.low true).join (Flow.high true)
  have z := h.next (p.join (evenMove true a b))
  have r := z.next ((Flow.high _).join (turned true a b))
  rw [←Lever.preserved]
  exact thirds _ _ _ _ ⟨_,r⟩

theorem inserted (h : Present w k false
    ([true,false,true,false]++runs false (2*(2*a)) (2*(2*b)))) :
    drains w ↔ ¬band true a b := by
  have p : Flow false [true,false,true,false] false [true,false] :=
    ((Flow.high false).join (Flow.low true)).join ((Flow.high true).join (Flow.low false))
  have z := h.next (p.join (evenMove false (2*a) (2*b)))
  rw [show phase (2*a+2*b)=false by simp [phase]] at z
  have s := z.next (((Flow.high false).join (Flow.low true)).join (oddMove false a b))
  have r := s.next ((Flow.high _).join (show Flow (!(!phase (a+b))) (runs true a b)
      (phase (left true a+right true a b)) (runs (first true a b) (left true a) (right true a b))
    by rw [Bool.not_not];exact move _ _ _))
  rw [←invariant]
  exact criterion (show Seen w _ _ _ from ⟨_,r⟩)

end Rule30.Penta.Slant.Twist
