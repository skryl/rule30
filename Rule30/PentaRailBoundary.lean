import Rule30.PentaRailLink

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

open Routing.Op (LeftEq)
variable {X Y R : Row} {L : List Slot}

theorem west (h : Live x (commands P L) R s)
    (g : Live X (commands P L) R r) :
    LeftEq (finish P L.length x) (finish P L.length X) := by
  have a := h.finish
  have e := g.finish
  rw [size] at a e
  exact a.base.trans e.base.symm

theorem first (h : Live x (commands P (some a :: L)) y s) :
    stepBy x 8 (-1)=(!decide (a=0)) := by
  rw [head,script,List.append_assoc] at h
  rw [glyph,List.append_assoc,List.append_assoc] at h
  have k := Print.moveNext h
  rw [Print.row5,List.append_assoc] at k
  have e : held (some a) 0=decide (a=0) := by simp [held]
  rw [e] at k
  cases q : decide (a=0) <;> rw [q] at k
  · exact (Rule30.Two.Feedback.Five.Live.command (b:=true)
      (w:=[true,false,false,false]++_) k)
  exact (Rule30.Two.Feedback.Five.Live.command (b:=false)
    (w:=[false,false,true,true]++_) k)



def follows (P : Tape) (L : List Slot) (x : Row) (s : Digit) :=
  ∃y,Live (finish P L.length x) (weave P (collect P x L.length)) y
    (finalPhase P s L)

theorem replay (h : Live x (commands P L) R s) (j : follows P L x s) :
    ∃y,Live (finish P L.length x) (commands P (descend P s L)) y (finalPhase P s L) := by
  have g : Live x (commands P L ++ []) R s := by rwa [List.append_nil]
  unfold follows at j
  rwa [wires g] at j

/-- A common protected remainder cannot supply a direct repeat
at this boundary, even if only the incoming phase varies. -/
theorem boundary (h : Live x (commands P [some 0]) R 0)
    (g : Live X (commands P [some 0]) R 1) :
    ¬(follows P [some 0] x 0 ∧ follows P [some 0] X 1) := by
  rintro ⟨a,b⟩
  obtain ⟨y,p⟩ := replay h a
  obtain ⟨Y,q⟩ := replay g b
  have t : Live (finish P [some (0:Digit)].length x)
      (commands P (descend P 1 [some 0])) Y (finalPhase P 0 [some 0]) :=
    ⟨(west h g).trans q.base,p.data⟩
  simp only [descend,children,List.cons_append] at t p
  have m := first (a:=0) p
  have n := first (a:=1) t
  exact (by decide : (!decide ((0:Digit)=0))≠(!decide ((1:Digit)=0))) (m.symm.trans n)


end Rule30.Penta.Rail
