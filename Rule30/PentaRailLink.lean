import Rule30.PentaRailInstall

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

variable {L : List Slot}

def finish (P : Tape) (n : Nat) (x : Row) := stepBy x (width P*n)

def finalPhase (P : Tape) (s : Digit) (L : List Slot) :=
  (send P s (remove L)).write

theorem control (h : Live x (commands P L ++ v) y s) :
    Live (finish P L.length x) v y (finalPhase P s L) := by
  have a := h.execute
  rw [size] at a
  have e := congrArg ForwardLoom.Bobbin.Fifo.State.write (semantics P s L)
  unfold finalPhase
  rw [←e]
  exact a

theorem erased (P : Tape) (s : Digit) (L : List Slot) :
    remove (descend P s L)=(send P s (remove L)).ones :=
  congrArg ForwardLoom.Bobbin.Fifo.State.ones (semantics P s L)

theorem circuit (P : Tape) (s : Digit) (L : List Slot) :
    let x := start P L.length (install P s L).x
    let z := collect P x L.length
    z=(descend P s L).map frame ∧
    weave P z=commands P (descend P s L) ∧
    Print.phase (finish P L.length x)=finalPhase P s L := by
  dsimp only [install]
  obtain ⟨y,e⟩ := launch P s L
  have h : Live (start P L.length (seed P s L)) (commands P L ++ []) y s := by
    rw [List.append_nil];exact e
  exact ⟨measured h,wires h,Print.phaseRead (control h).data⟩


end Rule30.Penta.Rail
