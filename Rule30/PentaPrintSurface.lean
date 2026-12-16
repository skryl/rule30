import Rule30.PentaPrintStrip

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

theorem progress (h : Live x (jobs P (A++B)) y s) :
    Live (stepBy x (cost P*A.length)) (jobs P B) y (send P s A).write := by
  rw [jobs,List.flatMap_append] at h
  exact (fire (A:=A) (P:=P) h).2

theorem register (P : Tape) (s : Digit) (A B : Tape) :
    Packet.Has (stepBy (start P (A++B).length (seed P s (A++B))) (cost P*A.length))
      0 8 (packet (send P s A).write) := by
  obtain ⟨_,h⟩ := launch P s (A++B)
  exact (progress h).data

theorem letter (P : Tape) (s : Digit) (A B : Tape) (r : Digit) :
    let x := stepBy (start P (A++r::B).length (seed P s (A++r::B))) (cost P*A.length)
    (∀j, (l : j<(Binary.block r).length) → tagLine x j=(Binary.block r)[j]) ∧
    output x P=put P (send P s A).write r := by
  obtain ⟨y,g⟩ := launch P s (A++r::B)
  have h := progress (A:=A) (B:=r::B) g
  change Live _ (job P r ++ jobs P B) y _ at h
  refine ⟨?_,placed h⟩
  rw [job,List.append_assoc] at h
  exact index (w:=Binary.block r) h


theorem turn (P : Tape) (s : Digit) (A : Tape) :
    let x := start P A.length (install P s A).x
    harvest P x A.length=(Penta.turn P ⟨s,A⟩).ones ∧
    Packet.Has (stepBy x (cost P*A.length)) 0 8 (packet (Penta.turn P ⟨s,A⟩).write) := by
  dsimp only [install,Penta.turn]
  obtain ⟨y,g⟩ := launch P s A
  have h : Live (start P A.length (seed P s A)) (jobs P A ++ []) y s := by
    rw [List.append_nil];exact g
  obtain ⟨e,f⟩ := fire h
  exact ⟨e,f.data⟩


end Rule30.Penta.Print
