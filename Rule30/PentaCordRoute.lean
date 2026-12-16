import Rule30.PentaCordSave

namespace Rule30.Penta.Cord
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove)
open Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}

/-- A physical row and the raw paired readings awaiting distribution.
The paired readings are stored outside the rule. -/
structure Board where
  raw : Row
  buffers : List Frame

def finish (x : Row) (D : List Frame) : Board × Bool :=
  (⟨resume x D,D⟩,alarm (passed x) D)

def cycle (P : Tape) (q : Board) : Board × Bool :=
  let w := Rail.weave P q.buffers
  let next := captures P q.buffers.length (record q.raw w)
  finish (play q.raw (plain w)) next

def Contains (q : Board) (st : Penta.State) :=
  ∃L : List Slot, q.buffers=L.map Rail.frame ∧ Rail.remove L=st.ones ∧ Ready q.raw st.write

theorem closed (h : Ready x s) (L : List Slot) :
    Contains (finish x (L.map Rail.frame)).1 ⟨s,Rail.remove L⟩ ∧
    ((finish x (L.map Rail.frame)).2=true ↔ Rail.remove L=[]) :=
  ⟨⟨L,rfl,rfl,restored h _⟩,checked (saving h).2 L⟩

theorem advance {q : Board} {st : Penta.State} (h : Contains q st) (P : Tape) :
    Contains (cycle P q).1 (Penta.turn P st) ∧
    ((cycle P q).2=true ↔ (Penta.turn P st).ones=[]) := by
  obtain ⟨L,a,b,g⟩ := h
  unfold cycle Penta.turn
  rw [a,List.length_map,←Rail.commands,←b,←Rail.semantics]
  dsimp only
  rw [agree g,copiedAll]
  exact closed (runPlain g _) _

end Rule30.Penta.Cord
