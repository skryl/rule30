import Rule30.PentaDrumBatch

namespace Rule30.Penta.Drum
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove dual)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}
open Cord (Ready runPlain record play plain symbol step tap)
variable {z : Slot} {p q : Pair}

def ReadyAt (q : Board) (n : Nat) (st : Penta.State) (b : Bool) : Prop :=
  ∃x L,q=beginAt x b true L [] ∧ L.length=n ∧ remove L=st.ones ∧ Ready x st.write

theorem arrive {q : Board} {n : Nat} {st : Penta.State} (P : Tape)
    (h : ReadyAt q n st b) (l : 0<n) :
    ReadyAt (walk P n q) ((P.length+3)*n) (Penta.turn P st) st.ones.isEmpty := by
  obtain ⟨x,L,rfl,rfl,a,g⟩ := h
  obtain ⟨y,d,f⟩ := batch g P b true L []
  have u : L.isEmpty=false := by cases L <;> simp_all only [List.length_nil,
      Nat.lt_irrefl,List.isEmpty_cons]
  have e : emptyFlag b true L=st.ones.isEmpty := by simp [emptyFlag,u,a]
  rw [e,List.nil_append] at d
  unfold Penta.turn
  rw [←a,←Rail.semantics]
  refine ⟨y,Rail.descend P st.write L,?_,Rail.extent _ _ _,rfl,f⟩
  rw [d,beginAt,List.append_nil,a]

theorem detect {q : Board} {n : Nat} {st : Penta.State} (P : Tape)
    (h : ReadyAt q n st b) {i : Nat} (l : i<n) :
    pulse P q i=(b && decide (i=0)) := by
  obtain ⟨x,L,rfl,rfl,_,g⟩ := h
  rw [signals g P b true L [] i l,Bool.and_true]


end Rule30.Penta.Drum
