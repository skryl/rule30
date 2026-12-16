import Rule30.PentaCordStart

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

def stages (P A : Tape) : Nat → Board × Bool
  | 0 => launch P A
  | k+1 => cycle P (stages P A k).1

theorem runStages (P A : Tape) (k : Nat) :
    Contains (stages P A k).1 (turns P ⟨0,A⟩ (k+1)) ∧
    ((stages P A k).2=true ↔ (turns P ⟨0,A⟩ (k+1)).ones=[]) := by
  induction k with
  | zero => exact initial P A
  | succ k ih => exact advance ih.1 P

theorem empty (P A : Tape) :
    (∃k,(stages P A k).2=true) ↔ drains P ⟨0,A⟩ := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k+1,(runStages P A k).2.mp h⟩
  rintro ⟨_|k,h⟩
  · change A=[] at h
    subst A
    exact ⟨0,(runStages P [] 0).2.mpr rfl⟩
  exact ⟨k,(runStages P A k).2.mpr h⟩

/-- The single-site assignment and the paired delay lines remain
external. All tests and updates of the data take place in the rule. -/
theorem copiedMachine (p : Two.CM.Table) (σ : Two.CM.State) :
    (∃k,(stages Rail.table (Rail.digits p σ) k).2=true) ↔ Two.CM.Terminates p σ := by
  rw [empty,←Binary.correct]
  exact CM.terminates p σ

end Rule30.Penta.Cord
