import Rule30.PentaDrumStage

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

theorem cover (P A : Tape) (n : Nat) :
    ∃k i,n=time P A k + i ∧ i<count P A k := by
  induction n with
  | zero => exact ⟨0,0,rfl,positive _ _ _⟩
  | succ n ih =>
    obtain ⟨k,i,rfl,l⟩ := ih
    by_cases e : i+1=count P A k
    · exact ⟨k+1,0,by rw [time] <;> omega,positive _ _ _⟩
    exact ⟨k,i+1,rfl,by omega⟩

theorem reads (P A : Tape) (k i : Nat) (l : i<count P A k) :
    pulse P (start A) (time P A k + i)=(pending P A k && decide (i=0)) := by
  rw [shift,detect P (stage P A k) l]

theorem exactPulse (P A : Tape) (n : Nat) :
    pulse P (start A) n=true ↔
      ∃k,n=time P A (k+1) ∧ (turns P ⟨0,A⟩ k).ones=[] := by
  constructor
  · obtain ⟨k,i,rfl,l⟩ := cover P A n
    rw [reads P A k i l,Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨h,rfl⟩
    cases k with
    | zero => contradiction
    | succ k => exact ⟨k,rfl,List.isEmpty_iff.mp h⟩
  rintro ⟨k,rfl,h⟩
  have a := reads P A (k+1) 0 (positive _ _ _)
  rw [Nat.add_zero,pending,h] at a
  exact a


theorem terminates (P A : Tape) : (∃n,pulse P (start A) n=true) ↔ drains P ⟨0,A⟩ := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨k,_,g⟩ := (exactPulse P A n).mp h
    exact ⟨k,g⟩
  rintro ⟨k,h⟩
  exact ⟨_,(exactPulse _ _ _).mpr ⟨k,rfl,h⟩⟩

/-- Termination with an external FIFO and local copy wires. Every visit
uses the very same circuit, including the test for an empty queue. -/
theorem wiredMachine (p : Two.CM.Table) (σ : Two.CM.State) :
    (∃n,pulse Rail.table (start (Rail.digits p σ)) n=true) ↔ Two.CM.Terminates p σ := by
  rw [terminates,←Binary.correct]
  exact CM.terminates p σ


end Rule30.Penta.Drum
