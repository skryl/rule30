import Rule30.CompassBellCrestTempoFieldCarryLiltContact

/-! The first missing beat is exactly a disagreement of the two actual
contact bits. Both observations are on the very orbit under test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Peal (atTurn Start)

def differs (r : Nat → Row) (n : Nat) :=
  r (Choral.contact n-1) (-8577)≠r (Choral.contact n) (-8580)

variable {x : Row} {n : Nat} {w : Word} {b : Bool}

theorem decision (h : ready x n b) (e f : Bool) :
    let r := Tap.trace x (atTurn n) e f
    first r (Choral.contact n+613) ↔ differs r n := by
  obtain ⟨p,q⟩ := readings h.taps e f
  dsimp only
  rw [←(timing n).1,h.detect,differs,p,q]
  cases b <;> cases e <;> cases f <;> decide

theorem fixedDecision (h : Start w n) (d : Nat) (e f : Bool) :
    let r := Tap.trace (Choral.fixed w d) (atTurn n) e f
    first r (Choral.contact n+613) ↔ differs r n := by
  obtain ⟨p,q⟩ := readings (retainedTaps h d) e f
  dsimp only
  rw [←(timing n).1,firstAt h,differs,p,q]
  cases e <;> cases f <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
