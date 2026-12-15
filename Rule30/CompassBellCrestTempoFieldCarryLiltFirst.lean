import Rule30.CompassBellCrestTempoFieldCarryLiltMask

/-! The two physical contact bits jointly determine the earliest masked failure. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Peal (atTurn deck Start)

variable {w : Word} {n i t : Nat} {x : Row} {b e f : Bool}

theorem ready.early (h : ready x n b) (e f : Bool) (l : t<clock n) :
    ¬missed (Tap.trace x (atTurn n) e f) t := by
  rintro ⟨g,u⟩
  exact u ((h.cover _ _ l).trans ((cadence g).trans (h.cover _ _ (by omega)).symm))

theorem ready.previous (h : ready x n b) (e f : Bool) :
    hears (Tap.trace x (atTurn n) e f) (clock n-447663) := by
  have p := (timing n).2.2.2
  exact (h.cover _ _ (by omega)).mpr ((cadence p).mp (beat n))

theorem ready.fire (h : ready x n b) (e f : Bool) :
    missed (Tap.trace x (atTurn n) e f) (clock n) ↔ Recur.flip b e f=true := by
  have g := h.previous e f
  have p := (timing n).2.2.2
  rw [missed,h.read]
  simp [p,g]

theorem ready.detect (h : ready x n b) (e f : Bool) :
    first (Tap.trace x (atTurn n) e f) (clock n) ↔ Recur.flip b e f=true := by
  rw [first,h.fire]
  exact ⟨And.left,fun g => ⟨g,h.previous _ _,fun _ l => h.early _ _ l⟩⟩

theorem unedited (h : Start w n) : first (run (programRow w)) (clock n) := by
  rw [←original (programRow w) (atTurn n)]
  exact ((active h).detect false false).mpr rfl

theorem turnsOn (n : Nat) (h : e≠f) : first (Tap.trace Choral.quiet (atTurn n) e f) (clock n) := by
  rw [(base n).detect]
  cases e <;> cases f <;> first | contradiction | rfl

theorem turnsOff (h : Start w n) (q : e≠f) (l : t≤clock n) :
    ¬missed (Tap.trace (programRow w) (atTurn n) e f) t := by
  rcases Nat.lt_or_eq_of_le l with a|rfl
  · exact (active h).early _ _ a
  rw [(active h).fire]
  cases e <;> cases f <;> first | contradiction | decide

theorem double (h : Start w n) (e : Bool) :
    first (Tap.trace (programRow w) (atTurn n) e e) (clock n) := by
  rw [(active h).detect]
  cases e <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
