import Rule30.CompassBellCrestTempoFieldCarryLiltBoundary

/-! One fixed pair of periodic exteriors for all word lengths.
No launch times enter either detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Peal (Start atTurn deck entry reaches)
open Recur.Tag (input reports)

variable {w : Word} {n d i t : Nat} {r : Nat → Row}

theorem marked (h : Start w n) (d : Nat) :
    first (run (Choral.fixed w d)) (clock n) := by
  rw [←original _ (atTurn n)]
  exact (firstAt h false false d).mpr rfl

theorem dates (h : Start w n) (d : Nat) :
    Peal.initialMark w (Peal.stamp w.length n) ∧
      run (Choral.fixed w d) (Choral.contact n) (-8580)=true ∧
      first (run (Choral.fixed w d)) (Choral.contact n+613) ∧
      Peal.report (Choral.fixed w d) (Choral.contact n+31904) := by
  have g := Choral.dates h d
  rw [←(timing n).1]
  exact ⟨g.1,g.2.1,marked h d,g.2.2.2⟩

theorem unique (h : first r t) (g : first r i) : t=i := by
  rcases Nat.lt_trichotomy t i with l|l|l
  · exact False.elim (g.2.2 _ l h.1)
  · exact l
  exact False.elim (h.2.2 _ l g.1)

theorem exactly (w : Word) (d t : Nat) :
    first (run (Choral.fixed w d)) t ↔ ∃n,Start w n ∧ t=clock n := by
  constructor
  · intro h
    by_cases p : ∃n,Start w n
    · obtain ⟨n,g⟩ := p
      exact ⟨n,g,unique h (marked g d)⟩
    rw [Choral.calm p] at h
    exact False.elim (quiet _ h.1)
  rintro ⟨n,g,rfl⟩
  exact marked g d

theorem complete (w : Word) (d : Nat) :
    (∃t,missed (run (Choral.fixed w d)) t) ↔ Halts CTS.next Chime.target.marked (entry w) := by
  rw [Peal.halts]
  constructor
  · rintro ⟨t,l⟩
    apply Classical.byContradiction
    intro p
    rw [Choral.calm p] at l
    exact quiet _ l
  rintro ⟨n,h⟩
  exact ⟨_,(marked h d).1⟩

theorem encoded (d : Nat) :
    ∃E : Encoding,∀w,
      E.row (input (deck w))=Choral.fixed w d ∧
      ((∃t,missed (run (E.row (input (deck w)))) t) ↔
        Halts CTS.next Chime.target.marked (entry w)) ∧
      (∀n,Start w n → ∀e f,
        first (Tap.trace (E.row (input (deck w))) (atTurn n) e f) (clock n) ↔ e=f) := by
  obtain ⟨E,h⟩ := Choral.encoded d
  refine ⟨E,fun w => ?_⟩
  rw [(h w).1]
  exact ⟨rfl,complete w d,fun n h e f => firstAt h e f d⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
