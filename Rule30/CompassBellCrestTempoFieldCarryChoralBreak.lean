import Rule30.CompassBellCrestTempoFieldCarryChoralClock

/-! The first missing beat follows the mark by exactly 101 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Recur.Tag (reports)
open Peal (Start deck atTurn alert report)

variable {w : Word} {n : Nat}

theorem timing (n : Nat) :
    onset n=contact n+101 ∧ alert n=onset n+31803 ∧
      contact n=period*atTurn n+8615 ∧ onset n=eta (atTurn n) := by
  unfold contact onset alert eta period atTurn
  omega

theorem disruption (h : Start w n) : FirstAt (programRow w) quiet probe (onset n) := by
  rw [(timing n).2.2.2]
  exact arrival h.before h.changed false

theorem loss (h : Start w n) : firstLoss (programRow w) (onset n) :=
  beat (disruption h) (by unfold onset;omega)

theorem rawHead (h : Start w n) :
    second (programRow w) (atTurn n)=contact n ∧ run (programRow w) (contact n) (-8580)=true := by
  obtain ⟨g,q⟩ := loaded (deck w)
  have a := h.high
  unfold Chime.current at a
  have f : second (programRow w) (atTurn n)=contact n := by
    rw [programRow,second,(g.live _).2,q,a.1,(timing n).2.2.1]
    rfl
  refine ⟨f,?_⟩
  rw [←f]
  change raw (seed (deck w)) _=_
  rw [read,Bool.and_eq_true]
  exact h.high

theorem firstReport (h : Start w n) : report (programRow w) (alert n) :=
  ⟨(sameReports _ _).mpr h.firstReport.1,fun i l g =>
    h.firstReport.2 i l ((sameReports _ _).mp g)⟩

theorem silent (t : Nat) : ¬reports quiet t :=
  fun g => Peal.silent t ((sameReports [] _).mp g)

theorem breaks (w : Word) (t : Nat) :
    firstLoss (programRow w) t ↔ ∃n,Start w n ∧ t=onset n := by
  constructor
  · intro r
    by_cases p : ∃n,Start w n
    · obtain ⟨n,h⟩ := p
      exact ⟨n,h,unique r (loss h)⟩
    rw [constant p] at r
    exact False.elim (cadence.safe _ r.1)
  rintro ⟨n,h,rfl⟩
  exact loss h


end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
