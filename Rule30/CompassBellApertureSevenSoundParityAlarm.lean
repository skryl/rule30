import Rule30.CompassBellApertureSevenSoundParityMoves

/-! One stationary pair of sites recognizes the original marked
source. Whenever it fires for the first time, the actual moving
Queue is still executing the command reading the written one. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance.Final
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal.Latch
open SparseTag (Bits)
open Flare

variable {v : Bits} {b : Bool}

theorem inside (h : Final v true) (j : Nat) (l : 4*j≤time v) :
    time v<first v+1677*j ∧ first v+1677*j+98<start v (visits v+1) := by
  have a : (Envelope.target Parity.goal).marked (state v (visits v)) := by
    rw [h.finished];exact ⟨rfl,rfl⟩
  have g := Envelope.inside (w:=v) (i:=visits v) positive
    (fun k e => h.active (by omega)) a.2 (Envelope.cushion a) (j:=time v)
    (Nat.le_of_eq h.atEnd.symm)
  change start v (visits v)<Shell.date (start v (visits v)) (time v) ∧
    Shell.date (start v (visits v)) (time v)<start v (visits v+1) at g
  rw [h.atEnd] at g
  have e := h.fits
  have k : period*upper (visits v)≤time v+time v := by
    rw [time,←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by unfold upper;have := h.bound;omega)
  have z : 0<time v := Nat.mul_pos positive
    (Nat.lt_of_lt_of_le (Nat.mul_pos (by decide : 0<4) (Nat.two_pow_pos _)) h.bound.1)
  unfold first Shell.date offset at *
  omega

theorem receiver (h : Final v true) (j : Nat) :
    let x := view (physical v) j
    let F := first v+1677*j
    Break x F ∧ Two.Both x (F+98) := by
  have g := Shell.across h.entered j
  rw [show first v+1677*j=Shell.date (time v) (offset v+j) by unfold first Shell.date;omega]
  exact ⟨Shell.broken g,Two.direct g⟩

theorem silent (h : Final v false) :
    Rings (physical v) ∧ Two.steady (physical v) ∧ ¬Two.alarm.eventually (physical v) :=
  ⟨Shell.silent h.entered,Two.silentInput h.entered,fun g =>
    Bool.false_ne_true ((Two.output h.entered).1.mp g)⟩

variable (h : Final v b) {i : Nat}
include h

theorem during (l : i≤visits v) :
    Parity.goal.marked (source v i) ↔ ∃t,start v i≤t ∧ t<start v (i+1) ∧
      Two.alarm.fires (run (physical v) t) := by
  constructor
  · intro g
    obtain ⟨rfl,rfl⟩ := h.last l g
    have z := h.inside 0 (Nat.zero_le _)
    rw [Nat.mul_zero,Nat.add_zero] at z
    rw [h.atEnd]
    exact ⟨first v+98,Nat.le_trans (Nat.le_of_lt z.1) (Nat.le_add_right _ _),
      z.2,(Two.direct h.entered).now⟩
  rintro ⟨t,_,u,g⟩
  have a := (Two.output h.entered).1.mp ⟨t,g⟩
  subst b
  rcases Nat.lt_or_eq_of_le l with f|rfl
  · have y := Nat.lt_of_lt_of_le u (h.early f)
    exact False.elim ((Two.direct h.entered).earlier t (by unfold Shell.date;omega) g)
  exact h.answerAt.mpr rfl

theorem command (l : i≤visits v) :
    (clock v).RawReport (Fast.shape program) 0 i 0 ↔ ∃t,start v i≤t ∧ t<start v (i+1) ∧
      Two.alarm.fires (run (physical v) t) :=
  (h.reports l).trans (h.during l)

theorem heard :
    (Two.alarm.eventually (code.row v) ↔ Parity.marked v) ∧
      (Two.hears (code.row v) ↔ b=true) ∧ (Failed (code.row v) ↔ b=true) := by
  rw [encoded,h.decision]
  exact ⟨(Two.output h.entered).1,(Two.output h.entered).2.1,(Shell.verdict h.entered).2⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Balance.Final
