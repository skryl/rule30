import Rule30.CompassBellApertureSevenSoundPowerWait

/-! Ordinary stationary outputs on every input. The phase and
adjacent-site detectors need no external command or date. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

variable (w : Bits)

theorem verdict :
    (Two.alarm.eventually (code.row w) ↔ Power (number w)) ∧
    (alarmBit.eventually (code.row w) ↔ Power (number w)) := by
  rw [encoded]
  exact ⟨(Two.output (entered w)).1.trans (calibrated w),
    (Shell.verdict (entered w)).1.trans (calibrated w)⟩

theorem sound :
    (Two.alarm.eventually (code.row w) ↔ Halts CTS.next CTS.halted (ready w)) ∧
    (alarmBit.eventually (code.row w) ↔ Halts CTS.next CTS.halted (ready w)) :=
  ⟨(verdict w).1.trans (decision w).symm,(verdict w).2.trans (decision w).symm⟩

theorem yes (h : Power (number w)) : Shell.At (physical w) (time w) (offset w) true := by
  rw [←(calibrated w).mpr h]
  exact entered w

theorem no (h : ¬Power (number w)) : Shell.At (physical w) (time w) (offset w) false := by
  have e := Bool.eq_false_iff.mpr (fun g => h ((calibrated w).mp g))
  rw [←e]
  exact entered w

theorem receiver (h : Power (number w)) (j : Nat) :
    let x := view (code.row w) j
    let F := firstLoss w+1677*j
    time w<F ∧ Break x F ∧ Two.Both x (F+98) := by
  dsimp only
  rw [encoded,show firstLoss w+1677*j=Shell.date (time w) (offset w+j) by
    unfold firstLoss Shell.date;omega]
  have g := Shell.across (yes w h) j
  exact ⟨by unfold Shell.date;omega,Shell.broken g,Two.direct g⟩

theorem quiet (h : ¬Power (number w)) (j : Nat) :
    let x := view (code.row w) j
    Rings x ∧ Two.steady x ∧ ¬Two.alarm.eventually x ∧ ¬alarmBit.eventually x := by
  rw [encoded]
  have g := Shell.across (no w h) j
  exact ⟨Shell.silent g,Two.silentInput g,fun u => Bool.false_ne_true ((Two.output g).1.mp u),
    fun u => Bool.false_ne_true ((Shell.verdict g).1.mp u)⟩

theorem direct (h : Power (number w)) :
    let x := code.row w
    let F := firstLoss w
    time w<F ∧ Break x F ∧ Two.Both x (F+98) := by
  rw [encoded]
  have g := yes w h
  exact ⟨by unfold firstLoss Shell.date;omega,Shell.broken g,Two.direct g⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Population
