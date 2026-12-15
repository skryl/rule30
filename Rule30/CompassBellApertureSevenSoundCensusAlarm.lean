import Rule30.CompassBellApertureSevenSoundCensusWait

/-! Ordinary stationary outputs on every input. The phase and
adjacent-site detectors need no external command or date. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

variable (v : Bits) (b : Bool)

theorem calibrated : answer v b=true ↔ Power (number v b) := qualify v b

theorem verdict :
    (Two.alarm.eventually (code.row (b::v)) ↔ Power (number v b)) ∧
    (alarmBit.eventually (code.row (b::v)) ↔ Power (number v b)) := by
  rw [encoded]
  exact ⟨(Two.output (entered v b)).1.trans (calibrated v b),
    (Shell.verdict (entered v b)).1.trans (calibrated v b)⟩

theorem sound :
    (Two.alarm.eventually (code.row (b::v)) ↔ Halts CTS.next CTS.halted (ready v b)) ∧
    (alarmBit.eventually (code.row (b::v)) ↔ Halts CTS.next CTS.halted (ready v b)) :=
  ⟨(verdict v b).1.trans (decision v b).symm,(verdict v b).2.trans (decision v b).symm⟩

theorem yes (h : Power (number v b)) : Shell.At (physical v b) (release v) (offset v) true := by
  rw [←(calibrated v b).mpr h]
  exact entered v b

theorem no (h : ¬Power (number v b)) : Shell.At (physical v b) (release v) (offset v) false := by
  have e := Bool.eq_false_iff.mpr (fun g => h ((calibrated v b).mp g))
  rw [←e]
  exact entered v b

theorem receiver (h : Power (number v b)) (j : Nat) :
    let x := view (code.row (b::v)) j
    let F := firstLoss v+1677*j
    release v<F ∧ Break x F ∧ Two.Both x (F+98) := by
  dsimp only
  rw [encoded,show firstLoss v+1677*j=Shell.date (release v) (offset v+j) by
    unfold firstLoss Shell.date;omega]
  have g := Shell.across (yes v b h) j
  exact ⟨by unfold Shell.date;omega,Shell.broken g,Two.direct g⟩

theorem healthy (h : ¬Power (number v b)) (j : Nat) :
    let x := view (code.row (b::v)) j
    Rings x ∧ Two.steady x ∧ ¬Two.alarm.eventually x ∧ ¬alarmBit.eventually x := by
  rw [encoded]
  have g := Shell.across (no v b h) j
  exact ⟨Shell.silent g,Two.silentInput g,fun u => Bool.false_ne_true ((Two.output g).1.mp u),
    fun u => Bool.false_ne_true ((Shell.verdict g).1.mp u)⟩

theorem direct (h : Power (number v b)) :
    let x := code.row (b::v)
    let F := firstLoss v
    release v<F ∧ Break x F ∧ Two.Both x (F+98) := by
  rw [encoded]
  have g := yes v b h
  exact ⟨by unfold firstLoss Shell.date;omega,Shell.broken g,Two.direct g⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Census
