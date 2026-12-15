import Rule30.CompassBellApertureSevenSoundPortVertical
import Rule30.CompassBellApertureSevenSoundPortDuo
import Rule30.WatchHeadCanalNeedleResult

/-! One stationary event on two direct encodings. Distinguish genuine
exhaustion from a marked head. Neither detector takes a clock parameter. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Vertical
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal

def listens (x : Row) (source : Prop) :=
  ((∃t,three x t) ↔ source) ∧ ((∃t,two x t) ↔ source) ∧ (Rings x ↔ ¬source)

theorem receiver {x : Row} {p : Prop} (a : Armed x) (e : alarmBit.eventually x ↔ p) :
    listens x p := by
  refine ⟨(verdict a).1.trans e,(verdict a).2.trans e,?_⟩
  rw [←e,(characterize a).1,(characterize a).2.2]
  refine ⟨fun h ⟨j,v⟩ => Bool.false_ne_true (v.symm.trans (h j)),?_⟩
  intro h i
  cases q : sample x i with
  | true => rfl
  | false => exact False.elim (h ⟨_,q⟩)

theorem exhaustion (a b : Bool) : listens (Duo.physical a b) (Duo.halts a b) := by
  have r := Duo.result a b
  rw [←Duo.encoded]
  exact receiver r.2.2.1 (r.2.2.2.1.trans (Duo.pathTest a b))

theorem mark (w : Pulse.Word) (h : w.length≤2) :
    listens (Needle.code.row w)
      (Halts CTS.next Needle.target.marked (CTS.initial Needle.program w)) := by
  refine receiver ?_ (Needle.result w h).1
  obtain ⟨s,rfl⟩ := Needle.all w h
  rw [Needle.placed]
  exact Needle.armed s

theorem emptyDate (a : Bool) :
    first (three (Duo.physical a false)) (Duo.date a) ∧
    first (two (Duo.physical a false)) (Duo.date a) :=
  missing (Duo.deliver a).2.2.2.2 (by cases a <;> decide)

theorem hitDate (s : Needle.Case) (h : Needle.positive s=true) :
    first (three (Needle.start s)) (Needle.arrival s) ∧
    first (two (Needle.start s)) (Needle.arrival s) :=
  missing (Needle.sound s h) (by unfold Needle.arrival test;omega)

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Vertical
